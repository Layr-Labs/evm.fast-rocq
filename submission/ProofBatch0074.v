From Candidate Require Import ProofBatch0006 ProofBatch0003 ProofBatch0000 ProofBatch0054 ProofBatch0070 ProofBatch0046 ProofBatch0019 ProofBatch0055 ProofBatch0040 ProofBatch0039 ProofBatch0011 ProofBatch0002 ProofBatch0028 ProofBatch0023 ProofBatch0051 ProofBatch0071 ProofBatch0012 ProofBatch0053 ProofBatch0057 ProofBatch0018 ProofBatch0004 ProofBatch0035 ProofBatch0021 ProofBatch0013 ProofBatch0044 ProofBatch0014 ProofBatch0009 ProofBatch0010 ProofBatch0001 ProofBatch0036 ProofBatch0067 ProofBatch0025 ProofBatch0024 ProofBatch0026 ProofBatch0038 ProofBatch0033 ProofBatch0073 ProofBatch0059 ProofBatch0064 ProofBatch0037 ProofBatch0047 ProofBatch0005 ProofBatch0032 ProofBatch0065 ProofBatch0068 ProofBatch0069 ProofBatch0056 ProofBatch0052 ProofBatch0066 ProofBatch0062 ProofBatch0049 ProofBatch0063 ProofBatch0072 ProofBatch0045 ProofBatch0042 ProofBatch0029 ProofBatch0007 ProofBatch0022 ProofBatch0034 ProofBatch0008 ProofBatch0058 ProofBatch0031 ProofBatch0020 ProofBatch0048 ProofBatch0030 ProofBatch0043 ProofBatch0061 ProofBatch0050 ProofBatch0027 ProofBatch0041 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require Parameters SourceSemantics.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.list.src Require list.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1780.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Lemma all_known_targets_before_heap {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
forall tab key,known_journal_table s tx(table_address outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
(_ & _ & _ & _ & H & _ & _ & _ & (R & _ & Inner & _) & _)tab key Cases;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Cases as[(off & I & Slot)|[->|(src & I & <- & _)]].
- assert(Entry:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec & Isp & <-);destruct(catalog_member_address s tx _ _ spec tab Tr Isp Slot)as(r & Ir & <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base & Width & Wide & Contents).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ (or_introl(conj eq_refl eq_refl))))).
- exact(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(row_segments_below s hp src _ _ (proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End Qz1780.

Module Qz1781.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz9b4 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qzdd6 Qzdd7.
Import Qz1419 Qz9fd Qz15e6 Qzc2d Qzc30.

Import Qz320 Qz31f Qz34f.

Import Qz260 Qz5ec ProtectedGlobal Qz2f5 Qz43e Qz46b Qz2f4.

Import Qz5eb Qz1764.
Import Qz1765 Qzdde Qz162d Qz1418 Qzdd9 Qzc2c Qz45 Qz464 Qz1632 Qz162a Qz51 Qz2ff.
Definition cap_value(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w journal_capacity).




Definition journal_append_ready {F}(s:state 64 F):=
FLOOKUP(globals s)cap_key=Some(ValWord(n2w journal_capacity)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<journal_capacity.
Lemma tested_append_ready {F}(s u:state 64 F)(deleting:bool):code s=guest_table ->cap_value(globals s) ->
evaluate((if deleting then delete_guard else Qzdd7.journal_guard),s)=(None,u) ->journal_append_ready s.
Proof.
intros C(cap & Cap & Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(deletion_guard_has_room s u cap C Cap Run))|exact(proj2(guard_has_room s u cap C Cap Run))]. }
destruct Live as(n & N & Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma returning_set_append_ready {F}(s t:state 64 F)rv: mapped s ->cap_value(globals s) ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return rv),t) ->journal_append_ready s.
Proof.
intros M Cap Run;pose proof(reached_root (function_body guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence Qzdd7.journal_guard journal_after_guard b last rv eq_refl Body)as(u & Guard & Tail).

assert(G:globals b=globals s)by(exact Gl).
unfold journal_append_ready;rewrite <-G;exact(tested_append_ready b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.

Lemma returning_delete_append_ready {F}(s t:state 64 F)rv: mapped s ->cap_value(globals s) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return rv),t) ->memory_globals t=memory_globals s \/journal_append_ready s.
Proof.
intros M Cap Run;pose proof(reached_root (function_body guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).

destruct(early_delete_exit_state _ _ b last rv Next Body)as[Same|(Visit & Work)].
- left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(returning_sequence delete_guard delete_after_guard b last rv eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold journal_append_ready;rewrite <-G;exact(tested_append_ready b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End Qz1781.

Module Qz1782.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qz15fb Qz15d4 Qz6ae Qz2f5.
Lemma constructor_count_checked:
forallb(entry_ok (strlit "journal_n") field_constructors)(functions guestAst) &&
keeps_key (strlit "journal_n") field_constructors (named_inner_constructor(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_named_jset_run {F}(s t:state 64 F)r value key target query val:
mapped s ->has_word s target(table_address r) ->has_word s query key ->has_word s val value ->
evaluate(named_jset target query val,s)=(None,t) ->
exists en fin rv,reached (named_jset target query val)s(function_body guestFn_jset)en /\state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word en(strlit "t")(table_address r) /\has_word en(strlit "key")key /\has_word en(strlit "value") value /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & rv & fin & Entry & Body & Frame & _).
pose proof Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qz1782.

Module Qz1783.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Theorem publish_new_storage_row_keys {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:
runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->table_address fresh=hp ->
(forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
mapped en ->heap_ptr_at en alloc ->w2n alloc<=w2n heap_limit ->w2n log+journal_bytes<=w2n alloc ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->has_word en(strlit "t")(table_address outer) ->
88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)en log ->
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return ret),fin) ->
retained_journal_keys fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun (tab key:word 64)=>tab<>hp).
assert(Good:A(table_address outer)alloc).
{ pose proof(all_known_targets_before_heap s bs tx hp log buf outer rows msg fence first owns Group Dir (table_address outer) alloc (or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in *;lia. }
assert(Past:journal_targets en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(all_known_targets_before_heap s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(returning_jset_journal_catalog en fin alloc log n (table_address outer) ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top & z & Site & Hp & Grow & Al & After).
intros i Lt E;destruct(After i Lt)as(a & k & v & Tab & _ & _ & Distinct);rewrite E in Tab;injection Tab as <-;exact(False_rect _ (Distinct Id)).
Qed.
End Qz1783.

Module Qz1784.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz9b4 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4d.
Import Qzdd6 Qzdd7.
Import Qz1419 Qz9fd Qz15e6 Qzc2d Qzc30.

Import Qz320 Qz31f Qz34f.

Import Qz260 Qz5ec ProtectedGlobal Qz2f5 Qz43e Qz46b Qz2f4.

Import Qz5eb Qz1764.
Import Qz1765 Qzdde Qz162d Qz1418 Qzdd9 Qzc2c Qz45 Qz464 Qz1632 Qz162a Qz51 Qz2ff.

Import Qz162 Qz4b Qz1781 Qzc Qz10.




Definition append_tail(deleting:bool):prog 64:=match (if deleting then publish_delete else publish_journal) with Seq _ tail=>tail|_=>Skip end.
Lemma append_count_exact {F}(s t:state 64 F)(deleting:bool)rv n:
code s=guest_table ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate((if deleting then publish_delete else publish_journal),s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then publish_delete else publish_journal)=Seq count_increment(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(returning_sequence count_increment(append_tail deleting)s t rv eq_refl E)as(u & Inc & Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[count_increment evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Q (set_global journal_key (ValWord(n+n2w 1)%w)s) t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1784.

Module Qz1785.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Theorem storage_miss_journal_publication {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists en fin top rv,
mapped en /\reached storage_write_miss s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\
heap_ptr_at en top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\
has_word en(strlit "t")(table_address outer) /\has_word en(strlit "key")addr /\has_word en(strlit "value")hp /\
ordered_journal_updates(function_body guestFn_jset)en log /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K (Sets & Dels) Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _ (conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(state_frame en)=memaddrs s /\be(state_frame en)=be s /\forall x,w2n x+8<=w2n hp ->memory(state_frame en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End Qz1785.

Module Qz1786.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618.

Import Qzdde Qz1630.
Lemma typed_increment_frame {F} root(start s t:state 64 F)hp log n outer x y ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")(table_address outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start journal_after_guard s ->evaluate(journal_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=table_address outer) in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(journal_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma typed_jset_publication {F} root(start s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->reached root start (function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=table_address outer) in *.
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem D0 B0 Row)).
destruct(typed_increment_frame root start b last hp log n outer (Word x)(Word y) ret Rb Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1786.

Module Qz1787.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qz45 Qzdd6.
Import Qzdd7 Qz3c.
Import Qzc2c Qz15f Qz14f Qzddc Qz162 Qz93 Qz17e Qza4 Qzdd8.

Import Qzdd9 Qzddd Qz196.
Import Qzdde Qz9b4.
Import alignment.
Import Qzddf Qze1d Qz4b Qz1786 Qz15e6 Qz9fd Qz15f0.
Theorem typed_jset_writer_frame {F} root(start s t:state 64 F)hp log outer key val ret:
truncate_row s hp outer ->let tab:=table_address outer in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_publication root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)
as(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End Qz1787.

Module Qz1788.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Import Qz1636 Qz1633 Qz162f.
Theorem jset_returns_typed_keys {F} root(start s t:state 64 F)hp log n ret outer:
let tab:=table_address outer in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width b hp outer bytes Rb Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_journal log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qz1788.

Module Qz1789.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz1787 Qz1788 Qz1633 Qz163b Qz1618 Qz1617.
Theorem publish_registered_journal_keys {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
split;[change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)));rewrite Frame;exact Own|].
split;[change(indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact Index|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:retained_inner_layout next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold retained_inner_layout;repeat split;intros;auto;lia.
- apply(relocated_inner_layout fin next outer top ns ord (raise_row_bound fin stop top _ Ready(proj1 Order)));lia. }
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.
End Qz1789.

Module Qz178a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1789 Qz135a Qz15ee Qz1617.
Theorem storage_miss_keeps_outer_keys {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(array_capacity(table_arrays_at outer))(table_stride outer)addr(table_bytes outer)) ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_keys s log(w2n n)hp outer ->
forall next row fresh,heap_ptr_at t next ->truncate_row t next row ->table_address row=table_address outer ->table_address fresh=hp ->table_bytes fresh=32 ->
retained_journal_keys t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Re:truncate_row en top outer)by(exact(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:retained_journal_keys en log(w2n n)top outer).
{ apply(retained_keys_transport s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(journal_key_region_grow hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(array_capacity(table_arrays_at outer))(table_stride outer)addr(table_bytes outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite(Seg(table_address outer)88);[exact Z|left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(publish_registered_journal_keys en fin top log outer fresh rows addr n rv Re H ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) J Cap
(journal_before_linked_row s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V) FW
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia) N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:heap_ptr_at fin next)by(change(heap_ptr_at(state_frame fin)next);rewrite <-Exit;exact Nt).
unfold heap_ptr_at in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(ready_instance_unique t next next target row(proj1(truncate_row_frame fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(retained_journal_keys(state_frame t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qz178a.

Module Qz178b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Theorem storage_miss_initializes_keys {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
forall fresh next,table_address fresh=hp ->retained_journal_keys t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K (Sets & Dels) Run fresh next Id.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
change(retained_journal_keys(state_frame t) log(w2n n+1)next fresh);rewrite Exit.
apply(publish_new_storage_row_keys s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr.
- lia.
- lia.
- rewrite Ge,G by(cbn;tauto);exact J.
- exact C.
- exact N.
- exact Target.
- exact Low.
- exact U.
- exact Body.
Qed.
End Qz178b.

Module Qz178c.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz178b.
Theorem storage_miss_extends_inner_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
inner_key_history s tx log(w2n n)hp rows ->forall fresh next,table_address fresh=hp ->w2n hp<=w2n next ->inner_key_history t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r [<-|I].
- split.
+ destruct Group as(h & _ & _ & _ & P & _ & _ & _ & Tx & Fence & Msg & Bound & _);pose proof Dir as(_ & _ & _ & _ & Hp & _);unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-;rewrite Id;lia.
+ exact(storage_miss_initializes_keys s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order & Keys);split;[exact Order|];destruct Updates as(Sets & Dels).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Inner & _) & _).
destruct(Inner r I)as(_ & _ & _ & Apart).
assert(Dist:table_address outer<>table_address r).
{ intro E;destruct(Apart _ _ _ _ (or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun (tab k:word 64)=>tab=table_address r ->journal_key_region next r k).
assert(Past:journal_targets en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _) by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk & Eq & Region);rewrite Key' in Eq;injection Eq as <-.
destruct Region as(z & B & C' & W & Z & Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
destruct(returning_jset_journal_catalog en fin top log n(table_address outer)rv A Me He ltac:(lia)ltac:(lia)
ltac:(rewrite Ge,G by(cbn;tauto);exact J) C N Target ltac:(intro E;contradiction)Past Low U Body)as(_ & _ & _ & _ & _ & _ & After).
change(retained_journal_keys(state_frame t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a & k & v & Tab & Key' & _ & Region).
change(gas_cell fin(journal_slot log i)0=Word(table_address r))in Target';rewrite Target' in Tab;injection Tab as <-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End Qz178c.

Module Qz178d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Theorem storage_miss_catalog_and_count {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows).
Proof.
intros M Group Dir Hist Count Low T K (Sets & Dels) Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(jset_before_publication_frame _ _ en fin top log (table_address outer) rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C Target (reached_root _ _) Body)
as(z & last & next & len & R & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(state_frame fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(append_count_exact z last false rv n(path_code _ _ (proj1 Me) _ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:journal_targets en log(w2n n)(known_journal_table s tx(table_address outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _) by lia;auto. }
destruct(returning_jset_journal_catalog en fin top log n(table_address outer)rv (known_journal_table s tx(table_address outer)rows) Me He ltac:(lia)ltac:(lia) Je C N Target (or_intror(or_introl eq_refl)) Past Low U Body)as(_ & _ & _ & _ & _ & _ & Out).
change(journal_targets(state_frame t)log(w2n n+1)(known_journal_table s tx(table_address outer)rows));rewrite Exit;exact Out.
Qed.
End Qz178d.

Module Qz178e.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Theorem storage_miss_keeps_rollback_pointers {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_pointers s log(w2n n)outer rows ->
forall row fresh,table_address row=table_address outer ->
retained_journal_pointers t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Pre:retained_journal_pointers en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _) by lia;exact(Past i Lt). }
pose proof(returning_jset_rollback_history en fin top log n(table_address outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key
(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned) Pre Low Updates Ev)as Done.
change(retained_journal_pointers(state_frame t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(retained_journal_rebase fin log(w2n n+1)outer rows row(fresh::rows) Done Id).
intros ptr(r & I & E & W);exists r;split;[right;exact I|auto].
Qed.
End Qz178e.

Module Qz178f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz160e Qz15fb.
Import Qz1601 Qz135a.
Import Qz1610 Qz1602.
Theorem registered_publication_frames_all {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(registered_publication_frames_peer s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(journal_linked_table_peers en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:state_frame fin=state_frame t)by exact(eq_sym Exit).
assert(Top:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp).
unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(ready_instance_unique t top top target row(proj1(truncate_row_frame fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(truncate_row_frame s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(truncate_row_frame fin t top peer Exit Done)Sep).
Qed.
End Qz178f.

Module Qz1790.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz160e Qz15fb.
Import Qz15d4.
Import Qz160f Qz1604 Qz1610 Qzd59 Qz2f5 Qz99a.
Import Qz178f.
Theorem register_storage_miss_peers {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:apart_from(fun b n=>b=log /\n=journal_bytes)src).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid next src Ready Z)as(Src & Empty & _).
assert(Apart:apart_from(instance_segments src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(registered_publication_frames_all mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:truncate_row mid next peer).
{ apply(raise_row_bound mid hp next peer);[|lia];apply(truncate_row_segments s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp peer b n Before Seg);unfold contained_word in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(row_segments_below s hp peer b n Before Bs).
pose proof(instance_span mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qz1790.

Module Qz1791.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz160e Qz15fb.
Import Qz1601 Qz135a.
Import Qz1610 Qz1602.
Import Qz1603.
Theorem storage_pointer_keeps_older_region {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")ptr ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_outer_publication,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(named_jset_run s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(journal_linked_table_frame en fin hp log outer key ptr rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart s hp outer b n Row Older)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End Qz1791.

Module Qz1792.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz160e Qz15fb.
Import Qz15d4.
Import Qz160f Qz1604 Qz1610 Qzd59 Qz2f5 Qz99a.
Import Qz1791.
Theorem storage_miss_keeps_older_region {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_write_miss,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer base len Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros base len c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(storage_pointer_keeps_older_region mid t next log outer hp key b n
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold contained_word in Cell;lia.
Qed.
End Qz1792.

Module Qz1793.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Theorem reserved_tables_across_older_frame {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem older_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
apply Write;lia. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qz1793.

Module Qz1794.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Theorem storage_miss_rollback_directory {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->storage_query_at s hp outer addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\has_word t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(journal_before_linked_row s hp log outer Row L)as Away;set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 Row)Away)|intros r q [<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(register_storage_miss_peers s t hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,contained_word tx 72 x ->memory t x=memory s x).
{ exact(storage_miss_keeps_older_region s t hp log outer addr P [] tx 72 Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:transaction_storage_directory t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(storage_directory_miss s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(storage_miss_catalog_and_count s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(storage_miss_keeps_rollback_pointers s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(storage_miss_keeps_outer_keys s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(storage_miss_extends_inner_history s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.
End Qz1794.

Module Qz1795.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qzc43 Qza05 Qz15fb Qz70 Qz4d Qz2a0 Qz63.
Import Qz15fc Qz1782.
Lemma reached_value_publication_prefix {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached value_publication_tail s value_publication en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem value_write_jset_frame {F}(s t:state 64 F)hp row key ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "inner")(table_address row) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached value_publication_tail s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped en /\has_word en(strlit "t")(table_address row) /\has_word en(strlit "key")key /\has_word en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(reached_value_publication_prefix s t hp ret M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(reached_named_jset_run u last row hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qz1a3.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _ (conj _ _))))))))))).
- change(mapped(state_frame en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal (@globals 64 F)Entry)G).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
- intros x B;change(memory(state_frame en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qz1795.

Module Qz1796.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz15fe Qz1787 Qz1788 Qz1633 Qz163b Qz1618 Qz1617.
Theorem journal_set_updates_key_regions {F}(s t:state 64 F)hp log outer key value n ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n(heap_next hp(n2w(table_bytes outer)))<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,retained_inner_layout next outer top r /\truncate_row fin top r).
{ assert(Same:retained_inner_layout next outer top outer)by(unfold retained_inner_layout;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(raise_row_bound fin next top outer);[exact(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj Same(raise_row_bound fin next top outer Keep More)).
+ unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);exact(conj(relocated_inner_layout fin next outer top ns ord Moved More)Moved). }
destruct After as(r & Line & Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|fold next;lia|exact(truncate_row_frame fin t top r Frame Ready)|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.

apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.
End Qz1796.

Module Qz1797.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Import Qz1636 Qz1633 Qz162f.
Theorem jset_returns_peer_keys {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=table_address target in
truncate_row s hp target ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(TargetB:truncate_row b hp target)by exact(truncate_row_data s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=table_bytes target)by exact(journal_lookup_key_width b hp target bytes TargetB Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_journal log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qz1797.

Module Qz1798.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz15fe Qz1787 Qz1788 Qz1633 Qz163b Qz1618 Qz1617.
Import Qz1796 Qz1797 Qz1640 Qz1612 Qz135a.
Theorem inner_jset_updates_all_keys {F}(s t:state 64 F)hp log outer key value n ret tx rows:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
List.In outer rows ->(forall r,List.In r rows ->truncate_row s hp r) ->inner_key_history s tx log(w2n n)hp rows ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall top row,heap_ptr_at t top ->truncate_row t top row ->table_address row=table_address outer ->
inner_key_history t tx log(w2n n+1)top(row::keep_other_storage_rows row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order & Keys).
destruct(journal_set_updates_key_regions s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)
as(stop & target & P & A & Grow & Target & R & Done).
unfold heap_ptr_at in Pt,P;rewrite Pt in P;injection P as <-.
assert(Eq:target=row)by(exact(ready_instance_unique t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q [<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply other_storage_rows in Other as(In & Diff);destruct(Hist q In)as(OldOrder & OldKeys);split;[exact OldOrder|].
pose proof(jset_returns_peer_keys _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T (Ready q In) Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)(heap_next hp(n2w(table_bytes outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(journal_key_region_grow _ q k top Reg);lia|exact Peer].
Qed.
End Qz1798.

Module Qz1799.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz15fc Qz1795 Qz1798 Qz1796 Qz1797 Qz135a.
Theorem value_write_updates_rollback_keys {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->88<=w2n log ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
forall top row,heap_ptr_at t top ->truncate_row t top row ->table_address row=table_address src ->
retained_journal_keys t log(w2n n+1)top outer /\inner_key_history t tx log(w2n n+1)top(row::keep_other_storage_rows row rows).
Proof.
intros M Dir Ix Count Room Low T K Q (Sets & Dels) Run Outer Prior top row Pt Rt Id.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & Rows & _) & _).
destruct(value_write_jset_frame s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *;pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,truncate_row s hp r ->truncate_row en h r).
{ intros r Row;apply(raise_row_bound en hp h r);[apply(truncate_row_segments s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(row_segments_below s hp r b len Row Seg);unfold contained_word in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,retained_journal_keys s log(w2n n)hp r ->retained_journal_keys en log(w2n n)h r).
{ intros r Past;apply(retained_keys_transport s en log(w2n n)(w2n n)hp h r r (N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(journal_key_region_grow hp r k h Reg);lia|exact Past]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Rows src Ix)as(Src & _ & Log & _);assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:storage_query_at en h src addr).
{ destruct Q as[Z|(Alloc & F' & Sep)];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite Old;[exact Z|].
pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:heap_ptr_at fin top)by(change(heap_ptr_at(state_frame fin)top);rewrite <-Exit;exact Pt).
assert(Rf:truncate_row fin top row)by(exact(truncate_row_frame t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,heap_next;apply aligned_align).
destruct(Prior src Ix)as(_ & OldSrc).
destruct(journal_set_updates_key_regions en fin h log src addr hp n rv(Ready src Src) He ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Je C
(journal_before_linked_row s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia) N(Move src OldSrc)U Ev)as(stop & updated & Hs & _ & More & _).
unfold heap_ptr_at in Hs;rewrite P in Hs;injection Hs as <-.
change(retained_journal_keys(state_frame t)log(w2n n+1)top outer /\inner_key_history(state_frame t)tx log(w2n n+1)top(row::keep_other_storage_rows row rows));rewrite Exit;split.
- pose proof(jset_returns_peer_keys _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia) Je C N Tab(Ready outer R) A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(retained_keys_transport fin fin log(w2n n+1)(w2n n+1)(heap_next h(n2w(table_bytes src)))top outer outer (N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(journal_key_region_grow _ outer k top Reg);lia|exact Other].
- refine(inner_jset_updates_all_keys en fin h log src addr hp n rv tx rows(Ready src Src) He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C
(journal_before_linked_row s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia) N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+ intros q I;exact(Ready q(proj1(Rows q I))).
+ intros q I;destruct(Prior q I)as(OldOrder & Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End Qz1799.

Module Qz179a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz15fc Qz1795 Qz1609.
Theorem value_write_journal_history {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->table_bytes src=32 ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers s log(w2n n)outer rows ->journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
retained_journal_pointers t log(w2n n+1)outer rows /\journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows).
Proof.
intros M Dir Ix Width Count Low T K (Sets & Dels) Run Past Hist.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & _) & Owned).
destruct(value_write_jset_frame s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *;pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:ordered_journal_updates(function_body guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Ev)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(jset_before_publication_frame _ _ en fin h log (table_address src) rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C Tab (reached_root _ _) Ev)
as(z & last & next & len & Rz & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(state_frame fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(append_count_exact z last false rv n(path_code _ _ (proj1 Me) _ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+ assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Pre:retained_journal_pointers en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _) by lia;exact(Past i Lt)).
change(retained_journal_pointers(state_frame t)log(w2n n+1)outer rows);rewrite Exit.
exact(returning_jset_rollback_history en fin h log n(table_address src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key
(raise_row_bound en hp h outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned) Pre Low U Ev).
+ set(A:=known_journal_table s tx(table_address outer)rows).
assert(Pre:journal_targets en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab' & Key' & Saved & Allowed);exists a,k,v;rewrite !(Keep _) by lia;auto).
assert(Good:A(table_address src)h)by(right;right;exists src;auto).
destruct(returning_jset_journal_catalog en fin h log n (table_address src) rv A Me He ltac:(lia)ltac:(lia) Je C N Tab Good Pre Low U Ev)as(_ & _ & _ & _ & _ & _ & Done).
change(journal_targets(state_frame t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End Qz179a.

Module Qz179b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz1600.
Import Qz1602 Qz135a.
Theorem value_write_updates_separated_registry {F}(s t:state 64 F)hp log outer inner pre post key ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->apart_from(fun b n=>b=log /\n=journal_bytes)inner ->
apart_from(instance_segments outer)inner ->mapped s ->has_word s(strlit "inner")(table_address inner) ->has_word s(strlit "key")key ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
owned_terminal_table s(table_address outer)bits(registered_storage_table(List.app pre(inner::post))) ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists top updated,heap_ptr_at t top /\aligned 3 top /\w2n hp+32<=w2n top<=w2n heap_limit /\truncate_row t top outer /\
table_address updated=table_address inner /\table_bytes updated=table_bytes inner /\truncate_row t top updated /\
owned_terminal_table t(table_address outer)bits(registered_storage_table(List.app pre(updated::post))) /\indexed_inner_values t outer(List.app pre(updated::post)) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)inner ->truncate_row t top peer /\apart_from(instance_segments peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(value_publication_prefix s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=heap_next hp(n2w 32))in *.
destruct(named_jset_run u last inner hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,reusable_instance_ready s hp r ->forall b len x,instance_segments r b len ->contained_word b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)b len x S Cell.
change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S);unfold contained_word in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal (@globals 64 F)Entry)Gl).
assert(Ri:truncate_row en next inner)by exact(raise_row_bound en hp next inner(truncate_row_segments s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:root_known_empty en(table_address inner) \/resident_table_query(table_address inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)).
{ destruct Q as[Z|Res].
- left;unfold root_known_empty,gas_cell in *;rewrite(Words inner(proj1 Inner)(table_address inner)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(journal_updates_storage_registry en fin next log outer inner pre post key hp rv
(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row De Be Keep)ltac:(lia))Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu) Te Ke Ve Qe(owned_terminal_segments s en hp outer _ _ Row De Keep Owned)Body)
as(top & updated & Pt & A & Grow & R & Id & Width & Done & O & I).
destruct(journal_linked_table_peers en fin next log inner key hp rv Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Linked & Peers).
unfold heap_ptr_at in Hp,Pt;rewrite Pt in Hp;injection Hp as <-.
assert(Eq:target=updated)by exact(ready_instance_unique fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n heap_limit)by lia;refine(conj A(conj Range(conj(truncate_row_frame fin t top outer Frame R)(conj Id(conj Width(conj(truncate_row_frame fin t top updated Frame Done)_)))))).
split;[change(owned_terminal_table(state_frame t)(table_address outer)bits(registered_storage_table(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(indexed_inner_values(state_frame t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(raise_row_bound en hp next peer(truncate_row_segments s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved & ApartUpdated).
exact(conj(truncate_row_frame fin t top peer Frame Preserved)ApartUpdated).
Qed.
End Qz179b.

Module Qz179c.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1799 Qz179a Qz15fc Qz179b.
Theorem storage_value_rollback_directory {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->segment_apart tx 72 log journal_bytes ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)rows(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & Rs & _);destruct(Rs src Ix)as(Src & (Width & _) & Log & Sep).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log src Src Log)as Away.
destruct(value_write_journal_history s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt & Room & Ptr' & Hist').
destruct(List.in_split _ _ Ix)as(pre & post & Split).
destruct(value_write_updates_separated_registry s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap (journal_before_linked_row s hp log outer Row L)
Away Sep M T K Query ltac:(rewrite <-Split;exact Owned)Run)as(top & row & Pt & A & Grow & R & Id & W & Linked & Own & Index & Rest).
assert(Registry:=updated_inner_registry rows src row Ix Id ltac:(congruence)Width).
destruct(value_write_updates_rollback_keys s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter & EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(storage_value_keeps_older_region s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::keep_other_storage_rows row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+ refine(conj _(conj (Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
* rewrite Stable by(cbn;tauto);exact Ts.
* lia.
* lia.
* rewrite Stable by(cbn;tauto);exact J.
* rewrite Stable by(cbn;tauto);exact Cap.
* exact(storage_directory_hit s t hp top log buf outer rows src row SD Ix Id ltac:(congruence) R Linked Rest).
* rewrite Split;eapply owned_terminal_mono;[intros v Prev;exact(registered_storage_rebase pre src post row v ltac:(congruence)Prev)|exact Own].
+ eapply retained_journal_rebase;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix' & Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qz179c.

Module Qz179d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1794 Qz179c Qz1605 Qz15fc.
Theorem storage_selection_miss_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->storage_query_at s hp outer addr ->
has_word s(strlit "key")key ->eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+2) /\
journal_targets t log(w2n n+2)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached storage_selection_and_write s storage_selection s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached storage_selection_and_write s storage_write_miss s).
{ pose proof(branch_run storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))) s (n2w 1) Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached storage_selection_and_write s q st ->ordered_journal_updates q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(storage_miss_rollback_directory s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query (Sub _ _ Rmiss) Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:registered_storage_table srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log outer R L))|intros r q [<-|[]][<-|[]];congruence]. }
destruct(register_storage_miss_peers s u hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:journal_targets u log(w2n n+1)(known_journal_table u tx(table_address row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(storage_value_rollback_directory u t tx mid log buf row srcs (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold has_word;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj (eq_trans Id' Id)(conj D'(conj _ (conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End Qz179d.

Module Qz179e.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1799 Qz179a Qz15fc Qz179b.
Import Qz60 Qz179c Qz1605.
Theorem storage_selection_hit_history {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->segment_apart tx 72 log journal_bytes ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)]) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)rows(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q (Sets & Dels) Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(At:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:ordered_journal_updates value_publication_tail u log)by(split;intros x R;[apply Sets|apply Dels];eapply reached_trans;eassumption).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address src))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address src))s)in *.
assert(T:has_word u(strlit "inner")(table_address src))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word u(strlit "key")addr)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(storage_value_rollback_directory u t tx hp log buf outer rows n src addr ret M (transaction_directory_same_frame s u _ _ _ _ _ _ eq_refl Dir) Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qz179e.

Module Qz179f.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607 Qz1611.
Lemma runtime_tables_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h & _ & _ & _ & H & A & Fit & _).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F)Frame).
apply(reserved_tables_across_older_frame s t bs tx msg fence first h h owns Runtime H);[unfold heap_ptr_at;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|intros x _;rewrite(f_equal (@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End Qz179f.

Module Qz17a0.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618.

Import Qzdde Qz1630.
Import Qz51 Qz1418 Qz162a Qz162d Qz1784 Qz260.
Lemma typed_delete_increment_frame {F} root(start s t:state 64 F)hp log n outer x y ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")(table_address outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_after_guard s ->evaluate(delete_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=table_address outer) in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(deleted_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma typed_jdel_publication {F} root(start s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->reached root start (function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists z fin n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=table_address outer) in *.
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem D0 B0 Row)).
destruct(typed_delete_increment_frame root start b last hp log n outer (Word x)(Word y) ret Rb Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz17a0.

Module Qz17a1.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618 Qz1630.
Import Qz1636 Qz1633 Qz162f.
Import Qz17a0 Qz162d Qz162a Qz1418 Qz1784 Qz260 Qz51.
Theorem jdel_returns_typed_keys {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=table_address target in
truncate_row s hp target ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Rt:truncate_row b hp target)by exact(truncate_row_data s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=table_bytes target)by exact(journal_lookup_key_width b hp target bytes Rt Tb Read).
split.
- destruct(typed_delete_increment_frame root start b last hp log n target (Word x)(Word y)ret Rt Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count) Room ltac:(pose proof(w2n_lt hp);lia) Tb Old V Tail)
as(z' & fin' & Seen & Pub' & Last & Cl' & Az & Sp & Names & _).
rewrite(f_equal (@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(append_count_exact z' fin' true ret n(path_code _ _ (proj1 Mstart) _ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_delete log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qz17a1.

Module Qz17a2.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618.

Import Qzdde Qz1630.
Import Qz51 Qz1418 Qz162a Qz162d Qz1784 Qz260.
Import Qz17a0 ProtectedGlobal.
Theorem jdel_heap_frontier {F}(s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/heap_ptr_at t(heap_next hp(n2w(table_bytes outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(typed_jdel_publication _ s s t hp log outer ret Row M H Fit Bound J Cap T (reached_root _ _)Run)
as[Same|(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)publish_delete=true)by(vm_compute;reflexivity).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(heap_next hp(n2w(table_bytes outer))))).
rewrite(globals_check_sound k _ (@routine_keeps_global_sound F k 16) _ Q z last _ (path_code _ _ (proj1 M)_ _ Site) Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz17a2.

Module Qz17a3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qzdb Qz3 Qz1 Qz46 Qzd57 Qzdd9 Qz162d Qz1418 Qz17 Qz2ff Qzf17 Qz50 Qz51 Qz19d Qz7e Qzddf Qz684 Qza12 Qz16f0 Qzd6c Qz5 Qz162 Qz1a2 Qz4b.

Open Scope N_scope.

Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del")
[Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:
publish_delete=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:
exists proto,FLOOKUP guest_table(strlit "htab_del")=
Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma increment_journal_state {F}(s t:state 64 F):
evaluate(journal_increment,s)=(None,t) ->
exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as <-;exists x;reflexivity.
Qed.

Import Qz13e7.
Theorem runtime_jdel_prepares_table_delete_frame_named {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a) /\
exists hp next,heap_ptr_at s hp /\heap_ptr_at en next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(jdel_publication_layout root start s t hp log ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) Log Cap Visit Run)
as[Early|(z & finish & next & Here & Pub & Exit & Al & Span & Names & Domain & Byte & Frame & Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(returning_sequence journal_increment (Seq delete_call(panLang.Return(Const(n2w 0))))
z finish ret eq_refl Pub)as(u & Inc & Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(returning_sequence delete_call (panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)
as(after & Call & End).
destruct(increment_journal_state z u Inc)as(count & ->).
set(u:=set_global(strlit "journal_n")count z)in *.
assert(NamesU:globals u=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z |+(strlit "journal_n",count)=
(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:heap_ptr_at u next).
{ unfold heap_ptr_at;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(runtime_tables_across_journal s u bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(returning_local_call u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)
as(body & ls & rt & value & last & Entry & Body & Return & _).
pose proof Entry as(vs & Args & Look & Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _ (or_introl eq_refl)),(Locals _ (or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto & Decl).
pose proof(path_code _ _ (proj1 Map) _ _ AtCall)as Code.
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(At:reached root start(function_body guestFn_htab_del)en)
by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:has_word en(strlit "t")tab /\has_word en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end;
[injection Look as <- <-;split;reflexivity|discriminate Look]. }
pose proof(runtime_msg_state_frame u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(direct_return_frame _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+ intros off Fit;unfold gas_cell;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
* left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ split.
* intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
* exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem runtime_jdel_prepares_table_delete_frame {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a) /\
exists hp next,heap_ptr_at s hp /\heap_ptr_at en next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame_named root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Body & End & Live & Table & Operand & Fields & Keep & hp & top & Ptr & Stop & Al & Span & Bs & Ts & _ & _ & Dom & Byte & Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.

Theorem runtime_jdel_prepares_table_delete {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log
builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Eval & End & Live & Table & Operand & Fields & Keep & _)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End Qz17a3.

Module Qz17a4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz17a3 Qzdee Qz51.
Theorem journal_remove_registered_table {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->
(forall hp,heap_ptr_at s hp ->truncate_row s hp outer) ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\truncate_row t top outer /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Frame & _ & Te & Ke & _ & _ & hp & top & H & Ptr & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;destruct Tables as(hp & xs & ys & zs & H & A & Fit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);specialize(Row hp H).
pose proof(truncate_row_data s t hp outer Same D B Row)as R.
pose proof(owned_terminal_segments s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold heap_ptr_at;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(indexed_values_of_terminals t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(remove_registered_table en fin top outer prior rv (raise_row_bound en hp top outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
(owned_terminal_segments s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R & V & Index).
assert(P:heap_ptr_at fin top)by(unfold heap_ptr_at;rewrite(Qzdee.delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(truncate_row_frame fin t top outer Frame R)_))).
change(owned_terminal_table(state_frame t)(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values(state_frame t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qz17a4.

Module Qz17a5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz17a3 Qzdee Qz51.
Import Qz17a4 Qz1612 Qzdeb.
Theorem journal_delete_storage_directory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
heap_ptr_at s hp ->storage_directory s hp log key outer prior ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\storage_directory t top log key outer prior /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R & JL & Old & Pair).
destruct(journal_remove_registered_table s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(journal_before_linked_row s hp log outer R JL) M T K ltac:(intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact R)Owned Run)
as(top & Pt & Al & Fit & Row & Own & Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:w2n hp<=w2n top ->
(forall r,List.In r prior ->truncate_row t top r) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\storage_directory t top log key outer prior /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;unfold heap_ptr_at in Pt,H;rewrite Names,H in Pt;injection Pt as <-.
apply Finish;[lia|intros r In;exact(truncate_row_data s t hp r Same D B(proj1(Old r In)))].
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:heap_ptr_at t next)by(change(heap_ptr_at(state_frame t)next);rewrite Exit;change(heap_ptr_at fin next);unfold heap_ptr_at;rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold heap_ptr_at in Same,Pt;rewrite Pt in Same;injection Same as <-.
assert(Prefix:forall r,truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->truncate_row en top r).
{ intros r Before Low;apply(raise_row_bound en hp top r);[|lia];apply(truncate_row_segments s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(row_segments_below s hp r b len Before Seg).
pose proof(journal_before_linked_row s hp log r Before Low log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df & _ & Bf & _).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q & _ & L & Sep).
apply(truncate_row_frame fin t top r Exit);apply(truncate_row_segments en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c & k & Cs & Start & End).
specialize(Sep c k b len Cs Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia.
Qed.
End Qz17a5.

Module Qz17a6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz17a3 Qzdee Qz51.
Import Qz17a4 Qz1612 Qzdeb.
Import Qz1603 Qz17a5 Qz1614 Qzb06 Qzd59 Qz2f5.
Theorem journal_delete_transaction_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer prior ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K (Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned) Run.
intros x [Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia].
Qed.
End Qz17a6.

Module Qz17a7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz973 Qzdb Qz3 Qz1 Qz2f4 Qz7f Qz320 Qz431 Qz942 Qz196 Qz19d Qz31f Qz7e Qz50 Qz46a Qz5 Qz4c0 Qz1a2.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:
clear_storage=Dec(strlit "outer")One(gas_load(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.

Local Definition delete_entry(p:prog 64):bool:=
match p with DecCall k _ f [Var Local tab;Var Local key] (Seq (If (Cmp asm.Equal _ _) (panLang.Return _) panLang.Skip) (Seq (If (Cmp asm.NotLower _ _) _ _) _))=>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&
bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key")
|_=>false end.
Local Definition is_delete f:=bool_decide(f=strlit "jdel").
Local Definition clear_del_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition clear_del_operands(xs:list(exp 64)):bool:=
match xs with [Var Local tab;Var Local key]=>
bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr")
|_=>false end.
Definition delete_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>is_delete f|_=>false end.
Local Definition wrong_clear_delete(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_delete f&&negb(clear_del_operands xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Definition delete_parent(p:prog 64):bool:=
match p with Seq a b=>delete_site a&&negb(delete_site b)|_=>false end.

Local Example delete_parent_checked:
forallb(declaration_origin delete_site(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_site delete_parent)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent delete_site delete_parent)(fun _=>true)clear_tail=true /\
delete_site clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma reached_clear_delete_parent {F}(en s:state 64 F)site:
code en=guest_table ->reached clear_tail en site s ->delete_site site=true ->
exists p,reached clear_tail en p s /\delete_parent p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl & Parents & Root & Off).
destruct(reached_incoming delete_site delete_parent (fun _=>false) Decl Parents
clear_tail en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[delete_parent]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold delete_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Local Example storage_clear_delete_checked:
forallb(declaration_origin delete_entry is_delete)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent delete_entry(fun _=>false))(fun _=>true)clear_storage=true /\
delete_entry clear_storage=false /\delete_entry journal_del=true /\
forallb(excluded_entry wrong_clear_delete clear_callee)(functions guestAst)=true /\
excludes_site wrong_clear_delete clear_callee clear_storage=true /\
forallb(excluded_entry delete_parent clear_callee)(functions guestAst)=true /\
scoped_slot(strlit "outer")delete_parent clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_del_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma clear_del_operands_checked xs:clear_del_operands xs=true ->xs=clear_del_args.
Proof.
unfold clear_del_operands;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.

Theorem clear_storage_delete_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached clear_storage en journal_del s ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs en(tx+n2w 32)%w /\gas_cell en tx 32=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe & NoOther & Pres).
destruct(reached_incoming delete_entry (fun _=>false) is_delete Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_clear_delete clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=clear_del_args).
{ apply clear_del_operands_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];change(negb(clear_del_operands args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:delete_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(path_code _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Within)];[rewrite <-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(gas_load(strlit "ts")32)=Some ?v|-_ =>
destruct(table_field_loaded en(strlit "ts")32 v Read)as(holder & tab & G & Access & Cell & ->)
end.
rewrite Tx in G;injection G as <-.
destruct(reached_clear_delete_parent (set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)
as(parent_site & ReachedParent & Parent).
pose proof(scoped_slot_sound (strlit "outer")delete_parent clear_callee NoOther clear_tail Pres
(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:has_word caller(strlit "outer")tab).
{ unfold has_word;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.

Theorem clear_storage_delete_reached_caller {F}(en s:state 64 F):
code en=guest_table ->reached clear_storage en journal_del s ->
exists site caller,reached clear_storage en site caller /\delete_site site=true /\
state_frame s=state_frame caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming delete_entry (fun _=>false) is_delete Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End Qz17a7.

Module Qz17a8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz17a3 Qzdee Qz51.
Import Qz17a4 Qz1612 Qzdeb.
Import Qz1603 Qz17a5 Qz1614 Qzb06 Qzd59 Qz2f5.
Theorem journal_delete_transaction_directory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer prior ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log key outer prior /\indexed_inner_values t outer prior.
Proof.
intros Tables Lo Hi Order M T K (Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned) Run.
destruct(journal_delete_storage_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret
Tables Lo Hi J Cap M T K H Dir Owned Run)as(top & Pt & Al & Size & Done & Own & Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite frame_slot_offset by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(SlotT:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Valid|unfold gas_cell in *;change(memory t x=panSem.Word(table_address outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf & Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(run_keeps_key _ _ (proj1 message_transaction_pointer)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(run_keeps_key _ _ (proj2 Jf)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(run_keeps_key _ _ (proj2 Cf)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import Qz17a7.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
End Qz17a8.

Module Qz17a9.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Theorem framed_storage_journal_history {F}(s t:state 64 F)tx hp top log outer rows count:
w2n tx+72<=dimword 64 ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->preserves_rollback_records s t tx log ->
journal_targets s log count(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log count outer rows ->retained_journal_keys s log count hp outer ->inner_key_history s tx log count hp rows ->
journal_targets t log count(known_journal_table t tx(table_address outer)rows) /\
retained_journal_pointers t log count outer rows /\retained_journal_keys t log count top outer /\inner_key_history t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Frame;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Move:forall r,retained_inner_layout hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab & key & old & T & K & V & Cases).
exists tab,key,old;rewrite !(Word _) by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(restored_tx_slot s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia) Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _) by lia;exact(Ptr i Lt)|split].
+ apply(retained_keys_transport s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(retained_inner_key hp outer top outer key (Move outer))|exact Keys].
intros i off Lt [->| ->];apply Word;lia.
+ refine(surviving_inner_key_history s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qz17a9.

Module Qz17aa.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Import Qz17a1 Qz17a2 Qz17a6 Qz17a8 Qz1638 Qz51 Qz17a9.
Theorem journal_delete_rollback_directory {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:
runtime_message_tables s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=journal_capacity ->
journal_targets s log(w2n count)(known_journal_table s tx(table_address outer)rows) ->retained_journal_pointers s log(w2n count)outer rows ->
retained_journal_keys s log(w2n count)hp outer ->inner_key_history s tx log(w2n count)hp rows ->
88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,heap_ptr_at t top /\w2n hp<=w2n top /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=journal_capacity /\
((c=count /\top=hp) \/(w2n c=w2n count+1 /\top=heap_next hp(n2w(table_bytes outer)))) /\
transaction_storage_directory t tx top log key outer rows /\journal_targets t log(w2n c)(known_journal_table t tx(table_address outer)rows) /\
retained_journal_pointers t log(w2n c)outer rows /\retained_journal_keys t log(w2n c)top outer /\inner_key_history t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(journal_delete_transaction_directory s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top & Grow & Dt & Index).
pose proof D as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof Dt as(_ & _ & _ & _ & Ht & _).
pose proof(row_segments_below s hp outer(table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(memory_globals t=memory_globals s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold heap_ptr_at in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+ rewrite G;exact C.
+ refine(framed_storage_journal_history s t tx hp hp log outer rows(w2n count) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=heap_next hp(n2w(table_bytes outer))).
{ destruct(jdel_heap_frontier s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold heap_ptr_at in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=heap_next hp(n2w(table_bytes outer)))in *.
assert(Save:forall r,truncate_row s hp r ->retained_journal_keys s log(w2n count)hp r ->
FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<journal_capacity /\retained_journal_keys t log(w2n count+1)top r).
{ intros r R Past;destruct(jdel_returns_typed_keys _ s s t hp log count ret outer r Row M H Fit ltac:(lia) Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End & Room & Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=journal_capacity)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+ destruct(returning_jdel_journal_catalog s t hp log count(table_address outer)ret (known_journal_table s tx(table_address outer)rows) M H Fit ltac:(lia) Log Limit C T (or_intror(or_introl eq_refl)) Hist Low Updates Run)
as[Bad|(_ & _ & _ & _ & _ & _ & Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab & copied & old & W1 & W2 & W3 & Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold gas_cell;rewrite(journal_delete_transaction_words s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct(returning_jdel_rollback_history s t hp log count(table_address outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
* split;[exact Ks|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End Qz17aa.

Module Qz17ab.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59 Qz2f5 Qz99a.
Import Qz1615 Qz17e Qz170f.
Lemma storage_segment_above_header {F}(s:state 64 F)hp r b n:
truncate_row s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qz17ab.

Module Qz17ac.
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
Import Qz1 Qz159 Qzd57 Qzd83 Qzdd8 Qzdd7 Qzdd6 Qz191 Qz17 Qz7e Qz50 Qz5 Qz49 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz162b Qz15f1 Qz1419 Qzdd6 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz1618.

Import Qzdde Qz1630.
Import Qz51 Qz1418 Qz162a Qz162d Qz1784 Qz260.
Import Qz17a0 ProtectedGlobal.
Import Qzddf Qz1781.
Lemma returning_jset_count {F}(s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(jset_before_publication_frame _ s s t hp log tab ret M H Fit Bound J Cap T (reached_root _ _)Run)
as(z & fin & top & m & Site & Ev & Exit & Cl & A & Range & Nm & Room & G & _).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
split;[|exact Room]. rewrite(f_equal (@globals 64 F)Exit:globals t=globals fin).
apply(append_count_exact z fin false ret n(path_code _ _ (proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma returning_jdel_count {F}(s t:state 64 F)hp log n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(returning_delete_append_ready s t ret M ltac:(exists(n2w journal_capacity);split;[exact Cap|right;reflexivity])Run)
as[Same|(_ & m & Nm & Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
destruct(jdel_publication_layout _ s s t hp log ret M H Fit Bound J Cap (reached_root _ _)Run)
as[Same|(z & fin & top & Site & Ev & Exit & A & Range & G & _)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal (@globals 64 F)Exit:globals t=globals fin).
apply(append_count_exact z fin true ret n(path_code _ _ (proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End Qz17ac.

Module Qz17ad.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz973 Qzdb Qz3 Qz1 Qz2f4 Qz7f Qz320 Qz942 Qz196 Qz50 Qz19d Qz31f Qz7e Qz5 Qz1a2.
Import Qz46a.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation setter := (function_body guestFn_htab_set).

Local Definition set_entry(p:prog 64):bool:=
match p with Dec a _ _ (Dec b _ _ (DecCall c _ f _ (Dec _ _ _ _)))=>
bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&
bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition clear_set_args:=[gas_load(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition clear_set_operands(xs:list(exp 64)):bool:=
match xs with [panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>
bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&
bool_decide(k=strlit "k")&&bool_decide(v=n2w 1)
|_=>false end.
Local Definition wrong_clear_set(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(clear_set_operands xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Example storage_clear_set_checked:
forallb(declaration_origin set_entry is_set)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent set_entry(fun _=>false))(fun _=>true)clear_storage=true /\
set_entry clear_storage=false /\set_entry setter=true /\
forallb(excluded_entry wrong_clear_set clear_callee)(functions guestAst)=true /\
excludes_site wrong_clear_set clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example table_set_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma clear_set_operands_checked xs:clear_set_operands xs=true ->xs=clear_set_args.
Proof.
unfold clear_set_operands;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G & Off) & Name) & Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.

Theorem clear_storage_set_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached clear_storage en setter s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs s(tx+n2w 24)%w /\gas_cell s tx 24=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key /\has_word s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(reached_incoming set_entry (fun _=>false) is_set Decl Parents
clear_storage en s setter Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_clear_set clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=clear_set_args).
{ apply clear_set_operands_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];change(negb(clear_set_operands args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[gas_load(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(gas_load(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(table_field_loaded caller(strlit "ts")24 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qz17ad.

Module Qz17ae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz2ff.
Import Qz1227 Qzd78.
Import Qz15fc Qz15fb Qz15fd.
Import Qz60 Qz2a0 Qz1605.
Import Qz1607 Qz1606.

Import Qz1608.
Import Qz1609 Qz160d Qz160c Qz160b Qzc77 Qz316 Qz319 Qz2f4 Qz78e Qz40a Qz1d.
Import Qz1612 Qz1613.
Import Qz1614 Qzf76 Qzd59.
Import Qz1615 Qz17e Qz170f.
Import Qz17ab Qz17a8 Qz17ad Qz1619 Qz464 Qz65a Qz51 Qzf0b Qz99a Qz6b7 Qz2f5.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
End Qz17ae.

Module Qz17af.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Import Qzefa Qz1615 Qz6b0 Qz17ad Qz1227 Qz17ae Qz17a9 Qz1627 Qz2f5.
Definition rollback_history_at {F}(s:state 64 F)tx hp log outer rows n:=
FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=journal_capacity /\
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) /\retained_journal_pointers s log(w2n n)outer rows /\
retained_journal_keys s log(w2n n)hp outer /\inner_key_history s tx log(w2n n)hp rows.
Theorem runtime_tx_row_owned {F}(s:state 64 F)bs tx msg fence first owns hp spec r:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->List.In spec tx_rows ->
leaf_table_slot s tx(record_offset spec)(table_address r) ->reusable_instance_ready s hp r ->apart_from owns r.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H I Sl Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(catalog_member_address s tx _ _ spec _ Tr I Sl)as(q & Q & Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ & Apart).
assert(q=r)by exact(reusable_address_unique s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End Qz17af.

Module Qz17b0.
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
Import Qz464 Qz2a0 Qz3 Qzddd Qz1 Qzd57 Qzdd9 Qzdd7 Qz17 Qz196 Qz7e Qz50 Qzc2c Qz5 Qz162 Qz4b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdde Qz162b Qz15f1 Qz1419 Qz696 Qz15e6 Qz9fd Qz15f0 Qze1d Qz19d Qza12 Qz68d Qzdb.
Import Qz162c Qz162e Qz162f Qz2ff Qz1a3 Qz51 Qz1418.

Import Qz1631 Qz1632 Qz1633 Qz1634 Qz1618 Qz1617 Qzdd6 Qz46 Qz39b.
Import Qz1636 Qzc77 Qz40a Qz163b.
Lemma journal_keys_at_returned_frontier {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:
let p:=if deleting then publish_delete else publish_journal in
mapped s ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->n<=journal_capacity ->ordered_journal_updates root s log ->
reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->
heap_ptr_at z before ->w2n before<=w2n heap_limit ->heap_ptr_at t after ->
retained_journal_keys z log n before row ->retained_journal_keys t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:journal_control p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(published_keys_at_return root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:allocated_through(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(returning_marked_heap_floor p z fin(w2n before)ret (path_code _ _ (proj1 M)_ _ Site)
ltac:(destruct deleting;reflexivity) ltac:(destruct deleting;reflexivity) ltac:(destruct deleting;reflexivity) Floor Run)as(top & Ptr & Grow & _).
unfold heap_ptr_at in Final;rewrite(f_equal (@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as <-.
intros i I Target;destruct(Keep i I Target)as(key & K & stop & A & B & L & R & Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem journal_set_keys_at_exit {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->truncate_row s hp row ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp row ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->retained_journal_keys t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(jset_records_copied_keys _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exact(journal_keys_at_returned_frontier false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia) U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem journal_delete_keys_at_exit {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->truncate_row s hp row ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp row ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s \/retained_journal_keys t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(jdel_records_copied_keys _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as[Same|(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exact(journal_keys_at_returned_frontier true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia) U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qz17b0.

Module Qz17b1.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde Qzddf.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Import Qz17af Qz17b0 Qz17ac Qz17a9 Qz51.
Theorem external_journal_history {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:
let body:=if deleting then function_body guestFn_jdel else function_body guestFn_jset in
mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->transaction_storage_directory s tx hp log buf outer rows ->
rollback_history_at s tx hp log outer rows n ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
known_journal_table s tx(table_address outer)rows tab hp ->
ordered_journal_updates body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t top ->(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
exists c,(c=n \/w2n c=w2n n+1) /\rollback_history_at t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C & Cap & Hist & Ptr & Keys & Inner)T K Good U Run Final Words.
destruct Dir as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof(row_segments_below s hp outer(table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(memory_globals t=memory_globals s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold heap_ptr_at in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(framed_storage_journal_history s t tx hp hp log outer rows(w2n n) ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia) Cap(N.le_refl _) Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity).
{ destruct deleting;[destruct(returning_jdel_count s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit C Run);tauto|exact(returning_jset_count s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count & Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows)).
{ destruct deleting.
- destruct(returning_jdel_journal_catalog s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p & z & _ & _ & _ & _ & Done)];tauto.
- destruct(returning_jset_journal_catalog s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p & z & _ & _ & _ & _ & Done);exact Done. }
assert(Save:forall r,truncate_row s hp r ->retained_journal_keys s log(w2n n)hp r ->retained_journal_keys t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(journal_delete_keys_at_exit s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(journal_set_keys_at_exit s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+ intros i I;destruct(Tables i I)as(q & copied & old & W1 & W2 & W3 & Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold gas_cell;rewrite Words;[exact Word|]. unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct deleting.
-- destruct(returning_jdel_rollback_history s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(returning_jset_rollback_history s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
* split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End Qz17b1.

Module Qz17b2.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Import Qzdd9 Qz1615 Qz17ab Qzddf Qz161f.
Theorem journal_prefix_directory {F}(s t:state 64 F)tx hp next log buf outer rows n:
transaction_storage_directory s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+journal_bytes<=w2n tx ->
aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
transaction_storage_directory t tx next log buf outer rows /\forall a,contained_word tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_ & _ & _ & _ & _ & _ & _ & _ & (R & Ord & Rs & _) & _).
assert(Tx:forall a,contained_word tx 72 a ->memory t a=memory s a)by(intros a [L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(transaction_storage_directory_frame s t tx hp next log buf outer rows D TxEnd ltac:(unfold heap_ptr_at;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity) Al Size ltac:(intros k [<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a [(-> & ->)|[Seg|(r & I & Seg)]] Cell;[exact(Tx a Cell)| |].
+ pose proof(row_segments_below s hp outer b len R Seg);pose proof(storage_segment_above_header s hp outer b len R Seg);unfold contained_word in Cell;apply Mem;[left;lia|lia].
+ destruct(Rs r I)as(Rr & _ & Or & _);pose proof(row_segments_below s hp r b len Rr Seg);pose proof(storage_segment_above_header s hp r b len Rr Seg);unfold contained_word in Cell;apply Mem;[left;lia|lia].
Qed.
End Qz17b2.

Module Qz17b3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Import Qzdd9 Qz1615 Qz17ab Qzddf Qz161f.
Lemma journal_prefix_reusable_row {F}(s t:state 64 F)hp next log r:
reusable_instance_ready s hp r ->apart_from(fun b n=>b=log /\n=journal_bytes)r ->
w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
reusable_instance_ready t next r.
Proof.
intros(Base & W & Wide & Live) Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(reusable_contents_frame s t hp next _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End).
pose proof(Apart log journal_bytes b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold contained_word in Cell;unfold segment_apart in Gap;[left;lia|lia].
Qed.
End Qz17b3.

Module Qz17b4.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzdb Qz7f Qz1 Qz5 Qz3 Qz7e Qzdd7 Qzdd6 Qz15f1 Qz15e6 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz17 Qz15fa Qz15ef Qze1d Qz696 Qz68e Qz679 Qz161 Qz4b Qz46 Qz39b Qz15da Qz2ff Qz162 Qz15f0 Qz50 Qze20 Qzc2d Qzc30.
Import Qzdea Qz1603 Qz1615 Qz1612 Qz2f5 Qz1614 Qzd78 Qzf76 Qze57 Qzdee Qzd59 Qz99a Qz15ee Qze55.
Import Qz1616 Qz1617 Qz1618 Qzd57 Qz260 Qz1619.
Import Qz161a Qz161b Qz15f4 Qz15f3 Qz1b ProtectedGlobal Qz93.
Import Qz161c Qz465 Qz19d Qz2a0.
Import Qz161d Qz161f Qz161e Qz67b Qz1a3.

Import Qz1621 Qz1622.
Import Qz1623.

Import Qz6b0 Qz183.

Import Qz1626 Qz1c8.

Import Qz163a.

Import Qz163b Qz163c.

Import Qz1620 Qz1625 Qz163d Qz163e Qz1624.


Import Qz1640 Qz1639 Qz1627 Qzf0b Qz889 Qz9f7.
Import Qz1780 Qz1638 Qz1633 Qz1781.
Import Parameters.
Import Qz1782 Qz15d4 Qz15fb Qz15db Qz1614 Qz1612 Qz1783 Qzd6c Qz684 Qz6ae Qz2f5.
Import Qz1784 Qzdde.
Import Qz1785.
Import Qz1609 Qz178a Qz178c Qz178d Qz178e Qz1790 Qz1613 Qz1792.
Import Qzb06 Qzd59.
Import Qz1793 Qz179d Qz179e Qz1605 Qz1606 Qz1607.
Import Qz40a Qz160d Qz160b Qz179f Qz1611 Qzc77 Qz1d.
Import Qzdd9 Qz1615 Qz17ab Qzddf Qz161f.
Import Qz17ac Qz17af Qz17b1 Qz17b2 Qz17b3 Qz1227.
Theorem external_jset_directory {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_storage_directory s tx hp log buf outer rows ->rollback_history_at s tx hp log outer rows n ->
has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->has_word s(strlit "value")val ->
known_journal_table s tx(table_address outer)rows tab hp ->external_rollback_target s tx hp log outer rows ->
ordered_journal_updates(function_body guestFn_jset)s log ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\w2n c=w2n n+1 /\transaction_storage_directory t tx top log buf outer rows /\rollback_history_at t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r & Target & Ready & Apart)U Run.
unfold has_word in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(returning_jset_writer_frame _ s s t hp log (table_address r) addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T K V (reached_root _ _)Run)
as(en & fin & rv & next & old & At & Ev & Exit & Cl & Te & Ke & Ve & Al & Size & Room & G & Dom & Byte & Mem).
destruct(journal_prefix_directory s en tx hp next log buf outer rows (old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:reusable_instance_ready en next r).
{ refine(journal_prefix_reusable_row s en hp next log r Ready _ (proj1 Size) Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:apart_from(storage_directory_regions tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(setter_frames_storage_directory en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia) Re Sep Me Te Ke Ve Ev)as(top & Grow & Done).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal (@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(separated_row_set_word en fin next r addr val rv a Re (proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size) Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(apart_as_segments _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(external_journal_history false s t tx hp top log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
destruct(returning_jset_count s t hp log n(table_address r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit(proj1 Hist)T Run)as(N & Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as <-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qz17b4.

Module Qz17b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.

Import Qz15d4 Qz684 Qz6ae.
Import Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177e Qz1733 Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzddf Qzdd9 Qzefd Qz1d Qz260 Qzd57 Qz16f4 Qzd6c Qz17.
Local Opaque guest_table guestAst evaluate.
(* The write frame of a returning jset into a runtime group row r: the bs/tx/msg records and every other group row are kept. *)
Theorem jset_group_frame {F} root(start s t:state 64 F)(r:table_instance) key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(L++(old++fresh)++warm) /\table_address q<>table_address r /\instance_segments q b len) ->
contained_word b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(returning_jset_writer_frame root start s t hp log(table_address r)key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
set(G:=L++(old++fresh)++warm)in *.
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,instance_segments q c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->instance_segments q c k ->contained_word c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1 & L2 & L3).
pose proof(proj2(proj1 Gr q I)log journal_bytes c k Ol Sg)as Sp.
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Gen:reusable_instance_group en next owns G).
{ apply(runtime_group_data_frame s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];
[apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity|apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity|apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:apart_from(fun c k=>c=b /\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(apart_as_segments _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1 & L2 & L3).
exact(reusable_set_segment en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];[apply Jf;unfold contained_word in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import Qz17b4 Qz161f Qz17af Qz1633 Qz1640 Qz1622 Qz1639 Qz1614 Qz15e6.
Lemma jt_registry {F}(s:state 64 F)tx log address xs ys count:
(forall ptr,registered_storage_table xs ptr ->registered_storage_table ys ptr) ->
journal_targets s log count(known_journal_table s tx address xs) ->journal_targets s log count(known_journal_table s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab & k & v & W & K & V & Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
(* rollback_live across a jset into the code owner table (tx slot 48): runtime tables and inner rows by rt_member_replace3 with the
   jset frame and the relocated owner row; directory and journal history by external_jset_directory; owner history by jset_hist_actual. *)
End Qz17b5.

Module Qz17b6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1724.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1729 Qz1727 Qz1725 Qz172f Qz1733 Qz1735 Qz1734 Qz1626 Qz1622 Qz1639 Qz1640 Qz15e6 Qz67b Qzdd7 Qz46 Qz455.
Local Opaque guest_table guestAst evaluate.
(* Every head of the rollback loop keeps the directory facts and roll_inv (the induction inside state_restore_obl_final). *)
Theorem restore_heads_all {F}(e:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
roll_inv e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
forall w,witer Qz260.journal_guard journal_body e w ->
head_facts e w tx floor log kbuf address prior rn /\roll_inv w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(restore_heads_inv e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx & Ox & Dx);split;[exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(hist_frame x y tx log E Ox)|exact(dir_ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(targets_from_inv e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key
Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(rollback_step_core e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first
M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
(* At any head of the rollback loop the run_frames invariant holds again, at the head's journal count. *)
Theorem restore_head_live {F}(e w:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->owner_hist e tx log ->
inner_extended e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
witer Qz260.journal_guard journal_body e w ->
rollback_live w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(restore_heads_all e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(dir_ext_from_ext e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,prior,(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
assert(Cc:w2n count<=journal_capacity)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->gas_cell w(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros off O;unfold gas_cell;apply Keep;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold gas_cell in *;rewrite Keep;[exact Gc|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
(* The frame epilogue keeps the run_frames rollback invariant: without a restore it keeps the frame, and with one it ends
   at a rollback-loop head. *)
End Qz17b6.

Module Qz17b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz172f Qz1733 Qz1735 Qz17b6 Qz8c.
Local Opaque guest_table guestAst evaluate.
Lemma restore_lookup {F}(u:state 64 F) args b ls rt:code u=guest_table ->Qz7e.entry_call u(strlit "state_restore")args b ls rt ->
b=function_body guestFn_state_restore.
Proof.
intros C(vs & _ & Lk & _).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as <- _ _;reflexivity|discriminate Lk].
Qed.
(* Any state_restore call made at a rollback_live state meets the builder caller obligation (sites a, b and c alike). *)


(* A returning state_restore call keeps rollback_live, whatever its snapshot argument. *)


Import Qzde9.
(* Steps that keep memory and the table and journal globals keep rollback_live (e.g. assignments to ev or cur_cont). *)
Theorem rollback_live_keys {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0 & pr0 & L0 & N0 & C0 & D0 & T0 & R & O0).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
apply(rollback_live_heap x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End Qz17b7.

Module Qz17b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz50 Qz51 Qz7e Qz461 Qz466 Qz45f Qz45b.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
(* A call with an exception handler preserves P when the callee does and the handler phrase does. *)
Lemma preserves_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
preserves_phrase root start P h ->preserves_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(same u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(same u z eq_refl Before) end.
Qed.
End Handled.
End Qz17b8.

Module Qz17b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzee1 Qz7f Qz2ff Qz31f Qz5 Qz3 Qzdff Qze00 Qz17b8 Qz454 Qz461 Qz466 Qz464 Qz51 Qz50 Qz45b Qz45f Qz1a3 Qz1d Qz17 Qz7e.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p ||ev_store p.
Definition finish_test(handler:prog 64->bool)(p:prog 64):bool:=match p with
|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont")
|panLang.Return _=>true
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
invariant_check handler(writes_or_reads finish_allow)h
|_=>base_leaf p end.


Definition return_value(dv:exp 64)(offset:N):bool:=match dv with
|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty")
|Const w=>(offset=?128) &&(w2n w=?0)
|_=>false end.
Definition return_store(p:prog 64):bool:=match p with
|panLang.Store de dv=>match ev_offset de with Some k=>return_value dv(w2n k)|None=>false end
|_=>false end.
Definition return_handler p:=base_leaf p ||return_store p.
Example return_finish_checked:invariant_check(finish_test return_handler)(writes_or_reads finish_allow)(function_body guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Lemma finish_test_cases handler p:finish_test handler p=true ->base_leaf p=true \/
(exists k e,p=Assign Global k e /\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/
exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\tag=strlit "EvmErr" /\f=strlit "create_finish" /\
invariant_check handler(writes_or_reads finish_allow)h=true.
Proof.
intros L;destruct p;cbn[finish_test]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with |-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag [key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L & C);apply andb_true_iff in L as(T & Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.




Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->preserves_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->preserves_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.

Local Lemma reader_sound p:base_leaf p=true ->preserves_phrase root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.

Local Lemma handle_sound p:return_handler p=true ->preserves_phrase root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(reader_sound p H)|].
destruct p;cbn[return_store]in H;try discriminate H;now apply store.
Qed.

Theorem finish_child_effects:preserves_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_leaf_effects root start P transfer (finish_test return_handler) _ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(reader_sound p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply(preserves_handled_call root start P framed);[reflexivity| |].
+ apply calls;[reflexivity|cbn;split;reflexivity].
+ exact(checked_leaf_effects root start P transfer return_handler handle_sound finish_allow calls mapped_start h H).
Qed.
End Effects.
End Qz17b9.

Module Qz17ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b8 Qz466 Qz464 Qzdff Qze00 Qz454 Qz465 Qz387 Qz460 Qz45f Qz45b Qz461 Qz51 Qz16db Qz2b7 Qzde9 Qz162.
(* Reflected decomposition of finish_child: residual callees and leaves. *)

Definition finish_names := Qz17b9.finish_names.
Definition finish_allow := Qz17b9.finish_allow.
Definition base_leaf := Qz17b9.base_leaf.
Definition ev_store := Qz17b9.ev_store.
Definition handler_leaf := Qz17b9.handler_leaf.








Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma live_transfer(x y:state 64 F):memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(rollback_live_keys x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
(* Explicit ev placement at the two EvmErr-handler stores: they miss every word below heap_limit. *)
Hypothesis placed:forall de dv(s:state 64 F) dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n heap_limit ->misses_words y dst(flatten v).






(* finish_child and its catch keep rollback_live, given the residual callees and the ev placement of the handler stores. *)


End FinishChild.
End Qz17ba.

Module Qz17bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba Qz944 Qz461 Qz45b.
Local Opaque guest_table guestAst evaluate.
Example restore_quiet:evm_quiet_fn(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
(* The finish_child callee state_restore preserves rollback_live at every reached call site. *)


Import Qz12c7 Qz466 Qz464 Qzdff Qze00 Qz45f Qz51 Qz2b7 Qz17.


Definition no_calls(_:funname):=false.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* A callee made only of reads, ev-field stores and scratch/frame-memory pointer assignments keeps rollback_live,
   given that its ev stores miss every word below heap_limit (explicit frame placement). *)


Import Qz16db Qzde9 Qz162.
(* A store whose every target misses the words below heap_limit keeps rollback_live. *)












(* frame_exception keeps rollback_live, given placement for every frame-field store it (or its callees) reaches. *)


Import Qzed4 Qzed9 Qzeda Qz4f8 Qz4f4 Qzed3 ProtectedGlobal Qz46 Qzdb.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
(* Steps that keep the live keys and every word below scratchStart keep rollback_live. *)




(* stack_push keeps rollback_live under the operand-stack placement facts used for the message tables. *)






Import Qz1009 Qz19d.


(* memcpy keeps rollback_live when its destination lies at or above scratchStart (explicit destination provenance). *)








(* Callees made of reads, frame-field stores, Raise and Return keep rollback_live, given placement of their frame stores. *)






(* incorporate_child_on_success reduces to its log_append and htab_union_into invocations, given frame-store placement. *)
End Qz17bb.

Module Qz17bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz123d Qz1019 Qz100c Qz100a Qz101c Qzfb8 Qz2a0 Qz8d9 Qz2a5.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A word store to ev+k (k+8<=232) misses every word below scratchStart. *)


(* set_retdata keeps every word below the entry heap pointer that the current return-data buffer [rd,rd+cp) misses:
   its stores hit ev+144/152/216, a fresh alloc block lies at or above the heap pointer, and the buffer is the explicit premise. *)




Definition heap_grown {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\
aligned 3 stop /\w2n hp<=w2n stop /\w2n stop<=w2n heap_limit.
(* set_retdata only grows the heap pointer (by its alloc), keeping it aligned and below heap_limit. *)


Import Qz67b Qz16f4 Qzd57 Qz260 Qzd6c Qz1733 Qz177b Qz17bb Qz11fa Qzdea Qz162.
(* Every footprint word lies below the heap pointer. *)






(* set_retdata keeps rollback_live, given that the current return-data buffer [rd,rd+cp) misses the rollback footprint. *)
End Qz17bc.

Module Qz17bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz123d Qz17bc Qz17bb Qz17ba Qz1733 Qz177b Qz177c Qz944 Qz12c7 Qz466 Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz4b Qz1009 Qz19d ProtectedGlobal Qz16f4.
Local Opaque guest_table guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Example create_facts:evm_quiet_fn(strlit "alloc")=true /\evm_quiet_fn(strlit "memcpy")=true /\
FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
(* alloc only moves the heap pointer forward. *)


(* memcpy into a block that is explicitly apart from the witness footprint (e.g. a fresh alloc block). *)


End Create.






Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* create_finish reduces to its set_code invocation, given the gas-charge frame placement and the copy-target separation. *)


Import Qz16db.
(* A store whose target misses the witness footprint keeps rollback_live. *)










(* set_code reduces to its writer invocations (keccak256, get_account, acct_copy, jset, modify_state_commit), given that its
   stores through local pointers (into fresh blocks) miss the witness footprint. *)


(* Generic reduction: a callee whose body passes the reflected check with read/Return/Raise leaves keeps rollback_live,
   given the invocations of its allowed callees inside its activation. *)






(* acct_copy: a fresh 56-byte block filled by memcpy, given the copy target misses the witness footprint. *)
End Qz17bd.

Module Qz17be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.

Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qz164f.
Import Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qze1d Qze55 Qz11a1 Qz15f0 Qz171d Qz172b Qzdd9 Qz16f6 Qz17b5 Qz17bd Qz1733 Qz177e Qz1714 Qz9fd Qz67b Qz11fa Qz17b4 Qz161f Qz17af Qz1633 Qz1640 Qz1622 Qz1639 Qz1614 Qz15e6 Qzddf Qzd6c Qz944 Qz12c7 Qz466 Qz464 Qzdff Qz461 Qz45b Qz17 Qz260 Qzd57 Qz16f4 Qz183.
Local Opaque guest_table guestAst evaluate.
(* jset into any owner slot table (tx+16 account, tx+48 code, tx+64). *)


(* jset into an owner slot with the relocation derived from the inner set (owner_reloc), so no Reloc premise. *)


Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Entry facts for an owner-slot jset at its call: the slot, and the premises of jset_slot_live. *)














(* modify_state_commit: set_account (an owner-slot jset at tx+16) and, for an empty account, destroy_account (explicit). *)


End Commit.
End Qz17be.

Module Qz17bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze55 Qze58 Qzdd7.
Import Qz171d Qz1715 Qz1713 Qz1716 Qzdeb Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.
Import Qzdee Qze15.
Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1612 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Local Opaque guest_table guestAst evaluate.
(* jdel_hist / jdel_hist_actual carrying an arbitrary state property Q through the published htab_del. *)




Import Qz177e Qz177d Qz177c Qz9fd Qze1d.
(* The runtime group with no member replaced: kept segments and a raised heap keep the layout and inner_extended. *)


Import Qz17aa Qzdeb Qz1612 Qze55 Qz16f9 Qz1733 Qz17be Qz17b5 Qz1633 Qz15f0 Qz11a1.
Example jdel_bs_keeps:forallb(Qz2f5.entry_ok(strlit "bs")jn_family)(functions guestAst) && Qz2f5.keeps_key(strlit "bs")jn_family(function_body guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
(* A journaled delete on the storage directory keeps rollback_live, given the directory's placement against the runtime group
   and fixed records, the ordered journal updates, and the owner history across the published htab_del. *)
End Qz17bf.

Module Qz17c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz260 Qz1622 Qz1684 Qz16f1 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614 Qz15e6.
Import Qz50.
Import Qz11fa Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzdd9 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.

Import Qz889 Qzc30 Qz183 Qze58 Qzdd7.
Import Qz1715 Qz1713 Qz1716 Qz39b.
Import Qz1718 Qz15fe Qz1617 Qze20 Qz164f.

Import Qz1720.
Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz1712 Qz161d.
Import Qz1724 Qz1615 Qz1623 Qz1639 Qz1640.
Import Qz1725 Qz1727 Qz1728.
Import Qz1729 Qz171a Qz171e Qz679.
Import Qz172a.
Import Qz177a Qz172b Qz172d Qz1418 Qz1710 Qz171b Qz16f0.
Import Qz177e Qz177d Qz177c Qz9fd Qze1d.
Import Qz17aa Qzdeb Qz1612 Qze55 Qz16f9 Qz1733 Qz17be Qz17b5 Qz1633 Qz15f0 Qz11a1.
Import Qz17bf Qz171d Qz172e Qze15 Qzdee.
Local Opaque guest_table guestAst evaluate.
(* The transaction record's tables at offsets 16, 24, 32, 48, 64 are fresh rows with pairwise distinct addresses. *)
Lemma tx_dir_rows {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f24 f32 f48 f64,List.In f16 fresh /\List.In f24 fresh /\List.In f32 fresh /\List.In f48 fresh /\List.In f64 fresh /\
gas_cell s tx 16=Word(table_address f16) /\gas_cell s tx 24=Word(table_address f24) /\gas_cell s tx 32=Word(table_address f32) /\
gas_cell s tx 48=Word(table_address f48) /\gas_cell s tx 64=Word(table_address f64) /\
List.NoDup[table_address f16;table_address f24;table_address f32;table_address f48;table_address f64].
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(nodup_app_inv _ _ ND)as(ND1 & _);destruct(nodup_app_inv _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;
inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;
first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
(* A tx-record table at a slot (16..64) that is ready is the corresponding fresh row. *)
Lemma tx_slot_in_items {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;24;32;48;64] ->gas_cell w tx off=Word(table_address r0) ->reusable_instance_ready w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(tx_dir_rows w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & _).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If
|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(reusable_address_unique w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
(* jdel_hist_gen / jdel_hist_actual_gen with the journal-not-full fact passed to the delete step. *)
Theorem jdel_hist_gen2 {F}(Q:state 64 F->Prop)(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n nj<journal_capacity ->
(exists top z fin,evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\
(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n nj)hp outer ->retained_journal_keys z log(w2n nj+1)top outer) /\
journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=guest_table /\has_word z(strlit "t")tab /\has_word z(strlit "key")key) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,w2n nj<journal_capacity ->journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz) QEq DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ refine(runtime_tables_across_journal s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold publish_delete in Ev.
destruct(returning_sequence(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(assign_jn z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(ordinary_call_exit _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold has_word in Tz,Kz;rewrite Tz,Kz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,hdel_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in *.
assert(FrEn:state_frame en=state_frame(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+journal_bytes<=w2n tx)by exact After.
assert(OHen:owner_hist en tx log).
{ refine(owner_hist_at_entry s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(state_frame en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:has_word en(strlit "t")tab)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:has_word en(strlit "key")key)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(del_keeps_jn en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:journal_older_frame s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,heap_ptr_at en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n heap_limit).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(state_frame en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem jdel_hist_actual_gen2 {F}(Q:state 64 F->Prop) root(start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
mapped start ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->heap_ptr_at s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s ->
(forall(en u:state 64 F)v,w2n nj<journal_capacity ->journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(jdel_records_with_arguments root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as[Same|(top & z & fin & Site & Ev & Frame & Ncap & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(jdel_hist_gen2 Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold has_word in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import Qz17aa Qzdeb Qz1612 Qze55 Qz16f9 Qz1733 Qz17be Qz17b5 Qz1633 Qz15f0 Qz11a1 Qz177e Qz177d Qze1d.
Lemma w2n_add_small(a:word 64) k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
(* A journaled delete on the storage directory (the transaction table at tx+32, itself a runtime row) keeps rollback_live.
   Only the directory's tx+72 bound and the ordered journal updates remain; the owner history across the delete is derived. *)
End Qz17c0.

Module Qz17c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177e Qz177d Qz1714 Qz67b Qz11fa Qzdea Qze1d Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Qz177f.
Import Qz17c0 Qz1730 Qz177a Qz177c Qz1733 Qz9fd Qz11a1 Qze55 Qzefd.
Local Opaque guest_table guestAst evaluate.
(* The unjournaled storage-destruction marks table at tx+24 keeps its linked shape (a truncate row at the current heap). *)
Definition marks_row {F}(s:state 64 F)(tx:word 64):=forall hp,heap_ptr_at s hp ->exists r,gas_cell s tx 24=Word(table_address r) /\truncate_row s hp r.






(* Frame: the marks row survives when the tx record and the marks row's segments are kept and the heap only grows. *)


(* Every writer that keeps the witness footprint keeps the marks row. *)


(* The marks setter itself: htab_set on the marks table keeps the marks row (owner_reloc gives the relocated truncate row). *)


(* Writers that change one group row r0 other than the marks table keep the marks row through their group frame
   (the frame shape of rt_member_replace3 for the layout at hand). *)
End Qz17c1.

Module Qz17c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177e Qz177d Qz1714 Qz67b Qz11fa Qzdea Qze1d Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Qz177f.
Import Qz17c0 Qz1730 Qz177a Qz177c Qz1733 Qz9fd Qz11a1 Qze55 Qzefd.
Import Qz17c1.
Local Opaque guest_table guestAst evaluate.
(* Selected unjournaled setter targets keep their linked shape: bs+72 (account index / pre-state reads), tx+24 (marks),
   msg+152 and msg+160 (warm access tables). *)
Definition linked_slot {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,heap_ptr_at s hp ->exists r,gas_cell s base off=Word(table_address r) /\truncate_row s hp r.
Definition linked_rows {F}(s:state 64 F)(bs tx msg:word 64):=linked_slot s bs 72 /\linked_slot s tx 24 /\linked_slot s msg 152 /\linked_slot s msg 160.


Lemma bs72_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
gas_cell s bs 72=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Gr & _).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;
inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;
inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(gas_cell s bs 72=Word(table_address y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma msg_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->
gas_cell s msg off=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & Gr & _).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(gas_cell s msg 160=Word(table_address y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
(* The four slots: their tables are runtime items. *)
Definition linked_slots(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma linked_slot_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(linked_slots bs tx msg) ->
gas_cell s base off=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[linked_slots List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <- <-.
- exact(bs72_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(msg_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(msg_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.


(* Frame for one slot: its record cell and its row's segments kept, heap grown. *)
Theorem linked_slot_keep {F}(s t:state 64 F) base off len hp stop:linked_slot s base off ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 ->
(forall a,contained_word base len a ->memory t a=memory s a) ->
(forall r b l a,gas_cell s base off=Word(table_address r) ->truncate_row s hp r ->instance_segments r b l ->contained_word b l a ->memory t a=memory s a) ->
linked_slot t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(heap_fold t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r & S & Tr);exists r;split.
- unfold gas_cell in *;rewrite Kb;[exact S|].
unfold contained_word;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(truncate_row_raise_bound t hp stop r);[|exact Le].
apply(truncate_row_segments s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
(* Every writer that keeps the witness footprint keeps all linked slots. *)


(* htab_set on any runtime row r keeps every linked slot: r's own slot through owner_reloc, the others through the set frame. *)
End Qz17c2.

Module Qz17c3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Open Scope N_scope.
Import Qz162 Qz1773 Qzd67 Qz681 Qz6af Qz161 Qz183 Qz46 Qzde9.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
(* The reserved process entry of the initialized system call, with both warm tables of the message still empty. *)
Theorem system_process_warm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper tx log buf address fence first ak hpP,
reached body sys message_wrapper wrapper /\reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid /\
has_word process(strlit "msg")msg /\empty_message process msg te /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
empty_rollback_fields process tx log address /\
leaf_table_slot process msg 152 first /\leaf_table_slot process msg 160 ak /\
root_known_empty process first /\root_known_empty process ak /\
heap_ptr_at process hpP /\w2n msg+176<=w2n first /\w2n first+88<=w2n ak /\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_with_empty_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & Fields) & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_rollback_packet_reservation wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) Fields R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
destruct(initialized_warm_pair input ctxt s0 k call msg lower D Full U P Time Msg)as(tab & ak & stop & S152 & S160 & WBase & WLow & WGap & Old & New).
assert(Etab:tab=first).
{ destruct S152 as(_ & C1);destruct First as(_ & C2);rewrite C1 in C2;injection C2 as E0;exact E0. }
subst tab.
destruct Old as(ks & ns & ord & half & _ & _ & EmptyAa & _).
destruct New as(Hstop & _ & (AkLo & AkHi) & (ks2 & ns2 & ord2 & half2 & _ & _ & EmptyAk & _)).
destruct Prefix as[Hb Ha _ Sp _ _ Dom _ Keep].
assert(Ep:packet=stop).
{ change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Hb.
unfold heap_ptr_at in Hstop;rewrite Hb in Hstop;injection Hstop as E0;exact E0. }
subst stop.
assert(Cell:forall off,off+8<=176 ->gas_cell process msg off=gas_cell call msg off).
{ intros off Lo0;unfold gas_cell;rewrite Keep;[reflexivity|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->root_known_empty call t ->root_known_empty process t).
{ intros t Fit0 E0;unfold root_known_empty,gas_cell in *;rewrite Keep;[exact E0|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(reached_return_time _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold gas_cell in *;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import Qz1774 Qz4b9 Qzd6b.
(* At the opened child (process_child_tail), both warm tables of the system message are still empty. *)


Import Qz4b Qz38f Qz100d Qz4d Qz2a3 Qz469 Qz322 Qzd89 Qz390 Qz39b Qz7f Qz2b7 Qz2a0 Qz12cf Qz51 Qz8c Qz7e Qz1a3 Qz4d0 Qz196 Qz4c.
Example child_tail_shapes:process_child_tail=Seq panLang.Skip(Seq preparation prepared) /\
prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq snapshot_store process_launch_tail)) /\
FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
(* From the opened child, a normal preparation leads to the launch; between them only cur_cont+24 changes. *)
Theorem child_tail_launch {F}(after t:state 64 F) ret rec:
code after=guest_table ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(process_child_tail,after)=(Some(panSem.Return ret),t) ->
(exists r u,evaluate(preparation,after)=(Some r,u)) \/
exists t1 launch last,evaluate(preparation,after)=(None,t1) /\
reached process_child_tail after process_launch_tail launch /\evaluate(process_launch_tail,launch)=(Some(panSem.Return ret),last) /\
(forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1 /\memaddrs launch=memaddrs t1 /\be launch=be t1.
Proof.
intros C Cur Run.
destruct child_tail_shapes as(Sh1 & Sh2 & Fsnap).
pose proof(eq_rect _(fun q=>reached process_child_tail after q after)(reached_root process_child_tail after)_ Sh1)as R0.
rewrite Sh1 in Run.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Run)as(a0 & Skip0 & Run1).
pose proof(reached_child _ _ _ _ _ _ R0(seq_right_run _ _ _ _ Skip0))as R1.
rewrite evaluate_eqn in Skip0;injection Skip0 as <-.
rewrite evaluate_eqn in Run1;cbn[evaluate_body]in Run1;rewrite fix_clock_evaluate in Run1.
destruct(evaluate(preparation,after))as[[r|]t1]eqn:Prep;[left;exists r,t1;reflexivity|right].
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Prep))as R2.
assert(Ct1:code t1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Prep)C).
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(normal_preparation_keys after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached process_child_tail after q t1)R2 _ Sh2)as R2'.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Run1)as(a1 & Skip1 & Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as <-.
destruct(returning_local_binding _ _ _ _ _ t1 t ret Run2)as(b & ls & rt & v & mid & last & En & G & Edge & Tail & Et).
pose proof(reached_child _ _ _ _ _ _ R3(lchild_child _ _ _ _ Edge))as R4.
destruct En as(vs & Args & L & _).
pose proof(returning_bind_shape _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(shaped_one v Shp)as(w0 & Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY |++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd & _ & Bb & _).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>returning_sequence _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch & St & Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(stored_word _ _ _ _ _ _ Ea Ew St)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ St)as(_ & Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds & _ & Bs & _).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.

(* At the launch: the two warm slots and the empty storage-key table survive a normal preparation whose depth_prepare
   stores miss those cells; the access-address table stays empty when its root cell is also missed (no delegated warm write). *)
End Qz17c3.

Module Qz17c4.
Import Qz680 Qzd66 Qz66d Qzdb Qz17c Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qzded Qzd65 Qzefa Qzd77 Qz9fd Qz67b Qzd6c Qzc30 Qzd6b Qz9f7 Qz5bb Qz186 Qz5c5.
Local Opaque guest_table guestAst evaluate.
(* Memory on all segments of a given table instance is unchanged. *)
Definition seg_kept {F}(s t:state 64 F)(r:table_instance):=forall b len x,instance_segments r b len ->contained_word b len x ->memory t x=memory s x.
Lemma read_ready_instance {F}(s:state 64 F)hp r:instance_ready s hp r ->read_table_instance s(table_address r)=r.
Proof.
destruct r as[tab size lanes [ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & Shape).
assert(LH:exists pos next,insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half) /\node_header s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay & Head & _)|(pos & next & ((Lay & Head) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos & next & Lay & Head).
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
unfold read_table_instance,read_table_word;cbn[table_address];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n heap_limit)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma ready_same_reusable {F}(s:state 64 F)hp h q r:instance_ready s hp q ->reusable_instance_ready s h r ->table_address q=table_address r ->q=r.
Proof. intros A B E;rewrite<-(read_ready_instance s hp q A),<-(read_reusable_instance s h r B);now rewrite E. Qed.
(* The warm table at msg+152 or msg+160 of an owning message group, identified with a reusable instance r. *)
Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\gas_cell s msg off=Word(table_address r).
(* A group-member setter on a table other than r keeps r's segments. *)



(* Tracking the delegated aa row across steps by its header read. *)
Lemma add_small_w(a:word 64) k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small k) by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A) a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r /\read_table_instance s(table_address r)=r /\
w2n(table_address r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma tracked_in_warm {F}(s:state 64 F)msg hp owns L warm r:
List.Forall2(represents_block_row s msg)message_access_rows warm ->instance_group s hp owns L ->(forall q,List.In q warm ->List.In q L) ->
tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off & Off & Wslot) & Rd & _).
assert(Wm:exists q,List.In q warm /\table_address q=table_address r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(gas_cell s msg 160=Word(table_address y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q & Iq & Eq).
pose proof(read_ready_instance s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma tracked_keep {F}(s t:state 64 F)msg r:
tracked s msg r ->seg_kept s t r ->(forall off,off=152 \/off=160 ->gas_cell t msg off=gas_cell s msg off) ->tracked t msg r.
Proof.
intros((off & Off & W) & Rd & Lo) Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->gas_cell t(table_address r)o=gas_cell s(table_address r)o).
{ intros o Ho;unfold gas_cell;apply(Kept(table_address r)88);[unfold instance_segments,array_segments,table_segment;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold contained_word;rewrite add_small_w by lia;lia. }
rewrite<-Rd at 2;unfold read_table_instance,read_table_word;rewrite !Cell by lia;reflexivity.
Qed.
(* A non-warm group setter keeps the segments of a tracked warm row. *)
Theorem record_set_tracked {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret r:
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
tracked s msg r ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->seg_kept s t r.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(tracked_in_warm s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I) Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\List.In item(old++fresh) /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre & item & post & ListEq & Iitem & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:table_address r<>table_address item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _ (table_address r) Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Qz17c4.

Module Qz17c5.
Import Qzd62.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d.
Import alignment.
Import Qzd64 Qzd65.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31a Qz319 Qz1ad Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.

Import Qz52c Qz67d.
Import Qz5c5 Qz525 Qz67a Qz5ce Qz186 Qz64b Qz649.
Import Qz17c Qz161 Qz972 Qz4c Qz5c9 Qz5cd Qz5c7 Qz562.
Import Qz684 Qz3a7 Qz163.
Import Qz974.
Import Qz4d2 Qz9b6 Qz9b8 Qz4d1.
Import Qz159 Qzcfd Qzae8 Qz464 Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qze6f.
Import Qzdfe.
Import Qzdfc.
Import Qze90.
Import Qze64 Qzdfa Qzcfa.
Import Qze92 Qzea3 Qz6de Qz4c6.
Import Qzea7.
Import Qze91 Qzde8 Qze93 Qzcf9 Qzce2 Qze66.
Import Qzea8 Qzea9 Qzeb6.
Import Qze70 Qzeb7.

Import Qzdfb.
Import Qzefa Qz9fd Qzd77 Qzded Qz993 Qz994 Qzc2d Qzd66 Qzdf9 Qza4.
Import Qz17c4.

(* Segment frames of the delegated aa row across the lead's prepare_dispatch steps. *)
Lemma tracked_same_memory {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,read_table_instance,read_table_word,gas_cell;rewrite E;exact(fun T=>T). Qed.
Lemma group_apart {F}(s:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->
exists hp,heap_ptr_at s hp /\instance_ready s hp r /\apart_from owns r.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Tr.
pose proof(tracked_in_warm s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I) Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma seg_apart_kept {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 ->
(forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->seg_kept s t r.
Proof.
intros G Tr O Out;destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold contained_word in C;[right|left];lia.
Qed.
Lemma seg_low_kept {F}(s t:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) ->
(forall hp,heap_ptr_at s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->seg_kept s t r.
Proof.
intros G Tr O Low;destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(instance_span s hp r b len Rd Sg)as(Lo & Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold contained_word in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma tracked_step {F}(s t:state 64 F)msg r:
tracked s msg r ->seg_kept s t r ->w2n msg+176<=dimword 64 ->(forall a,contained_word msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(tracked_keep s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold gas_cell;apply Msg;
unfold contained_word;rewrite add_small_w by lia;lia.
Qed.
Lemma owning_msg_fit {F}(s:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->w2n msg+176<=dimword 64 /\w2n tx+72<=w2n msg.
Proof. intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & _);pose proof(w2n_lt first);lia. Qed.

Lemma mark_tx_seg {F}(s t:state 64 F) bs tx msg fence first (owns:word 64->N->Prop) row key name r:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
tracked s msg r ->evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->seg_kept s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(state_frame en)msg r);rewrite Entry;exact Tr).
pose proof(record_set_tracked en fin bs tx msg fence first owns transaction_fields row (table_address item) key (n2w 1) rv r Ge Member ltac:(discriminate) Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma block_read_seg {F}(s t:state 64 F) bs tx msg fence first (owns:word 64->N->Prop) addr ret r:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->
tracked s msg r ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->seg_kept s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(state_frame en)msg r);rewrite Entry;exact Tr).
pose proof(record_set_tracked en fin bs tx msg fence first owns block_fields row (table_address item) addr (n2w 1) rv r Ge Member ltac:(discriminate) Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma code_key_seg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) r:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->tracked s msg r ->evaluate(mark_read_call 40 "k",s)=(None,t) ->seg_kept s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(mark_tx_seg s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto) Key ltac:(change(w2n addr+52<=dimword 64);lia) _ Tr Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem code_return_seg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret r:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
tracked s msg r ->evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->seg_kept s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(owning_msg_fit s bs tx msg fence first owns G)as(MsgFit & MsgAbove).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_message_same_data s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(tracked_same_memory s en msg r MemEn Tr)as Te.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(owned_message_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0 (conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0;
assert(Kz:seg_kept entry z r)by(apply(seg_apart_kept entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));
intros a Hor;apply Around;destruct Hor;[left|right];lia);
assert(Tz:tracked z msg r)by(apply(tracked_step entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold contained_word in C;lia)
end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(code_key_seg u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Tu Write)as Km.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma witness_return_old input ctxt s0 k sys en last lower bs tx msg fence first (owns:word 64->N->Prop) rv h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
heap_ptr_at en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Hh,Hp;rewrite Hh in Hp;injection Hp as <-.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem witness_return_seg input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
tracked en msg r ->seg_kept en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(seg_low_kept en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
intros h Hh;exact(witness_return_old input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma seg_below_kept {F}(s t:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->
(forall hp,heap_ptr_at s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->seg_kept s t r.
Proof.
intros G Tr Low;destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(instance_span s hp r b len Rd Sg)as(Lo & Hi).
unfold contained_word in C;apply(Low hp H);lia.
Qed.
Lemma tracked_owned {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) r:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
tracked s msg r ->seg_kept s t r ->(forall a,framed_table_word owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(tracked_step s t msg r Tr K(proj1(owning_msg_fit s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem block_lookup_seg input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
tracked st msg r ->seg_kept st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- intros b len x _ _;change(memory(state_frame last)x=memory st x);now rewrite Eq.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(state_frame en)msg r);rewrite Entry;exact Tr).
pose proof(block_read_seg en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
pose proof(tracked_owned en fin bs tx msg fence first owns r MarkG(Cover _ _ (or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(state_frame before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(reached_return_time _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(witness_return_seg input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia) Tb)as K2.
intros b len x Sg C;change(memory(state_frame last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(state_frame before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(state_frame en)x=memory st x);now rewrite Entry.
Qed.
Theorem ext_code_seg input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
tracked ex msg r ->seg_kept ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _ (or_intror(conj eq_refl eq_refl)))as Reg.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(state_frame mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(mark_tx_seg mark after bs tx msg fence first owns row target "addr" r Mm Gm (or_introl eq_refl) Addr Fit Query Tm Mark)as K1.
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
pose proof(tracked_owned mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>dispatch_recipient_word dispatch msg a \/older_witness_word start bs a).
assert(Obs:forall a,protected a ->framed_table_word owns a).
{ intros a [Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\(forall a,protected a ->memory result a=memory after a) /\seg_kept after result r).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|split;[intros a _;change(memory(state_frame result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(state_frame result)x=memory after x);now rewrite Hit]].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(state_frame m)msg r);rewrite Fm;exact Ta).
pose proof(mark_tx_seg m z bs tx msg fence first owns row target "addr" r M2 G2 (or_introl eq_refl) A Fit Query T2 W)as K2.
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
pose proof(tracked_owned m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
pose proof(block_lookup_seg input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|split].
+ intros a O;change(memory(state_frame result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(state_frame m)a=memory after a);now rewrite Fm.
+ intros b len x Sg C;change(memory(state_frame result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(state_frame m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr & Wr & K5).
assert(Tr5:tracked result msg r).
{ apply(tracked_step after result msg r Ta K5(proj1(owning_msg_fit _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
assert(K6:seg_kept result lookup r).
{ apply(seg_below_kept result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(tracked_step result lookup msg r Tr5 K6(proj1(owning_msg_fit _ _ _ _ _ _ _ Gr)));intros a C;unfold contained_word in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz9e5.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(code_return_seg lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Tl Code)as K7.
intros b len x Sg C;change(memory(state_frame ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(state_frame mark)x=memory ex x);now rewrite Entry.
Qed.
End Qz17c5.

Module Qz17c6.
Import Base.
Import words alignment.
Import panSem.
Import Qz66d Qz1162 Qz649 Qz1163 Qz679 Qz680 Qz1705 Qz67b Qz9fd Qz9f7 Qz66e.

Open Scope N_scope.

Theorem allocated_region_supplies_resident_query hp row key lanes:
aligned 3 key ->table_bytes row<=8*lanes ->w2n key+8*lanes<=w2n hp ->
apart_from(fun b len=>b=key /\len=8*lanes)row ->
let a:=table_arrays_at row in
resident_table_query(table_address row)hp(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(table_stride row)key(table_bytes row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+table_bytes row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,query_words key(table_bytes row)a ->w2n key<=w2n a /\w2n a+8<=w2n key+8*lanes).
{ intros a(j & J & ->);rewrite(query_cell_address key(table_bytes row)j Width J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,instance_segments row b len ->query_words key(table_bytes row)a ->outside_array a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low & High).
pose proof(Apart key (8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold segment_apart in Sep;unfold outside_array;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _ (or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+ pose proof(Apart key (8*lanes) (array_keys(table_arrays_at row))
((array_capacity(table_arrays_at row)+1)*table_stride row)
(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold segment_apart in Sep;lia.
+ intros a WordAt.
exact(conj(Away _ _ _ (or_introl(conj eq_refl eq_refl))WordAt)
(conj(Away _ _ _ (or_intror(or_introl(conj eq_refl eq_refl)))WordAt)
(conj(Away _ _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt)
(Away _ _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End Qz17c6.

Module Qz17c7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Local Opaque guest_table guestAst evaluate.
Example warm_address_facts:
function_body guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma load_glob_w {F}(x:state 64 F) g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->
eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->gas_cell x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
(* warm_address(addr) inserts addr into the frame's access-address table (the table at ev+168): its linked-or-empty
   shape survives (possibly relocated), given a fresh aligned 24-byte key below the heap and apart from the table. *)
Theorem warm_address_linked {F}(s t:state 64 F) child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop r',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row t stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)r ->
contained_word base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(allocated_region_supplies_resident_query hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(owner_reloc e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop & r' & Pt & At' & Span & Ea & Eb & Es & Tr' & ApT).
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold heap_ptr_at;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(truncate_row_data z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(reusable_set_segment e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3
(proj1(apart_as_segments _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
(* The call site in prepare_dispatch: warm_address(daddr) evaluated from the caller state x. *)
Theorem warm_address_call_linked {F}(x y:state 64 F)(arg:exp 64) child r hp a:
mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->gas_cell x child 168=Word(table_address r) ->
truncate_row x hp r ->heap_ptr_at x hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',heap_ptr_at y stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row y stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)r ->
contained_word base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x /\be y=be x /\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b & ls & rt & v & z & En & Body & ->).
destruct(checked_scalar_call_argument x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)
as(a' & -> & Ea' & Ha).
rewrite Ea in Ea';injection Ea' as <-.
set(e:=set_locals ls(dec_clock x))in *.
destruct(warm_address_linked e z child r hp a v M Ev Slot Ha(truncate_row_data x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)
as(stop & r' & Pt & At & Span & E1 & E2 & E3 & Tr' & ApT & Keep & Dm & Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(truncate_row_data z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import Qz15f0 Qze58 Qze55.
(* The delegated address buffer is allocated at the old heap pointer, so it is apart from any table ready there. *)
Lemma fresh_key_apart {F}(s:state 64 F) h0 r a:truncate_row s h0 r ->w2n h0<=w2n a ->apart_from(fun b len=>b=a /\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(row_segments_below s h0 r c k Tr Sg);unfold segment_apart;lia. Qed.
(* Composition at the call site: the table is ready at the pre-allocation heap h0, daddr=h0 is aligned, and the heap is now h1>=h0+24. *)
Theorem delegated_warm_linked {F}(x y:state 64 F)(arg:exp 64) child r h0 h1:
mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->gas_cell x child 168=Word(table_address r) ->
truncate_row x h0 r ->aligned 3 h0 ->heap_ptr_at x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n heap_limit ->table_bytes r<=24 ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',heap_ptr_at y stop /\aligned 3 stop /\w2n h1<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row y stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->apart_from X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->apart_from(fun c k=>c=base /\k=bytes)r ->
contained_word base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x /\be y=be x /\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(warm_address_call_linked x y arg child r h1 h0 M Ea Ev Slot(widen_truncate_row x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit
(fresh_key_apart x h0 r h0 Tr(N.le_refl _))Call).
Qed.
(* Composition over prepare_dispatch's delegated branch with the two remaining obligations stated as explicit segment frames:
   (F1) from the dispatch entry en to the warm_address call state x, memory on the access table's segments is unchanged;
   (F2) from the state y after the call to the dispatch end, memory on the (possibly relocated) table's segments is unchanged.
   The slot ev+168 at x and the delegated buffer facts (daddr = h0, heap h1 >= h0+24) are the call-site facts. *)
End Qz17c7.

Module Qz17c8.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31a Qz319 Qz1ad Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze99 Qze88.
Import Qz4c6 Qzdd2 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qzea1 Qz4ab Qze5 Qze7a Qze81 Qzdd5.
Import Qz349 Qz34b Qz9d7 Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db.
Import Qz9dc Qz972 Qz653 Qz9dd.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Import Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz4b5 Qz2b7 Qzd8a Qzdcd Qz322 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz2f0 Qz4c9.
Import Qzafd Qz9d2.
Import Qzb02 Qz998 Qzdcf.
Import Qzdd0.
Import Qzdd1 Qzc7 Qzca.
Import asm.
Import Qzdd3 Qz196 Qz152.
Import Qz49 Qzdd4 Qz995 Qz9b6.
Import Qza12.
Import Qzbd.
Import Qz5e6 Qz1b Qz14f Qza4 Qz17e.
Import Qze82 Qz161 Qz1a6 Qz464.
Import Qz52c Qz5c9 Qz5c7 Qzda.
Import Qze84.
Import Qze96.
Import Qze98.
Import ffi.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2cb Qz125 Qz124 Qz1c2 Qz1bf Qz251 Qz90 Qzc Qz3c.
Import Qz2cc Qz2c1.
Import Qz150 Qz2b5.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0.
Import Qz2a5 Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db.
Import Qz2e3 Qz2de Qz2a6 Qz2b2.
Import Qz2e5 Qz2ef Qz2ed Qz2df.
Import Qz2f1 Qz2f3.
Import Qz34f Qz350 Qz34e Qz1c8.
Import Qz352 Qz2b8 Qz461 Qz45b.
Import Qz463 Qz467 Qz462 Qz451.
Import Qz468 Qz46a Qz490.
Import Qz4ad Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz52 Qz4af Qz45f Qz4c Qz4d.
Import Qz4bd Qz4c0 Qz4c1 Qz3e.
Import Qz4c2.
Import Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b8 Qz6ba Qz5eb.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb.
Import Qz6cd.
Import Qz6ce Qz6de Qz984.
Import Qze80.

Import Qz60.
Import Qze9d Qze69 Qze8d.
Import Qze9f Qz6cf Qz4ff Qz484 Qz2ac.
Import Qzeb8 Qzea8.
Import Qzea7.
Import Qzea2 Qze8f Qze77 Qze7f Qze7e.
Import Qze1d Qze55 Qze58 Qz15f0 Qzefa Qzc2d Qz186.
Import Qz5dd Qz78e Qzc77 Qz40a Qzd68 Qz17c7.
Import Qz17c4 Qz17c5.

(* The delegated aa row through the delegation guard of prepare_dispatch. *)
Import Qz1580.
Lemma truncate_warm_tracked {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->truncate_row s h r ->gas_cell s msg off=Word(table_address r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(read_reusable_instance s h r(proj1 Tr))|]].
destruct r as[tab size lanes [ks ns ord half]];destruct Tr as((_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _)) & _).
cbn[table_address table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.

Lemma access_slot_addresses_apart {F}(s:state 64 F)msg items rest aa ak:
List.Forall2(represents_block_row s msg)message_access_rows items ->
List.NoDup(map table_address(rest++items)) ->
gas_cell s msg 152=Word aa ->gas_cell s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(gas_cell s msg 152=Word(table_address x))in X;change(gas_cell s msg 160=Word(table_address y))in Y.
rewrite X in A;rewrite Y in K;injection A as <-;injection K as <-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map table_address [x;y])).
{ clear - ND;induction (map table_address rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem warm_preserves_access_key_row {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->truncate_row s h r ->gas_cell s msg 160=Word(table_address r) ->
truncate_row t h r /\gas_cell t msg 160=Word(table_address r) /\message_tables_owning t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)
as(hp & old & fresh & warm & H & Block & Fresh & Warm & Gr & ND & Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(truncate_warm_tracked s h r msg 160(or_intror eq_refl) Tr AK)as Track.
pose proof(tracked_in_warm s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(access_slot_addresses_apart s msg warm (old++fresh)tab(table_address r) Warm ND AA AK)as Ne.
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)
as(_ & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(truncate_row_segments s t h r Tr Dom Byte(fun b len a=>Peer r b len a (Sub r In) Ne))|split;[|exact Gt]].
pose proof(owning_msg_fit s bs tx msg fence first owns G)as(Mf & _).
pose proof G as(h0 & old0 & fresh0 & warm0 & H0 & A & Limit & BsF & TxF & Fence & Top & Further & _).
unfold gas_cell;rewrite(Keep fence (w2n first-w2n fence) _ Reg);[exact AK|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz17c8.

Module Qz17c9.
Import Qzdfc Qze90 Qzd6b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31a Qz319 Qz1ad Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qze93 Qzcf9 Qzce2 Qze66 Qzdf9.
Import Qz684.
Import Qzd77 Qzd68 Qze94 Qze83 Qze95 Qz903 Qzded Qze99 Qze88.
Import Qz4c6 Qzdd2 Qz2e4 Qze89 Qze9a Qze9c Qze9e Qzea0 Qzea1 Qz4ab Qze5 Qze7a Qze81 Qzdd5.
Import Qz349 Qz34b Qz9d7 Qz39b Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db.
Import Qz9dc Qz972 Qz653 Qz9dd.
Import Qz9d3 Qz9d6 Qz9de Qz3a4 Qz2a3 Qz4d0 Qz4ce Qz659.
Import Qzd85 Qzd86 Qzd88 Qz9e1 Qz4d6 Qz9df Qz4b9.
Import Qzd0f.
Import Qzd8e Qzdc9 Qzdca Qzdcb Qzdcc Qz4b5 Qz2b7 Qzd8a Qzdcd Qz322 Qzdce Qzd8d Qzd8c Qz1c5 Qz2ee Qz9e0 Qz38f Qz2f0 Qz4c9.
Import Qzafd Qz9d2.
Import Qzb02 Qz998 Qzdcf.
Import Qzdd0.
Import Qzdd1 Qzc7 Qzca.
Import asm.
Import Qzdd3 Qz196 Qz152.
Import Qz49 Qzdd4 Qz995 Qz9b6.
Import Qza12.
Import Qzbd.
Import Qz5e6 Qz1b Qz14f Qza4 Qz17e.
Import Qze82 Qz161 Qz1a6 Qz464.
Import Qz52c Qz5c9 Qz5c7 Qzda.
Import Qze84.
Import Qze96.
Import Qze98.
Import ffi.
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2cb Qz125 Qz124 Qz1c2 Qz1bf Qz251 Qz90 Qzc Qz3c.
Import Qz2cc Qz2c1.
Import Qz150 Qz2b5.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0.
Import Qz2a5 Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db.
Import Qz2e3 Qz2de Qz2a6 Qz2b2.
Import Qz2e5 Qz2ef Qz2ed Qz2df.
Import Qz2f1 Qz2f3.
Import Qz34f Qz350 Qz34e Qz1c8.
Import Qz352 Qz2b8 Qz461 Qz45b.
Import Qz463 Qz467 Qz462 Qz451.
Import Qz468 Qz46a Qz490.
Import Qz4ad Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz52 Qz4af Qz45f Qz4c Qz4d.
Import Qz4bd Qz4c0 Qz4c1 Qz3e.
Import Qz4c2.
Import Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b8 Qz6ba Qz5eb.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6cc Qz6cb.
Import Qz6cd.
Import Qz6ce Qz6de Qz984.
Import Qze80.

Import Qz60.
Import Qze9d Qze69 Qze8d.
Import Qze9f Qz6cf Qz4ff Qz484 Qz2ac.
Import Qzeb8 Qzea8.
Import Qzea7.
Import Qzea2 Qze8f Qze77 Qze7f Qze7e.
Import Qze1d Qze55 Qze58 Qz15f0 Qzefa Qzc2d Qz186.
Import Qz5dd Qz78e Qzc77 Qz40a Qzd68 Qz17c7.
Import Qz17c4 Qz17c5.

(* The delegated aa row through the delegation guard of prepare_dispatch. *)
Import Qz17c8.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma truncate_tracked {F}(s:state 64 F)h r msg:truncate_row s h r ->gas_cell s msg selected=Word(table_address r) ->tracked s msg r.
Proof. exact(truncate_warm_tracked s h r msg selected selected_access). Qed.
Lemma reached_be {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma msg_off_apart(msg:word 64) off:w2n msg+176<=dimword 64 ->List.In off [104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !add_small_w in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma seg_below_away {F}(s t:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) ->
(forall hp,heap_ptr_at s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->seg_kept s t r.
Proof.
intros G Tr Reg Low;pose proof(owning_msg_fit s bs tx msg fence first owns G)as(Fit & _).
pose proof G as(h0 & o & f & w & H0 & Al & Lim & BsFit & TxFit & Fence & Top & First & _).
destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(instance_span s hp r b len Rd Sg)as(Lo & Hi).
unfold contained_word in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite add_small_w in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma access_field_kept {F}(s t:state 64 F)bs tx msg fence first owns hp:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
(forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
gas_cell t msg selected=gas_cell s msg selected.
Proof.
intros G H Obl;pose proof(owning_msg_fit s bs tx msg fence first owns G)as(Fit & _).
pose proof G as(h0 & o & f & w & H0 & Al & Lim & BsFit & TxFit & Fence & Top & First & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
unfold gas_cell;apply Obl;[rewrite add_small_w by lia;lia|intros off In;exact(msg_off_apart msg off Fit In)].
Qed.
Theorem result_tail_seg {F}(en s t:state 64 F)child bs tx msg fence first (owns:word 64->N->Prop) r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->tracked s msg r ->
seg_kept s t r /\gas_cell t msg selected=gas_cell s msg selected /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 0) delegated_result_tail Checks s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(seg_below_away s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold heap_ptr_at in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(access_field_kept s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem dispatch_tail_seg {F}(start en s t:state 64 F)lower child bs tx msg fence first (owns:word 64->N->Prop) rv r:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->
seg_kept s t r /\gas_cell t msg selected=gas_cell s msg selected /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 6) after_delegation_test Checks s t _ (path_code _ _ (proj1 Me) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I). }
split;[apply(seg_below_away s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold heap_ptr_at in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(access_field_kept s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma fee_low {F}(u v:state 64 F)child fee:frame_record child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & Gl & Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem warming_linked {F}(copied last:state 64 F)child tab (key stop:word 64) bs tx msg fence first (owns:word 64->N->Prop)(h:word 64) r:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->
truncate_row copied h r ->gas_cell copied msg selected=Word(table_address r) ->w2n h<=w2n key ->(selected=152 ->table_bytes r<=24) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
exists top r',truncate_row warmed top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell warmed msg selected=Word(table_address r) /\forall hp,heap_ptr_at warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>truncate_row s h r /\gas_cell s msg selected=Word(table_address r) /\forall hp,heap_ptr_at s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',truncate_row s top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell s msg selected=Word(table_address r) /\forall hp,heap_ptr_at s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,heap_ptr_at copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1 & o & f & w & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hp,H1;rewrite Hp in H1;injection H1 as <-;pose proof(Bounds _ _ Room);lia. }
refine(finished_warming_tables_observer copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(truncate_row_segments copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+ unfold gas_cell;rewrite Mem;exact W.
+ intros hp Hp;apply Heap0;unfold heap_ptr_at in *;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs & Ws & Hs).
destruct(fee_low s t child fee Fr Ms Es Fee)as(Low & Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom & _ & Byte & _).
pose proof Gs as(h1 & o & f & w & H1 & _ & L1 & _ & _ & _ & Top & First & _).
pose proof(Hs h1 H1)as Hh;change(w2n heap_limit)with scratchStart in L1.
split;[|split].
+ apply(truncate_row_segments s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(row_segments_below s h r b len Trs Sg);unfold contained_word in C;lia.
+ unfold gas_cell;rewrite Low;[exact Ws|].
pose proof(owning_msg_fit s bs tx msg fence first owns Gs)as(MF & _);rewrite add_small_w by lia;lia.
+ intros hp Hp;apply Hs;unfold heap_ptr_at in *;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs & Ws & Hs).
destruct selected_access as[Chosen|Chosen].
+ unfold after;rewrite Chosen in *.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1 & o & f & w & H1 & A1 & L1 & BsFit & TxFit & Fence & Top & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds _ _ Room)as(_ & _ & KeyTop).
pose proof(widen_truncate_row s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:gas_cell s child 168=Word(table_address r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(delegated_warm_linked s t (Var Local(strlit "daddr")) child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia) L1 (Bytes eq_refl) Warm)
as(top & r' & Pt & _ & _ & E1 & E2 & _ & Tr' & _ & Frame & _ & _ & _).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
* assert(Trk2:tracked s msg r)by(apply(truncate_warm_tracked s h r msg 152 (or_introl eq_refl) Trs);rewrite<-Et;exact Vs).
destruct(group_apart s bs tx msg fence first owns r Gs Trk2)as(hp & _ & _ & Ap).
pose proof(Bounds _ _ Reg)as(Fb & Fl & Ft).
pose proof(owning_msg_fit s bs tx msg fence first owns Gs)as(MF & _).
unfold gas_cell;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->) Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold contained_word;rewrite add_small_w by lia;lia.
* intros hp Hp;unfold heap_ptr_at in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+ unfold after;rewrite Chosen in *.
destruct(warm_preserves_access_key_row s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs
Bs Tx Reg Fit Query Warm Trs Ws)as(Tt & SlotT & Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top & o & f & w & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
unfold heap_ptr_at in H,Pt;rewrite H in Pt;injection Pt as <-;pose proof(Limits _ _ Room);lia.
- intros s(Trs & Ws & Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma ext_marks:check_marks [] (function_body guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma ext_heap:writes_other_heap (function_body guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma ext_site:excludes_site mem_init_mark after_memory_init (function_body guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem delegated_code_seg input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
tracked warmed msg r ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\
message_tables_owning post bs tx msg fence first owns /\seg_kept warmed post r /\gas_cell post msg selected=gas_cell warmed msg selected /\
(forall low,allocated_through low(globals warmed) ->allocated_through low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(owning_msg_fit warmed bs tx msg fence first owns G)as(MF & _).
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>
pose proof(ext_code_seg input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) r D Sys Active (reached_trans _ _ _ _ _ _ Local Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call Tr)as Ks;
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys Active (reached_trans _ _ _ _ _ _ Local Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(Ge & Wd & _);
assert(Floor':forall low,allocated_through low(globals ex) ->allocated_through low(globals ef))by(intros low L;exact(returning_marked_heap_floor _ ex ef low val (proj1 Mw) ext_marks ext_heap ext_site L Call))
end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_ & _ & Byte & _).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold gas_cell;apply Wd;left;unfold contained_word;rewrite add_small_w by lia;lia.
Qed.
Theorem guard_linked input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,ended) ->
truncate_row gate h r ->gas_cell gate msg selected=Word(table_address r) ->(forall hp,heap_ptr_at gate hp ->w2n h<=w2n hp) ->(selected=152 ->table_bytes r<=24) ->
exists top r',truncate_row ended top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell ended msg selected=Word(table_address r) /\forall hp,heap_ptr_at ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
message_tables_owning u bs tx msg fence first base ->truncate_row u top r' ->table_address r'=table_address r ->table_bytes r'=table_bytes r ->
gas_cell u msg selected=Word(table_address r) ->(forall hp,heap_ptr_at u hp ->w2n top<=w2n hp) ->
exists top r',truncate_row ended top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell ended msg selected=Word(table_address r) /\forall hp,heap_ptr_at ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(truncate_tracked u top r' msg Tu);rewrite E1;exact Wu).
destruct(dispatch_tail_seg start en u ended lower child bs tx msg fence first base rv r' M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks & W152 & Hp & Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(mapped_preserved _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(truncate_row_segments u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold heap_ptr_at in *;rewrite<-Hp;exact H. }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Finish gate h r (reached_trans _ _ _ _ _ _ At Visit) End G Trg eq_refl eq_refl Wg Hg).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey & Gcop & Around).
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg & o & f & w & Hgp & Alg & Lg & BsFit & TxFit & Fence & Top & First & _).
unfold heap_ptr_at in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as <-.
pose proof(owning_msg_fit gate bs tx msg fence first base G)as(MF & _).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(reached_be _ _ _ _ Where)as Bc.
assert(Trc:truncate_row copied h r).
{ apply(truncate_row_segments gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(row_segments_below gate h r b len Trg Sg);unfold contained_word in C;lia. }
assert(Wc2:gas_cell copied msg selected=Word(table_address r)).
{ unfold gas_cell;rewrite Around;[exact Wg|left;rewrite add_small_w by lia;lia]. }
destruct(warming_linked copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) (or_intror(conj eq_refl eq_refl)) Al Gap Trc Wc2 Hk Bytes Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & top & r1 & Tr1 & E1 & E2 & W1 & H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(truncate_tracked warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(delegated_code_seg input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)
as(post & z & Stores & Done & Back & Gz & Kz & Wz & Hz & Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(mapped_preserved _ _ _ _ Done Mp)as Mz.
assert(Trp:truncate_row post top r1)by(apply(truncate_row_segments warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity) Bz Kz)).
assert(Wp:gas_cell post msg selected=Word(table_address r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,heap_ptr_at post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw & _ & _ & _ & Hw & _ & Lw & _).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' & Hp' & Lo & _).
intros hp Hh;unfold heap_ptr_at in Hh;rewrite Hh in Hp';injection Hp' as <-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(truncate_tracked post top r1 msg Trp);rewrite E1;exact Wp).
destruct(result_tail_seg en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done Tp)as(Kr & Wr & Hr & Br).
assert(Trz:truncate_row z top r1)by(apply(truncate_row_segments post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity) Br Kr)).
assert(Wz2:gas_cell z msg selected=Word(table_address r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,heap_ptr_at z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold heap_ptr_at in *;rewrite<-Hr;exact Hh).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done)as Good.
assert(Ge:message_tables_owning end_arm bs tx msg fence first base).
{ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Good). }
assert(SF:state_frame end_arm=state_frame z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:truncate_row end_arm top r1).
{ apply(truncate_row_segments z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:gas_cell end_arm msg selected=Word(table_address r))by(change(gas_cell(state_frame end_arm)msg selected=Word(table_address r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,heap_ptr_at end_arm hp ->w2n top<=w2n hp)by(intros hp;change(heap_ptr_at(state_frame end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1 (reached_trans _ _ _ _ _ _ At Next) End Ge Tre E1 E2 We He).
Qed.
(* D1-D3: the delegated aa row (msg+152) stays linked-or-empty across prepare_dispatch, including the delegated warm_address call. *)
Theorem dispatch_access_linked input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
truncate_row en h r ->gas_cell en msg selected=Word(table_address r) ->heap_ptr_at en h ->(selected=152 ->table_bytes r<=24) ->
exists top r',truncate_row ended top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell ended msg selected=Word(table_address r) /\forall hp,heap_ptr_at ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & Hp0 & _ & Hlim & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:state_frame ex=state_frame en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:truncate_row ex h r).
{ apply(truncate_row_segments en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(truncate_tracked ex h r msg Trx);change(gas_cell(state_frame ex)msg selected=Word(table_address r));rewrite SFx;exact W).
pose proof(ext_code_seg input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call Tx)as Ks.
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Trf:truncate_row ef h r)by exact(truncate_row_segments ex ef h r Trx Dom Byte Ks).
assert(Hx:allocated_through(w2n h)(globals ex)).
{ change(allocated_through(w2n h)(globals(state_frame ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold heap_ptr_at in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as <-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(returning_marked_heap_floor _ ex ef (w2n h) val (proj1 Mx) ext_marks ext_heap ext_site Hx Call)as Hf.
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(SFg:state_frame gate=state_frame ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:truncate_row gate h r).
{ apply(truncate_row_segments ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:gas_cell gate msg selected=Word(table_address r)).
{ unfold gas_cell;rewrite Obs;[exact W|left;unfold contained_word;rewrite add_small_w by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,heap_ptr_at gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(heap_ptr_at(state_frame gate)hq)in Hq;rewrite SFg in Hq;change(heap_ptr_at ef hq)in Hq.
destruct Hf as(hq' & Hq' & Lo & _);unfold heap_ptr_at in Hq;rewrite Hq in Hq';injection Hq' as <-;exact Lo. }
destruct(guard_linked input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R Trg Wg Hg Bytes)
as(top & r' & Trz & E1 & E2 & Wz & Hz).
assert(SFe:state_frame ended=state_frame z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(truncate_row_segments z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(gas_cell(state_frame ended)msg selected=Word(table_address r));rewrite SFe;exact Wz.
- intros hq Hq;change(heap_ptr_at(state_frame ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Qz17c9.

Module Qz17ca.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz25a Qz195.
Import Qze5 Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd62 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qz322 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qz2b2 Qzd8e Qzf66 Qz25b.
Import Qz1779 Qze8e Qzebb Qz9fa Qz4ab.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz174b Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

(* The aa row (msg+152) from the opened child through preparation to the launch and the driver head. *)
Lemma aa_truncate_at {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first tab:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->gas_cell s msg 152=Word tab ->root_known_empty s tab ->
exists hp q,heap_ptr_at s hp /\truncate_row s hp q /\table_address q=tab /\table_bytes q<=24.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_ & S0) & Size & _);change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base & W & St & C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma ak_truncate_at {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->gas_cell s msg 160=Word tab ->root_known_empty s tab ->
exists hp q,heap_ptr_at s hp /\truncate_row s hp q /\table_address q=tab.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Slot Empty.
destruct(row_binding_member s msg message_access_rows warm (Build_record_table 160 52 56 4) Warm (or_intror(or_introl eq_refl)))
as(pre & item & post & Formula & (Cell & Width & Stride)).
destruct Cell as(_ & W);change(gas_cell s msg 160=Word(table_address item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base & Wide & St & C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(fresh_contents_reusable _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import Qzde8.
Theorem prep_prefix_access_tables selected (Off:selected=152 \/selected=160) input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
truncate_row s h r ->gas_cell s msg selected=Word(table_address r) ->heap_ptr_at s h ->(selected=152 ->table_bytes r<=24) ->
evaluate(preparation,s)=(None,t1) ->
active_message_tables t1 bs pl rows n bo arr tx log builder msg fence first /\
exists top r' hp,truncate_row t1 top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell t1 msg selected=Word(table_address r) /\heap_ptr_at t1 hp /\w2n top<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(mapped_preserved _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1 & _ & Byte1 & _).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
unfold heap_ptr_at in Hs,H;rewrite Hs in H;injection H as <-.
destruct(source_work_total statement_steps preparation s)as(j & Wk).
destruct(normal_preparation_mapped_trace s t1 j (proj1 M) Prep Wk)as[(Same & _)|(depth & finish & value & i & Cde & Eq & PrepRun & _ & End & _ & Dd & Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(message_tables_frame s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);
first [exact Al|lia|exact Dom1|exact Byte1|unfold heap_ptr_at;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(truncate_row_segments s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold gas_cell;rewrite Mem;exact W|split;[unfold heap_ptr_at;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(preparation_is_reached s)as PrepR.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold heap_ptr_at;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(reached_be _ _ _ _ (reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te value (proj1 Md) Ev DomC K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from Qz1d.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1d.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime.
destruct(evaluate(process_child_tail,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:dispatch_order dispatch(child+n2w 168)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root PrepR) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:truncate_row dispatch h r).
{ apply(truncate_row_segments s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(reached_be _ _ _ _ (reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:gas_cell dispatch msg selected=Word(table_address r))by(unfold gas_cell;rewrite SFd;exact W).
assert(Hd:heap_ptr_at dispatch h)by(unfold heap_ptr_at;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(dispatch_access_linked selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)
as(top & r' & Tre & E1 & E2 & We & He).
pose proof(system_dispatch_message_tables input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he & _ & _ & _ & He' & Ale & Hie & _).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_ & _ & ByteE & _).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(reached_be _ _ _ _ (reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(mapped_preserved _ _ _ _ Eval Me)as Mend.
split.
{ apply(message_tables_frame ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');
first [exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold heap_ptr_at;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(truncate_row_segments ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold gas_cell;rewrite MemT,MF;exact We|]]].
assert(Ht:heap_ptr_at t1 he)by(unfold heap_ptr_at in *;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.












(* From the opened system child (aa empty at msg+152) to the launch: the aa slot is linked at the launch. *)
End Qz17ca.

Module Qz17cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qz174b Qz13b2 Qz2f0 Qz2e4 Qz4ab Qz2b2 Qzd8e Qzf66 Qzdb Qzc31 Qz1d Qz22 Qz17 Qz2ff Qz2a3 Qz322 Qz3 Qz5 Qz8c Qz25b Qz51 Qz50 Qz869 Qz7e Qz437 Qz865 Qz2a0.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
(* Launch-rooted transport: the frame_start call run from the given launch state keeps low memory, heap_ptr, ws and the domain. *)
Theorem launch_start_low {F}(x y:state 64 F) child rec:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->
(quiet_system_message x child \/exists m,gas_cell x child 112=Word m /\continuing_start_case y x m) ->
evaluate(start_call,x)=(None,y) ->low_same x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m & Ptr & C)].
- exact(quiet_frame_start_frame en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(head_start_memory y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm & Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byt & _).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(frame_start_keeps_ws en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
(* Any state with the frame of y (in particular the first driver head after this launch) inherits the transport. *)


(* On the initialized execution, a given launch state supplies every frame-record fact; only the startup case remains. *)


(* The launch-tail run itself starts with that frame_start call. *)
Lemma launch_tail_start {F}(launch t:state 64 F) ret:
evaluate(process_launch_tail,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(driver_tail,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(returning_sequence start_call driver_tail launch t ret eq_refl Run). Qed.
End Qz17cb.

Module Qz17cc.
Import Qz9df.
Import Qz2a3.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz19d Qz1.
Import Parameters.
Import Qz1d Qz46c Qz51.
Import SourceSemantics.
Import lemmas.
Import Qzdb.
Import alignment.
Import Qz196.
Import Qz4d1.
Import Qzdc9.
Import Qz4b9 Qz9e0.
Import Qze89.
Import Qz322.
Import extra.
Import option.
Import Qz469.
Import asm.
Import list.
Import alist.
Import Qz17c3.
Import Qz2c9.
Import Qz4ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz1 Qzdb.
Import Qz51.
Import Qz2a3 Qz7e.
Import Qz4b9 Qz196.
Import alist.
Import Qz19d Qz322 Qz1d.
Import Qz469.
Import Qz2c9.
Import Qz46c.
Import Qz4ba.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qz60f Qz9df.
Import Qz843.
Import Qze89.
Import Qz6d7 Qz46c Qz4ba Qz4d1 Qz9e0 Qzdc9 Qzf51 Qz2c9.


(* Exact invocation recovery above a launch: root_open state, frame_open run, process_message entry and call site. *)
Lemma frame_open_entry {F}(o:state 64 F) body ls rt:code o=guest_table ->
Qz7e.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->
body=frame_open_body /\exists msg,has_word o(strlit "msg")msg.
Proof.
intros C(vs & A & L & _).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(frame_open_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as <- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(w & ->);exists w;exact V.
Qed.


(* The opened-child premises of launch_seed_aa at the exact p of any launch, from the root_open state's msg facts. *)
End Qz17cc.

Module Qz17cd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ed Qz9ee.
Import Qz22 Qz437 Qzd04 Qz9f4 Qzce3 Qzd07 Qzd08.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd00 Qzcff.
Theorem matched_address_lookup_prefix input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start system_route wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
heap_ptr_at st cur /\aligned 3 cur /\w2n cur<=w2n heap_limit /\
has_word sys(strlit "target")target /\ has_word st(strlit "addr")target /\heap_ptr_at sys owner /\clock wrapper<=clock sys /\code_row_at st owner ct ce /\separated_address_row st owner tab cur ct ce /\
(forall h,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(code_row_at fin owner ct ce ->code_row_at lookup owner ct ce) /\
(forall h lim bs bt,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->w2n lim<=w2n h ->block_read_layout fin lim bs bt ->
exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\block_read_layout lookup lim bs bt) /\
forall h,heap_ptr_at fin h ->w2n cur<=w2n h<=w2n heap_limit ->separated_address_row fin owner tab cur ct ce ->exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\separated_address_row lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(reached_system_code_memory start wrapper (proj1 M) Site)as(sys & mid & ex & ef & target & ev & mark & after & Root & Path & New & ExFrame & _ & Target & Key & E & Mark & FirstVisit & result & value & Tail & Time & lookup & codefin & cv & Look & Code & CodeKey & (ready & AtReady & ReadyPath & ReadyFrame) & Credit & Slice & Mem & Carry).
destruct(ProofBatch0048.Qzae6.confined_first_rows start sys mid mark after target M B Root New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes (List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w & endp & (Field & WriteFit & ks & ns & ord & half & Lay & Head & Empty & _) & Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & rv & z & Ent & Ev & Fr & Loc).
unfold has_word;rewrite Loc;exact Key. }
assert(C:code after=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(state_frame mark)=guest_table);rewrite E.
change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ New);exact(path_code _ _ (proj1 M) _ _ Root). }
destruct(second_mark_reached_lookup _ after after result owner w target value (reached_root _ _) C G Field Empty Key' Tail)as(second & done_ & fin & rv & K & Frame & Run & DoneVisit & Rest & FinalFrame).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(lexical_clock _ _ _ _ _ Path).
destruct(two_marks_older_block_words start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base & Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr (List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct & ce & Later & Gap & Bound').
assert(Row:stored_record_table done_ owner ct ce cr).
{ apply(live_mark_keeps_later_row second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold table_key_width;lia|cbv[cr record_offset];lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live|change(stored_record_table(state_frame second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(reached_fresh_tx_records start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold heap_ptr_at in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys Qz996.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
unfold heap_ptr_at in Ptr,Base;rewrite Ptr in Base;injection Base as <-.
assert(Older:w2n target+27<=w2n base)by(exact(initialized_target_before_fresh_heap input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:leaf_table_slot second base 8 src)by(change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:live_heap_table second h src 20 24).
{ change(live_heap_table(state_frame second)h src 20 24);rewrite Frame;change(live_heap_table after h src 20 24).
destruct Live as(ks' & ns' & ord' & half' & pos' & next' & R & N & Count & Positive & Ak & An & Ao & End).
exists ks',ns',ord',half',pos',next';repeat first [exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(second_mark_live_table second done_ base src h target Ms Gs Slot2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Live2 Hs Align ltac:(lia) K ltac:(lia) Run)as(cur & Hcur & Al & Limit & Ts & Slot' & L).
assert(Ls:live_heap_table second frontier src 20 24)by(change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(second_mark_arrays_around_code second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia) Sh Gap Cf Bound' Ls Hs Align ltac:(lia) K ltac:(lia) Run)as(other & Hother & Own).
unfold heap_ptr_at in Hother,Hcur;rewrite Hcur in Hother;injection Hother as <-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(inner_exit_after_outer _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+ destruct(returning_local_call second done_ None _ _ Run)as(pc & l & sh & r & z & Ent & Ev & Fr & Loc);unfold has_word;rewrite Loc;exact K.
+ assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,heap_ptr_at fin f ->w2n f<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result f)by(change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n & Pn & FitsN & Tf & Df & Bf & Keep).
change(memaddrs lookup=memaddrs(state_frame fin) /\be lookup=be(state_frame fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(state_frame fin)a);rewrite <-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
* intro Rf;apply(Carry h base ct ce);[change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))|change(heap_ptr_at(state_frame ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(code_row_at(state_frame result)base ct ce);rewrite FinalFrame;exact Rf].
* split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++ change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root)).
++ change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Hf.
++ change(block_read_layout(state_frame result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result floorp)by(change(heap_ptr_at(state_frame result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr (proj2 Limits))as(next & Hn & OrderedEnd & Tsame & Dom & Byte & Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:separated_address_row result base src cur ct ce)by(change(separated_address_row(state_frame result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(separated_address_frame result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.

Theorem matched_separated_address_lookup input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start system_route wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
heap_ptr_at st cur /\aligned 3 cur /\w2n cur<=w2n heap_limit /\
has_word st(strlit "addr")target /\heap_ptr_at sys owner /\clock wrapper<=clock sys /\code_row_at st owner ct ce /\separated_address_row st owner tab cur ct ce /\
(forall limit,w2n limit<=w2n owner ->sponge_block_table sys limit ->sponge_block_table st limit) /\
(code_row_at fin owner ct ce ->code_row_at lookup owner ct ce) /\
(forall h lim bs bt,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->w2n lim<=w2n h ->block_read_layout fin lim bs bt ->
exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\block_read_layout lookup lim bs bt) /\
forall h,heap_ptr_at fin h ->w2n cur<=w2n h<=w2n heap_limit ->separated_address_row fin owner tab cur ct ce ->exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\separated_address_row lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(matched_address_lookup_prefix input ctxt s0 k wrapper lower D Site U P Cut)as(sys & st & fin & rv & lookup & codefin & cv & ready & target & owner & tab & ct & ce & cur & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & TargetSys & Target & Base & SysTime & Cr & Ar & FinFrame & Prefix & Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17 (split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs & bt & _ & _ & Low & Gap & Fit & _);assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.
End Qz17cd.

Module Qz17ce.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ee.
Import Qz437 Qz22 Qz19d Qz9ff Qzcdf.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz46 Qzd51 Qzd19 Qzd18 Qzcec Qz9ef Qz9ed.
Import Qz994 Qzd04 Qzd0d Qzb06.
Theorem separated_address_lookup_return input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
has_word st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
sponge_block_table st limit ->w2n limit<=w2n owner ->separated_address_row st owner tab hp ct ce ->
heap_ptr_at st hp ->w2n hp<=w2n heap_limit ->separated_address_row t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs & block & B & Slot & Low & Gap & Fit & All).
assert(Empty:empty_owned_table st limit block 20 24 no_segments)by(first[exact All|exact(proj1 All)]).
destruct(block_lookup_frame_reached_read block_lookup_tail st st t addr rv (reached_root _ _) (proj1 Ms) K Run)as[Eq|(en & fin & before & last & v & ReadAt & Fr & Actual & Read & Next & _ & AfterAt & End & Eq)].
- change(separated_address_row(state_frame t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:leaf_table_slot en bs 72 block)by(change(leaf_table_slot(state_frame en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:empty_owned_table en limit block 20 24 no_segments)by(change(empty_owned_table(state_frame en)limit block 20 24 no_segments);rewrite Fr;exact Empty).
destruct(first_block_read_layout en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G & _).
assert(Re:separated_address_row en owner tab hp ct ce)by(change(separated_address_row(state_frame en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(empty_block_read_frame en fin bs block limit 20 24 v Me Be Se Te Read)as(_ & _ & Keep).
assert(Rf:separated_address_row fin owner tab hp ct ce)by(apply(separated_address_frame en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:separated_address_row before owner tab hp ct ce)by(change(separated_address_row(state_frame before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:heap_ptr_at before hp)by(change(heap_ptr_at(state_frame before)hp);rewrite Next;change(heap_ptr_at fin hp);unfold heap_ptr_at;rewrite G;change(heap_ptr_at(state_frame en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(reached_return_time _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Root Sub)as(b & nib & Bo & Nib & Older);rewrite Bb in Bo;injection Bo as <-.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
change(separated_address_row(state_frame t)owner tab hp ct ce);rewrite Eq;change(separated_address_row last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
apply(separated_address_frame before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (after_block_read,before) C eq_refl _ _ End).
+ intros a Lo Room _;apply(witness_word_kept before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End Qz17ce.

Module Qz17cf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ee.
Import Qz437 Qz22 Qz19d Qz9ff Qzcdf.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz46 Qzd51 Qzd19 Qzd18 Qzcec Qz9ef Qz9ed.
Theorem first_lookup_return_tables input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
has_word st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
sponge_block_table st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->
code_row_at st owner ct ce ->allocated_through(w2n hp)(globals st) ->
code_row_at t owner ct ce /\exists bs tab cur,heap_ptr_at t cur /\w2n hp<=w2n cur<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R (base & Ptr & Floor & Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs & tab & B & Slot & Low & Before & Fit & All).
assert(Empty:empty_owned_table st limit tab 20 24 no_segments)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:block_read_layout st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(block_lookup_frame_reached_read block_lookup_tail st st t addr rv (reached_root _ _) (proj1 Ms) K Run)as[Eq|(en & fin & before & last & v & ReadAt & Fr & Actual & Read & Next & _ & AfterAt & End & Eq)].
- split;[change(code_row_at(state_frame t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(heap_ptr_at(state_frame t)base);rewrite Eq;exact Ptr|split;[lia|change(block_read_layout(state_frame t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:leaf_table_slot en bs 72 tab)by(change(leaf_table_slot(state_frame en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:empty_owned_table en limit tab 20 24 no_segments)by(change(empty_owned_table(state_frame en)limit tab 20 24 no_segments);rewrite Fr;exact Empty).
destruct(first_block_read_layout en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G & Lt).
assert(Re:code_row_at en owner ct ce)by(change(code_row_at(state_frame en)owner ct ce);rewrite Fr;exact R).
assert(O:older_empty_block en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite frame_slot_offset by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(code_row_after_empty_read en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:code_row_at before owner ct ce)by(change(code_row_at(state_frame before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:block_read_layout before limit bs tab)by(change(block_read_layout(state_frame before)limit bs tab);rewrite Next;exact Lt).
assert(H:heap_ptr_at before base)by(change(heap_ptr_at(state_frame before)base);rewrite Next;change(heap_ptr_at fin base);unfold heap_ptr_at;rewrite G;change(heap_ptr_at(state_frame en)base);rewrite Fr;exact Ptr).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(reached_return_time _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Root Sub)as(b & nib & Bo & Nib & Older).
rewrite(proj1 Lb)in Bo;injection Bo as <-.
pose proof(initialized_witness_code_row input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia) ltac:(lia) Nib ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Prev Saved End ltac:(lia))as Rlast.
destruct(witness_return_block_slice input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia) Lb Prev Saved End ltac:(lia))as(h & Hp & Bounds & Final).
split;[change(code_row_at(state_frame t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(heap_ptr_at(state_frame t)h);rewrite Eq;exact Hp|split;[lia|change(block_read_layout(state_frame t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End Qz17cf.

Module Qz17d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz680 Qz69e Qz3a8 Qz996 Qz9b5 Qz19d Qz5f.
Import Qz9ee Qz9ed.
Import Qza4 Qz17e Qz436.
Import Qz9f2 Qzd0a Qz9f3.
Lemma table_after_frontier {F}(s:state 64 F)tab ks ns ord pos size stride cap (hp:word 64) (owns:word 64->N->Prop):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->
(forall b len,owns b len ->w2n hp<=w2n b) ->separated_segments owns tab stride ks ns ord cap.
Proof.
intros((_ & Nend & _) & Gap & Kend & _) End Above b len Own;specialize(Above _ _ Own).
unfold table_outside_segment;repeat split;right;lia.
Qed.
Lemma older_read_table_owned {F}(s:state 64 F)hp bs tab (owns:word 64->N->Prop):
block_read_layout s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->owned_block_read_layout s hp bs tab owns.
Proof.
intros(B & S & Low & Gap & Fit & Shape) Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _)|(ks & ns & ord & half & pos & next & Ready & Props)].
+ left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(table_after_frontier s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+ right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_ & _ & _ & _ & _ & _ & End);exact(table_after_frontier s _ _ _ _ _ _ _ _ hp owns (proj1(proj1 Ready)) End Above).
Qed.
Theorem older_block_after_get_code {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
block_read_layout s limit bs bt ->w2n limit<=w2n buf ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->block_read_layout t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(owned_block_layout_forget t limit bs bt owns).
exact(owned_block_code_lookup_at s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End
(older_read_table_owned s limit bs bt owns Layout (fun b n A=>A)) Before ltac:(unfold owns;lia) Run).
Qed.
End Qz17d0.

Module Qz17d1.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzce7 Qzce4 Qzcdb Qzcd2.
Import Qz4d1 Qz9b7 Qz9ee Qzcdf.
Import Qz9ec Qzced Qzae8 Qz9c3 Qzcee.
Import Qz9b6 Qz9d3.
Import Qzc77 Qzcf2 Qzcef.
Import Qz50 Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Theorem initialized_system_three_rows input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start system_route wrapper ->lower<=clock wrapper ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists sys ready,reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\
((exists bs bt buf owner addr ct ce limit next,heap_ptr_at ready next /\w2n next<=w2n heap_limit /\w2n limit<=w2n next /\(w2n buf+64<=w2n owner /\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\
block_read_layout ready buf bs bt /\separated_address_row ready owner addr limit ct ce /\(code_row_at ready owner ct ce \/observed_code_row ready owner ct ce)) \/exists first,reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)first /\after_beacon_return first sys).
Proof.
intros D start Site Cut U P.
destruct(matched_separated_address_lookup input ctxt s0 k wrapper lower D Site U P Cut)as(sys & st & fin & rv & lookup & codefin & cv & ready & target & owner & addr & ct & ce & limit & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & Target & Base & SysTime & Cr & Ar & Prefix & Carry & Slice & AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(initialized_beacon_key_table_or_return input ctxt s0 k sys lower D Root ltac:(lia) U P)as(first & buf & Visit & Key & Shape & Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(key & base & H & Gap & Stable).
unfold heap_ptr_at in H,Base;rewrite Base in H;injection H as <-.
pose proof(Stable _ _ (reached_root _ _))as B;rewrite Key in B;injection B as <-.
pose proof(Prefix buf ltac:(lia) Shape)as St.
pose proof Ar as(_ & _ & O & T & CE & Limit & _).
pose proof(separated_address_lookup_return input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia) U P St ltac:(lia) Ar Ptr Hi)as Rf.
assert(Credit:allocated_through(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(first_lookup_return_tables input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia) U P St ltac:(lia) ltac:(lia) Limit Cr Credit)as(R & bs & bt & cur & Ph & Bounds & L).
destruct(AM cur Ph Bounds Rf)as(next & Pn & Room & A').
destruct(Slice cur buf bs bt Ph (proj2 Bounds) ltac:(lia) L)as(n & Other & _ & Bl).
unfold heap_ptr_at in Pn,Other;rewrite Pn in Other;injection Other as <-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b & x & _ & _ & Low & Gap' & Fit & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
pose proof(address_row_after_get_code lookup codefin next owner ct ce buf cv addr limit Ml Pn (proj2 Room) Rl Low ltac:(lia) ltac:(lia) Sk ltac:(lia) A' Code)as Adone.
pose proof(older_block_after_get_code lookup codefin next owner ct ce buf cv bs bt buf Ml Pn (proj2 Room) Rl Low ltac:(lia) ltac:(lia) Sk ltac:(lia) Bl (N.le_refl _) Code)as Bdone.
destruct(initial_code_table_after_lookup lookup codefin next owner ct ce buf cv Ml Pn (proj2 Room) Rl Low ltac:(lia) ltac:(lia) Sk ltac:(lia) Code)as(Post & Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(heap_ptr_at(state_frame ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap (Stable _ _ (reached_trans _ _ _ _ _ _ Ready (route_reaches _ _ _ _ _ Route))))|]]]].
change(block_read_layout(state_frame ready)buf bs bt /\separated_address_row(state_frame ready)owner addr limit ct ce /\(code_row_at(state_frame ready)owner ct ce \/observed_code_row(state_frame ready)owner ct ce));rewrite Frame;auto.
Qed.
End Qz17d1.

Module Qz17d2.
Import Qze77.
Import Qz9df.
Import Qz2a3.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3a5 Qz1.
Import Parameters.
Import Qz1d Qz17 Qz51.
Import Qz4be Qz19b Qz162 Qz4b.
Import SourceSemantics.
Import Qz2ff Qz22 Qz183.
Import lemmas.
Import Qz437 Qzdb.
Import Qz5f.
Import alignment.
Import Qz4d1.
Import Qzdc9 Qzdcb Qzd86.
Import Qz4b9 Qz9e0.
Import Qze89.
Import Qz322.
Import extra.
Import option.
Import Qz4d6.
Import Qzd67 Qz161.
Import asm.
Import list.
Import alist.
Import Qz17c4.
Import Qz2c9.
Import Qz4d2.
Import Qz4d5.
Import Qz843.
Import Qzf51.
Import Qz17cc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz19d Qz322 Qz2a3 Qz1d Qz51.
Import asm.
Import Qz1.
Import Qz2c9.
Import Qz19b.
Import Qz4d1 Qz4be.
Import Qzdb Qz4d2 Qz5f Qz4b Qz17 Qz3a5.
Import Parameters.
Import lemmas.
Import Qz4d5 Qz4d6.
Import Qzd87.
Import extra.
Import option.
Import Qz60f Qz2ff.
Import Qz162 Qz437 Qz22.
Import SourceSemantics.
Import Qz183.
Import alignment.
Import Qzdc9.
Import Qzd87 Qzdcf Qz4d5 Qz3a5 Qzd86 Qzdcb Qze77 Qzd67 Qz4d6 Qz161 Qz183.
Import Qzf0a Qz843 Qze89 Qz9d4.
Import Qz17c4 Qz17cc.
Local Opaque guest_table guestAst.

(* System-child facts and their transport along memory frames below a heap bound. *)
Definition sys_child_facts {F}(s:state 64 F)(msg bs te tab ak:word 64):=
empty_message s msg te /\leaf_table_slot s msg 152 tab /\leaf_table_slot s msg 160 ak /\
root_known_empty s tab /\root_known_empty s ak /\system_recipient_inputs s msg bs.
Lemma sys_child_keep {F}(s t:state 64 F)msg bs te tab ak(h:word 64):
sys_child_facts s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->sys_child_facts t msg bs te tab ak.
Proof.
intros((Mf & Gap & Mte & Zte) & (D1 & C1) & (D2 & C2) & E1 & E2 & (ptr & Pl & Ph & R24 & R32 & R104 & R136 & Rz)) L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->gas_cell t b off=gas_cell s b off).
{ intros b off B;unfold gas_cell;apply Keep;rewrite add_small_w by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold root_known_empty in *;rewrite Cell by lia;exact E1|].
split;[unfold root_known_empty in *;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma sys_child_same {F}(s t:state 64 F)msg bs te tab ak:
sys_child_facts s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->sys_child_facts t msg bs te tab ak.
Proof.
intros((Mf & Gap & Mte & Zte) & (D1 & C1) & (D2 & C2) & E1 & E2 & (ptr & Pl & Ph & R24 & R32 & R104 & R136 & Rz)) Mem Dm.
unfold sys_child_facts,empty_message,leaf_table_slot,root_known_empty,system_recipient_inputs,gas_cell in *;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma route_tail_state {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]route_site s q t ->t=s.
Proof.
intros(b & u & Db & Run & b2 & u2 & Db2 & Run2 & _ & ->).
rewrite(proj2 wrapper_route)in Db;cbn[descend]in Db;injection Db as <-.
rewrite(proj2 wrapper_route)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
(* For every launch, classify its exact caller; for a system_route caller, derive the system child facts at the same p. *)
End Qz17d2.

Module Qz17d3.
Import Qzd6b Qzd67 Qzde9.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdfe.
Import Qz46 Qzd54 Qzd5c.
Import Qzd6c Qzf17 Qz9dc Qz5f5 Qz5f6 Qz97e Qz2f0.
Definition prepared_system_entry {F}(s:state 64 F)bo:=exists bs pl rows n arr,
sourceBase<=w2n bs /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\prepared_block_tables s bs pl rows n bo arr /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n bo.
End Qz17d3.

Module Qz17d4.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd63.
Import Qz17d3 Qze78.
Theorem initialized_first_system_tables input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b first bo,reached Qz1d.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\prepared_system_entry first bo /\
(first=sys \/after_system_return beacon_args b after_beacon first sys).
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & Bs & _ & _ & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Fields & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End Qz17d4.

Module Qz17d5.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.
Import words.
Import panProps.
Import Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz7f Qz196 Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz4d9.
Import Qz46c.
Import Qz17 Qz5f Qz72.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz7f Qz196 Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz46c.
Import Qz3e.
Import Qz4bf Qz2f4 Qz4da Qz4d1 Qz4be Qz431.

(* Determinism of lexical routes. *)
Fixpoint psize(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>S(psize a+psize b)
|Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a)
|_=>1 end.
Definition body_differs f(b:prog 64):bool:=match FLOOKUP guest_table f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a
|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b
|conditional_yes::r,If _ a _=>route_distinct r a
|conditional_no::r,If _ _ b=>route_distinct r b
|declaration_tail::r,Dec _ _ _ b=>route_distinct r b
|binding_tail::r,DecCall _ _ f _ b=>body_differs f b &&route_distinct r b
|_,_=>false end.
Lemma entry_call_det {F}(s:state 64 F) f args b1 ls1 rt1 b2 ls2 rt2:
Qz7e.entry_call s f args b1 ls1 rt1 ->Qz7e.entry_call s f args b2 ls2 rt2 ->b1=b2 /\ls1=ls2 /\rt1=rt2.
Proof. intros(v1 & A1 & L1 & _)(v2 & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma entry_body_differs {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz7e.entry_call s f args b ls rt ->body_differs f b=false.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold body_differs.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|];[|discriminate L].
destruct(_ && _)%bool;[injection L as -> _ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma step_seq_first {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma step_seq_second {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma step_dec {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as <-;reflexivity.
Qed.
Lemma step_if {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma step_bind {F} k sh f args q(s u1 u2:state 64 F):code s=guest_table ->body_differs f q=true ->
child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,Qz7e.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>rewrite(entry_body_differs _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1 & l1 & r1 & v1 & z1 & E1 & V1 & ->).
destruct(L _ R2)as(b2 & l2 & r2 & v2 & z2 & E2 & V2 & ->).
destruct(entry_call_det _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- & _).
rewrite V1 in V2;injection V2 as <- <-;reflexivity.
Qed.
Strategy opaque [body_differs].
Theorem follows_det {F} ds:forall p(s t1 t2:state 64 F) q,code s=guest_table ->route_distinct ds p=true ->
follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_ & <-);destruct F2 as(_ & <-);reflexivity|].
destruct F1 as(b1 & u1 & D1 & R1 & T1);destruct F2 as(b2 & u2 & D2 & R2 & T2).
rewrite D1 in D2;injection D2 as <-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as <-;cbn[route_distinct]in Dst;
try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(step_seq_first _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(step_seq_second _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_if _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_if _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_dec _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_bind _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
Qed.

(* Relative recovery of the system_route call inside process_unchecked_system_transaction. *)
Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(excluded_entry system_route_mark sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque [sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>system_route_mark p &&sys_allowed f &&excludes_site system_route_mark sys_allowed q
|seq_first::r,Seq a b=>negb(system_route_mark p) &&excludes_site system_route_mark sys_allowed b &&rel_check r a
|seq_second::r,Seq a b=>negb(system_route_mark p) &&excludes_site system_route_mark sys_allowed a &&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(system_route_mark p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(system_route_mark p) &&sys_allowed f &&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F) q,rel_check ds p=true ->code s=guest_table ->reached p s q w ->system_route_mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route system_route_mark(function_body guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\ route_distinct sys_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\system_route_mark system_route=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Within one system transaction invocation, the system_route call state is unique. *)
Theorem system_route_unique {F}(sys w1 w2:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w1 ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk & Dst & Mk).
exact(follows_det _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Qz17d5.

Module Qz17d6.
Import Qz9ec.
Import Qz9ff.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2f5 Qz1.
Import Parameters.
Import Qz1d Qz17.
Import Qz1a3 Qz4bf Qz4be Qz162.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b0.
Import lemmas.
Import Qz437 Qz436 Qz9e5.
Import Qz50.
Import Qzced.
Import Qz889.
Import alignment.
Import Qzd63.
Import Qzd6a.
Import Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7.
Import Qzde7 Qze66.
Import Qze70 Qz4d1.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e.
Import words.
Import panProps.
Import Qz1d.
Import asm.
Import Qz196 Qz1.
Import Qz4d1 Qz4be.
Import Qz17.
Import Qz4bf.
Import Qzcff Qz9ec.
Import Qz9ff.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2f5 Qz1.
Import Parameters.
Import Qz1d Qz17.
Import Qz1a3 Qz4bf Qz4be Qz162.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b0.
Import lemmas.
Import Qz437 Qz436 Qz9e5.
Import Qz50.
Import Qzced.
Import Qz889.
Import alignment.
Import Qzd63.
Import Qzd6a.
Import Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzce2.
Import Qzae6 Qzcf9 Qz9b7.
Import Qzde7 Qze66.
Import extra.
Import asm.
Import Qz4d1.
Import Qz9b6 Qz996.
Import Qz9ec.
Import Qz9ff.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2f5 Qz1.
Import Parameters.
Import Qz1d Qz17.
Import Qz1a3 Qz4bf Qz4be Qz162.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b0.
Import lemmas.
Import Qz437 Qz436 Qz9e5.
Import Qz50.
Import Qzced.
Import Qz889.
Import alignment.
Import Qzd63.
Import Qzd6a.
Import Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7.
Import Qzde7 Qze66.
Import Qze70 Qz4d1.
Import Qzcff.
Import extra.
Import asm.
Import Qzd6a Qzde7 Qzced Qzce2 Qzae6.
Import Qz9ff.
Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2f5 Qz1.
Import Parameters.
Import Qz1d Qz17.
Import Qz1a3 Qz4bf Qz4be Qz162.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b0.
Import lemmas.
Import Qz437 Qz436 Qz9e5.
Import Qz50.
Import Qz9ec.
Import Qzced.
Import Qz889.
Import alignment.
Import Qzd63.
Import Qzd6a.
Import Qz9b7.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import extra.
Import asm.
Import Qz684.
Import Qz995.
Import alist.
Import Qze64 Qzcfa.
Import Qz17d5.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* Edge inversions along a distinct route. *)
Lemma seq_second_run {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma bind_tail_run {F} k sh f args q(s u:state 64 F):code s=guest_table ->body_differs f q=true ->
child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,Qz7e.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh /\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>rewrite(entry_body_differs _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::path_after_ext.
Proof. vm_compute;reflexivity. Qed.
(* Lemma A: the exact system prefix below a reached system_route state of the same invocation. *)
Theorem system_prefix_of_route {F}(sys sc:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc ->
exists mid ls rt ev ef,evaluate(Qz996.fresh_tx_call,sys)=(None,mid) /\
Qz7e.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt /\
evaluate(function_body guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\
follows_route path_after_ext system_ext_tail(set_var(strlit "code")ev(set_locals(locals mid)ef))system_route sc.
Proof.
intros C R;destruct sys_route_checked as(Chk & Dst & Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(function_body guestFn_process_unchecked_system_transaction)with(Seq Qz996.fresh_tx_call system_after_new)in Route,Dst,R|-*.
destruct Route as(b1 & u1 & D1 & R1 & b2 & u2 & D2 & R2 & Rest).
cbn[descend]in D1;injection D1 as <-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(seq_second_run _ _ _ _ D0 R1)as Fresh.
change system_after_new with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as <-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(child_code _ _ _ _ C R1)as Cm.
destruct(bind_tail_run _ _ _ _ _ _ _ Cm Db R2)as(body & ls & rt & ev & ef & Ent & Run & _ & ->).
assert(Eb:body=function_body guestFn_ext_code_of).
{ destruct Ent as(vs & _ & L & _);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.

Lemma ext_entry_target {F}(x:state 64 F) ls rt:code x=guest_table ->
Qz7e.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt ->
exists target,has_word x(strlit "target")target /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs & A & L & _).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(w & ->);exists w;split;[exact V|].
unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
(* block_lookup_tail return with a local clock bound at its own result. *)


(* Lemma B: block/transaction tables at the exact system_ext_tail state, from the prefix evaluations only. *)
End Qz17d6.

Module Qz17d7.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz25a Qz195.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd62 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz3e Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz996 Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387 Qz249.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz31c Qz17d6 Qz17d5.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* active_message_tables at the exact system launch child p from the prefix of the enclosing system transaction (no whole-run Return). *)
End Qz17d7.

Module Qz17d8.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz25a Qz195.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd62 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz3e Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz996 Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387 Qz249.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.
Import Qz17d5.
Import Qz17d6.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz1d Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz63 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qz1c7.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd63.
Import Qz17d3 Qze78.
Import Qzd6b Qzd67 Qzde9.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdfe.

Import Qzd6c Qzf17 Qz9dc Qz97e Qz2f0.
Import Qzc95.
Import Qz17d4 Qz17d3 Qzce6 Qz31c.
Import Qz17d5 Qz17d6 Qz17d7.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* Entry facts at the exact enclosing system transaction of a system launch: discharged for the first system call;
   later system calls are returned as the explicit after_system_return alternative. *)
End Qz17d8.

Module Qz17d9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2a3 Qz1d Qz51.
Import asm.
Import Qz1.
Import Qz2c9 Qz195.
Import Qz46c.
Import Qz19d.
Import Parameters.
Import Qz46b Qz4be Qz19b Qz31f.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz196.
Import Qz4d1.
Import Qz4b9.
Import Qz322.
Import extra.
Import option.
Import list.
Import Qz320.
Import Qz4d2.

Import Qz9df.
Import Qz60f.
Import Qzdb.
Import Qzdc9.
Import Qz9e0.
Import Qze89.
Import Qz469.


Import Qz6d7.
Import Qz843.
Import Qzf51.

Import Qz4ba Qz4d1 Qz17cc Qz17c3 Qz1a3.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Theorem reached_root_message_path {F}(start x:state 64 F) msg:code start=guest_table ->
reached Qz1d.entry_call start root_open x ->has_word x(strlit "msg")msg ->
exists en,reached Qz1d.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals x=memory_globals en /\reached process_body en root_open x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(recover_sole_parent _ _ _ _ _ A C Site eq_refl) as(s1 & At1 & E1).
destruct(recover_sole_parent _ _ _ _ _ B C At1 eq_refl) as(s2 & At2 & E2).
destruct(recover_sole_parent _ _ _ _ _ D C At2 eq_refl) as(s3 & At3 & E3).
destruct(recover_sole_parent _ _ _ _ _ G C At3 eq_refl) as(en & At & E).
assert(Path:reached process_body en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run (Seq depth_guard_command guarded_open) en guarded_open s3) in E.
inversion E;subst;match goal with R:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in R;subst end.
unfold guarded_open in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold parent_bind in E2;inversion E2;subst;unfold parent_cont_bind in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold has_word in Msg|-*;cbn [set_locals set_var locals] in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem recover_caller_path {F} mark fn body arg sites (start en:state 64 F):
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached Qz1d.entry_call start body en ->
exists p s m,List.In p sites /\reached Qz1d.entry_call start p s /\has_word s arg m /\has_word en(strlit "msg")m /\memory_globals en=memory_globals s /\reached p s body en.
Proof.
intros ((D & P) & Header & Off & Initial & Fn & Only & Args) C R.
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start en body C Initial Off R Header) as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ (reached_root p s) Edge)as Path.
unfold message_named in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Marked) as Member;change(List.In p (route_sites fn)) in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg]) by(destruct p;cbn [calls_here] in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;destruct(FLOOKUP(locals s)arg) as[v|] eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as <- <-|discriminate].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(m & ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz17d9.

Module Qz17da.
Import Qz46.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.

Import Qz2a3.
Import Qz9ec.
Import Qz9ff.

Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz3a5 Qz1.
Import Parameters.
Import Qz1d Qz51 Qz17.
Import Qz1a3 Qz516 Qz4be Qz19b Qz162 Qz4b.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b5 Qz6b0.
Import Qz9b5.

Import lemmas.
Import Qz437 Qzdb Qz436 Qz9e5.

Import Qz31c.
Import Qz5f.

Import Qzcdb.

Import Qzce4 Qzce6 Qz50.

Import Qzc30 Qz9fd Qzced.
Import Qz889.

Import alignment.
Import Qzd64 Qzd63.
Import Qzd6a.

Import Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9.
Import Qzde7 Qze66.
Import Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze74 Qzd86.
Import Qze8d Qz4b9 Qz9e0.

Import Qze89.
Import Qz2a5.

Import Qz322.

Import extra.
Import option.

Import Qzd62 Qz4d6.

Import Qzd67.

Import Qz469.
Import asm.
Import list.
Import alist.

Import Qz17c9.

Import Qz2c9.

Import Qz4d2.
Import Qz4d5.

Import Qz6d7.

Import Qz843.

Import Qzf51.

Import Qz17cc.
Import Qzd87.

Import Qzdcf.
Import Qzf0a Qz9d4.


Import Qzcef.

Import Qz17d1.
Import Qz17d2.

Import ffi.

Import Qz996.

Import Qzcff.
Import Qzce2.

Import Qzd61.
Import Qzce6 Qz31c.
Import Qzd69.

Import Qz17d5.
Import Qz17d6.

Import Qz17d4.

Import Qzd62.
Import Qz9ff.

Import Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz3a5 Qz1.
Import Parameters.
Import Qz1d Qz51 Qz17.
Import Qz1a3 Qz516 Qz4be Qz19b Qz162 Qz4b.
Import SourceSemantics.
Import Qz2ff Qz22 Qz6b5 Qz6b0.
Import Qz9b5.

Import lemmas.
Import Qz437 Qzdb Qz436 Qz9e5.

Import Qz31c.
Import Qz5f.

Import Qzcdb.

Import Qzce4 Qzce6 Qz50.
Import Qz9ec.
Import Qzc30 Qz9fd Qzced.
Import Qz889.
Import Qzd63 Qzd64 Qzcff.
Import alignment.
Import Qzd61.





Import Qz996.
Import Qzd69 Qz1443 Qzd62 Qzd63 Qzd6a.
Import Qz17d5 Qz17d6.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* A block-table entry layout shared by the prepared (first system call) and indexed (later calls) layouts. *)
Definition block_rows_entry {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=
exists hp items,heap_ptr_at s hp /\List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr region hp)items /\List.NoDup(map table_address items) /\
forall b len,withdrawal_block_regions bs pl rows n log bo arr region hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.




Theorem fresh_entry_instances {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->block_rows_entry s bs pl rows n bo arr log region ->
exists hp stop old fresh,heap_ptr_at s hp /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row t hp)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group t stop(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp /\w2n hp+72<=w2n stop /\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region hp)hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0 (hp & old & H & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind).
- split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
+ apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+ split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem fresh_entry_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
block_rows_entry s bs pl rows n bo arr log region ->exists tx,active_block_transaction_tables t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(fresh_entry_instances start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)
as(tx & hp & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.


Import Qz469.
Import Qz17d9.





(* The tables/child facts at the launch child p, as produced by system_launch_tables_rows. *)
End Qz17da.

Module Qz17db.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.

Import Qz1740 Qz1741 Qz1565 Qz461.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ordinary_request_prefix reduced to the spine obligations of transaction_after_fresh false up to invoke_message. *)
Section Prefix.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).






End Prefix.
End Qz17db.

Module Qz17dc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz7e Qz19d Qz1a3 Qz248 Qz191.
Lemma cut_path_reaches {F} mark target(u:state 64 F) p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End Qz17dc.

Module Qz17dd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.


Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.

Import Qz17db Qz1741 Qz14f7 Qz464 Qz466 Qz4b2 Qz465 Qz460 Qz1472.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Reflective split of the ordinary prefix spine: read-only pieces and reader calls are discharged generically;
   residual stores, global assigns and writer calls remain as explicit site obligations. *)




Definition prefix_readers:=map strlit ["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition prefix_reader f:=existsb(fun k=>bool_decide(f=k))prefix_readers.
Example prefix_readers_checked:forallb(arithmetic_reader 8)prefix_readers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_read_env {F}:@read_env F prefix_reader.
Proof.
intros f R;apply(arithmetic_reader_sound 8);unfold prefix_reader in R;apply existsb_exists in R as(k & In & E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit ["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition prefix_writer f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition residual_leaf(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only prefix_reader p || residual_leaf p.
Definition prefix_callee f:=prefix_reader f || prefix_writer f.

Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=
if mark p then [] else match p with
|Seq a b=>inl a::spine_pieces mark b |Dec _ _ _ b=>spine_pieces mark b |DecCall _ _ _ _ q=>inr p::spine_pieces mark q |_=>[] end.
Definition piece_ok leaf callee(x:prog 64+prog 64):=match x with
|inl a=>invariant_check leaf callee a |inr(DecCall _ _ f _ _)=>callee f |inr _=>true end.
Definition piece_sites leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a |inr q=>[q] end.
Definition spine_sites leaf mark p:=flat_map(piece_sites leaf)(spine_pieces mark p).

Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Variables (leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem spine_check_sound p:
forallb(piece_ok leaf callee)(spine_pieces mark p)=true ->
(forall q,List.In q(spine_sites leaf mark p) ->leaf q=true ->preserves_phrase root start P q) ->
(forall q f args,List.In q(spine_sites leaf mark p) ->callee f=true ->calls_here q f args ->preserves_invocation root start P q f args) ->
spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold spine_sites in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;
destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map piece_ok piece_sites]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A & B);split.
+ apply(checked_sites_sound root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+ apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A & B);split.
+ apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+ apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.

Import Qz1425 Qzd55 Qz17dc.



Section Ordinary.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Definition prefix_core(s:state 64 F):=inv s /\mapped s /\be s=be start.
(* the core invariant closed under equal memory and globals, as the reflective framework requires *)
Definition prefix_inv(s:state 64 F):=exists t,memory_globals t=memory_globals s /\prefix_core t.







Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding(transaction_after_fresh false)).
(* ordinary_request_prefix from the residual site obligations: stores/global assigns and writer calls on the spine. *)


End Ordinary.
End Qz17dd.

Module Qz17de.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.
Import Qz465.
Import Qz466.
Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.

Import Qz149d Qz73d Qze6d Qz356 Qz72 Qz40a.
Import Qz17dd Qz1741 Qzcd1 Qz1097 Qz2f4 Qzd5c Qzd55 Qz9c4 Qz14f7 Qz2f5 ProtectedGlobal Qz461 Qz1425.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.


Lemma prefix_catalog_output {F}(s:state 64 F)bo arr pl rows n bs cell idx:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_output_state s bo arr idx.
Proof.
intros(_ & (j & J) & _) Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(journal_output_forget _ _ _ _ J).
Qed.
Lemma prefix_output_count {F}(s:state 64 F)bo arr idx:
request_output_state s bo arr idx ->gas_cell s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx (or_intror(or_introl eq_refl))))).
Qed.

(* Allocator sites of the ordinary prefix (alloc, htab_new): the block factory keeps every word below the entry
   heap pointer, the catalog globals are kept, and the request output is recovered from the catalog. *)
Definition factory_allow f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "memzero") || bool_decide(f=strlit "htab_new").
Definition factory_names:=map strlit ["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition factory_member f:=existsb(fun k=>bool_decide(f=k))(factory_names++[strlit "trap_with"]).
Example checked_factory_family:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))factory_member)(functions guestAst)=true /\
forallb factory_member factory_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition factory_keys_ok(b:prog 64):=forallb(fun k=>forallb(Qz2f5.entry_ok k factory_allow)(functions guestAst) &&keeps_key k factory_allow b)decoder_catalog_globals.
Example keys_alloc:factory_keys_ok(function_body guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.


Example keys_htab:factory_keys_ok(function_body guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.

Example keys_te:factory_keys_ok(function_body guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:factory_keys_ok(function_body guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
(* the block factory floor extended with the zeroing constructors te_new/msg_new *)
Definition ctor_floor:=fold_left add_arena_routine(map strlit ["memzero";"te_new";"msg_new"])block_factory_floor.
Lemma ctor_floor_sound {F} low:@credit_env(allocated_through low) F ctor_floor.
Proof. exact(fold_property add_arena_routine(@credit_env(allocated_through low) F)(@extend_credit_env _ (unrelated_heap_floor low) F)_ block_factory_floor(block_factory_floor_sound low)). Qed.


Definition ctor_name(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition ctor_body(env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
Lemma ctor_heap_prefix {F}(env:bool)(s t:state 64 F)ret:code s=guest_table ->
evaluate(ctor_body env,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\(w2n m<=w2n heap_limit ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[ctor_body]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(new_message_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.

Lemma factory_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f factory_names ->Qz7e.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Section Factories.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(prefix_inv start bo arr pl rows n bs cells).







Definition allocator_site f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").



(* Global assignments to names outside the heap pointer and the catalog globals. *)





Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding(transaction_after_fresh false)).






(* ordinary_request_prefix with the allocator sites (alloc, htab_new, te_new, msg_new) and the global
   assignment (bal_index) discharged: what remains are the stores and the non-allocator writers. *)


End Factories.
End Qz17de.

Module Qz17df.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1d Qz5 Qz3 Qz7e Qz17 Qz2ff Qz4b Qz162 Qz6b3 Qz6af Qz6b1 Qz6b0 Qz889 Qz88a Qz996 Qz998 Qz999 Qz8c Qz183 Qz684 Qz995 Qz993 Qz50 Qz1 Qz63 Qz655 Qz9b4 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9b5 Qz67a Qz5c4.
Import Qz19d Qz1a3 Qz161 Qz681 Qzae4 Qz9b6 Qz4d1.
Import Qzae5.
Import Qzae6 Qzae7 Qz9b7.
Import Qz4d2 Qz4be Qz9b8 Qz2f5 Qz974.
Import Qz743 Qz5f2 Qz60f Qz31c Qzcf7 Qz9c4 Qzcf8 Qzcf9 Qzcfa Qzcfb Qz40a Qzcfc Qz9c3 Qz9d3 Qz9e3 Qz436.
Import Qzcef Qzcfe Qzae8 Qz6b7.
Import Qzaff Qz9c6.
Import Qzcee.
Import Qz9ed Qz9ee.
Import Qz22 Qz437 Qzd04 Qz9f4 Qzce3 Qzd07 Qzd08.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzd00 Qzcff.
Import Qzd09 Qz516 Qz9f2 Qzd0a Qz9f6 Qzd04 Qzd0b Qzcfe.
Import Qzd1b Qzd03 Qzd1d Qz9bd Qzcf3 Qzcf4 Qzd01.
Import Qzcf6 Qz46 Qzdb Qz7f Qz67b Qzd4e Qzd4d Qzd4f Qz5da.
Import Qz1472 Qzd55 Qzd54 Qzd24.
(* The returned request blob occupies fresh memory. In the old heap only
   the output count and the two words of its selected descriptor may change. *)
Theorem request_append_footprint {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
let slot:=(arr+idx*n2w 16)%w in
exists next,globals t=globals s |+(strlit "heap_ptr",ValWord next) /\
w2n hp+8<=w2n next<=w2n heap_limit /\
memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M Hp (oldhp & buf & bs & tab & H & Sk & Lo & Sp & (Bo & BoEnd & (old & Ptr & Fit & Hi) & Flds) & Rows) Ix Run slot.
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
rewrite Hp in Ptr;injection Ptr as <-.
destruct(Flds 56 arr (or_introl eq_refl))as(_ & A).
destruct(Flds 64 idx (or_intror(or_introl eq_refl)))as(_ & K).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(appended_payload_frame s t hp len rv M Hp Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->leaf_table_slot s bo off w ->leaf_table_slot pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }

assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(appended_descriptor_frame pub fin bo arr idx hp len rv Bp (Fields 56 arr ltac:(lia) A)(Fields 64 idx ltac:(lia) K) Blob Nn Ne Publish)as(G & Count & Mem).
exists next;split;[now rewrite Gt,G|split;[lia|split;[now rewrite Mt|]]].
intros a Old X Y Z;rewrite Mt,(Mem a X Y Z);exact(Keep a Old).
Qed.

Import Qzd5c Qzd50.
Lemma journal_output_append {F}(s t:state 64 F)bo arr idx rv:
mapped s ->journal_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
journal_output_state t bo arr (idx+n2w 1)%w.
Proof.
intros M (hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap &
(B & BoEnd & (old & Ptr & Fit & Hi) & Fields) & Rows) Count Run.
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & A).
destruct(Fields 64 idx (or_intror(or_introl eq_refl)))as(_ & I).
destruct(append_returns_scalar_length s t rv Run)as(len & Len).
destruct(returning_append_owned s t hp bo arr idx bs tab (journal_output_regions key log bo arr)
len rv M H Hi Len B A I ltac:(lia) Fit Count (or_introl(or_intror(or_introl(conj eq_refl eq_refl))))
(or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Rows Run)
as(next & Hp & Size & G & Inc & Addr & Kept).
exists next,key,log,bs,tab;split;[exact Hp|].
split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[rewrite G,FLOOKUP_UPDATE;exact J|split;[rewrite G,FLOOKUP_UPDATE;exact Cap|]]].
repeat first [split;[assumption|]].
split;[|exact Kept].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v [E|[E|[]]];inversion E;subst;split;first [lia|assumption].
Qed.

Import Qz39b.
Lemma request_append_separate_words {F}(s t:state 64 F)hp bo arr idx rv:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
forall b len,w2n b+len<=w2n hp ->segment_apart b len bo 72 ->segment_apart b len arr 128 ->
forall a,contained_word b len a ->memory t a=memory s a.
Proof.
intros M H Output Ix Run.
destruct(request_append_footprint s t hp bo arr idx rv M H Output Ix Run)as(next & G & Span & Count & Keep).
destruct Output as(h & buf & bs & tab & Old & Sk & Lo & Gap & (B & BoEnd & top & Fields) & Rows).
destruct top as(q & Q & Fit & Hi).
unfold heap_ptr_at in H,Old;rewrite H in Old,Q;injection Q as <-.
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;
pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia. }
assert(Plus:w2n(slot+n2w 8)%w=w2n slot+8)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(CountOff:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
intros b len FitB Out Arr a Cell;unfold segment_apart in Out,Arr;unfold contained_word in Cell.
fold slot in Keep;apply Keep;[lia| | |];intro E;apply(f_equal w2n)in E;lia.
Qed.

Import Qz9fd Qzc2d Qzd60.
Lemma request_append_table_group {F}(s t:state 64 F)hp bo arr idx rv owns items:
mapped s ->heap_ptr_at s hp ->request_output_state s bo arr idx ->w2n idx<8 ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
instance_group s hp owns items ->owns bo 72 ->owns arr 128 ->
exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\instance_group t next owns items.
Proof.
intros M H Out Ix Run Group Bo Arr.
destruct(request_append_footprint s t hp bo arr idx rv M H Out Ix Run)as(next & G & Span & Count & Frame).
exists next;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(group_data_frame s t hp next owns items Group ltac:(lia) D B).
intros q b len a In Seg Cell.
destruct(proj1 Group q In)as(Ready & Apart).
destruct(instance_span s hp q b len Ready Seg)as(_ & End).
apply(request_append_separate_words s t hp bo arr idx rv M H Out Ix Run b len End);[| |exact Cell].
- specialize(Apart bo 72 b len Bo Seg);unfold segment_apart in *;tauto.
- specialize(Apart arr 128 b len Arr Seg);unfold segment_apart in *;tauto.
Qed.
End Qz17df.

Module Qz17e0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1443 Qz14f4 Qz1433 Qzd63 Qz14be Qzc30 Qz1444 Qzefa Qz13e7 Qzd69 Qz46 Qz9fd Qzc2d Qzd60 Qz1441 Qz9f7 Qz39b Qzd6a Qz50 Qz9c4 Qz162 Qz6b5 Qz6b0 Qz6af Qz67b Qz183 Qzdb.
Open Scope N_scope.

Import panLang.
Import Ast.
Import Qz17df Qzd54 Qzd55 Qzd5c Qzd24 Qz17 Qz1d Qz5 Qz3 Qz4b Qz9f2 Qz7f Qzdb Qz46.

Local Lemma append_block_slots {F}(s t:state 64 F)bs (hp:word64) items:
w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Fit D Keep Rows.
set(plan:=block_rows++[account_index_table])in *.
assert(Slots:forall row,List.In row plan ->record_offset row+8<=80).
{ unfold plan;intros row H;cbn[block_rows account_index_table List.app List.In]in H.
repeat destruct H as[<-|H];try (vm_compute;discriminate);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs ((Dom & Slot) & Width & Stride) Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)];split;[now rewrite D|].
unfold gas_cell in *;rewrite Keep;[exact Slot|].
specialize(Slots spec(or_introl eq_refl));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros row In;apply Slots;now right.
Qed.

Theorem request_append_indexed_views {F}(s t:state 64 F)bs pl rows n bo arr idx rv:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
journal_output_state s bo arr idx ->w2n idx<8 ->
indexed_block_tables s bs pl rows n bo arr ->
evaluate(function_body guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
indexed_block_tables t bs pl rows n bo arr /\
forall hp top segments records zones,heap_ptr_at s hp ->heap_ptr_at t top ->
block_catalog_views s hp bs segments records zones ->block_catalog_views t top bs segments records zones.
Proof.
intros M Bs J Ix (hp & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch) Run.
pose proof(journal_output_forget _ _ _ _ J)as Out.
destruct(J)as(old & key & l & bs0 & tab & Old & Sk & L & Cap & Low & Before & End & Gap & Fields & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Read as(Bs0 & Tab & Sp & Head & TabEnd & Away & Contents);rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(request_append_separate_words s t hp bo arr idx rv M H Out Ix Run)as Keep.
destruct(request_append_footprint s t hp bo arr idx rv M H Out Ix Run)as(top & Gl & Grow & Count & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(BoR:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
assert(ArrR:buffer_block_regions bs pl rows n log bo arr buf arr 128)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
destruct(request_append_table_group s t hp bo arr idx rv _ items M H Out Ix Run Group BoR ArrR)
as(next & Next & Span & NewGroup).
unfold heap_ptr_at in Next;rewrite Gl,FLOOKUP_UPDATE in Next;injection Next as <-.
assert(Header:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ apply(Keep bs 80 ltac:(lia)).
- specialize(Away bo 72 (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))));unfold segment_apart in *;tauto.
- specialize(Away arr 128 (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))));unfold segment_apart in *;tauto. }
assert(ReadyTop:instance_ready t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl D B _).
intros b len a Seg Cell.
destruct(instance_span s hp r b len (conj Base(conj W(conj Wide Content))) Seg)as(Begin & Bound).
apply(Keep b len Bound);[unfold segment_apart;right;lia|unfold segment_apart;right;lia|exact Cell].
}
assert(Binding:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items)
by(exact(append_block_slots s t bs hp items ltac:(lia) D Header Rows)).
split.
- exists top,log,buf,items,r;split;[unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Gl,FLOOKUP_UPDATE;exact Log|split;[rewrite Gl,FLOOKUP_UPDATE;exact Buf|]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|]]]].
split;[exact NewGroup|split;[exact ND|split]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[rewrite Gl,FLOOKUP_UPDATE;exact Index|split;[exact Width|split;[exact Order|split]]].
* exact ReadyTop.
* split;[|exact Scratch].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
-- exact(Apart b len c k (or_introl Prefix) Segment).
-- right;pose proof(instance_span s hp r c k Ready Segment)as(_ & Bound);lia.
-- exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
- intros h z segments records zones Old Top (Peers & IndexView).
unfold heap_ptr_at in Old,Top;rewrite H in Old;injection Old as <-.
rewrite Gl,FLOOKUP_UPDATE in Top;injection Top as <-.
split.
+ intros other B' R' q In.
assert(other=items)by(exact(bound_instance_list_unique t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 NewGroup item InItem)))).
subst other;exact(Peers items Rows (fun item InItem=>proj1(proj1 Group item InItem)) q In).
+ intros q Name Q.
assert(q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r ReadyTop)).
rewrite Gl,FLOOKUP_UPDATE in Name;rewrite Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Qz17e0.

Module Qz17e1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz7f Qz194 Qzd5c Qz46 Qzd24 Qzdb Qz9f2 Qzd55 Qz4c Qza4 Qz19d Qz1 Qz437 Qzfea Qz1093 Qz4b Qz67b Qz5 Qz39b Qza5 Qz162.
Open Scope N_scope.

Lemma receipt_counter_write {F}(s t:state 64 F)bo off name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
evaluate(accumulate off name,s)=(r,t) ->
globals t=globals s /\forall a,a<>(bo+n2w off)%w ->memory t a=memory s a.
Proof.
intros B Run;unfold accumulate in Run.
set(e:=Op asm.Add[gas_load(strlit "bo")off;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo")bo off B)as Addr.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Addr in Run.
destruct(eval s e)as[v|]eqn:E;[|injection Run as _ <-;auto].
destruct(op_returns_word s _ _ _ E)as[w ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN _ _));injection Run as _ <-;split;try reflexivity.
intros a Ne;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Qz17e1.

Module Qz17e2.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd01 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzd55 Qz1472 Qzd24 Qzd54 Qz67b Qzd20.
Lemma ancestor_request_output {F}(s t:state 64 F)off v bo arr idx:
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->
has_word s(strlit "offset")off ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros Before O Run(hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
pose proof Rows as(B & Slot & Floor & TabGap & Fit & Sep & Shape).
pose proof(Sep bo 72 (or_intror(or_introl(conj eq_refl eq_refl))))as Apart;specialize(Before bs B);unfold segment_apart in Apart.
pose proof(ancestor_return_frame s t bs off tab v B O ltac:(lia) Run)as[G _].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (old & Pr & Span & Hi) & V);split;[rewrite G;exact Bo|split;[exact Ends|split;[exists old;rewrite G;auto|]]].
intros j w Member;destruct(V _ _ Member)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|]].
assert(Addr:w2n(bo+n2w j)%w=w2n bo+j)by(apply frame_slot_offset;pose proof(w2n_lt old);lia).
unfold gas_cell;rewrite(proj2(ancestor_return_frame s t bs off _ v B O ltac:(rewrite Addr;lia) Run));exact W.
- apply(block_table_fields_frame s t hp bs tab _ Rows ltac:(now rewrite G) Dom Byte).
intros a Room _;exact(proj2(ancestor_return_frame s t bs off a v B O Room Run)).
Qed.
Lemma history_ancestor_output {F}(s t:state 64 F)bo arr idx:(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo) ->mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros Before M Run S;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(request_output_same z _ bo arr idx eq_refl eq_refl eq_refl eq_refl).
apply(ancestor_request_output en z (n2w 1) val bo arr idx);[exact Before|unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body|].
exact(request_output_same s en bo arr idx eq_refl eq_refl eq_refl eq_refl S).
Qed.
End Qz17e2.

Module Qz17e3.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd01 Qzd02 Qz996 Qz31c Qz60f Qz9ff.
Import Qzd20 Qz17e2 Qzd6e Qzd55 Qzd5a Qzd27 Qzd24 Qzcef.
Import Qz14f7 Qzd5c Qzdb.
Lemma catalog_request_output_value {F}(s:state 64 F)bo arr pl rows n bs cell idx:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_output_state s bo arr idx.
Proof.
intros(_ & (j & J) & _) Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(journal_output_forget _ _ _ _ J).
Qed.
Lemma request_output_count_value {F}(s:state 64 F)bo arr idx:
request_output_state s bo arr idx ->gas_cell s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx (or_intror(or_introl eq_refl))))).
Qed.
End Qz17e3.

Module Qz17e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1443 Qz14f4 Qz1433 Qzd63 Qz14be Qzc30 Qz1444 Qzefa Qz13e7 Qzd69 Qz46 Qz9fd Qzc2d Qzd60 Qz1441 Qz9f7 Qz39b Qzd6a Qz50 Qz9c4 Qz162 Qz6b5 Qz6b0 Qz6af Qz67b Qz183 Qzdb.
Open Scope N_scope.

Import panLang.
Import Ast.
Import Qz17df Qzd54 Qzd55 Qzd5c Qzd24 Qz17 Qz1d Qz5 Qz3 Qz4b Qz9f2 Qz7f Qzdb Qz46.

Import Qz17e1 Qz194 Qz17e0 Qza4.

Theorem catalog_index_piece_frame {F}(s t:state 64 F)bs pl rows n bo arr hp top:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
indexed_block_tables s bs pl rows n bo arr ->
indexed_block_tables t bs pl rows n bo arr /\forall parts records zones,
block_catalog_views s hp bs parts records zones ->block_catalog_views t top bs parts records zones.
Proof.
intros Hp Top Grow BsEnd D B Header PeerFrame Builder Journal Buffer Ix
(h & log & buf & items & r & H & Log & Buf & Align & Arr & Fit &
Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Next:instance_group t top (buffer_block_regions bs pl rows n log bo arr buf)items).
{ apply(group_data_frame s t hp top _ items Group Grow D B).
intros q b len a In Seg Cell;destruct(proj1 Group q In)as(Rdy & Sep).
exact(PeerFrame log buf items Group Rows q In Rdy b len Seg a Cell). }
assert(ReadyTop:instance_ready t top r).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content Grow W eq_refl D B _).
intros b len a Seg Cell;exact(Builder r Index (conj Base(conj W(conj Wide Content))) b len Seg a Cell). }
assert(Binding:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items)
by(exact(Qz17e0.append_block_slots s t bs hp items ltac:(lia) D Header Rows)).
split.
- exists top,log,buf,items,r;split;[exact Top|split;[now rewrite Journal|split;[now rewrite Buffer|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact Binding|split;[exact Next|split;[exact ND|split]]]]]].
+ intros b len Seen;specialize(Bounds b len Seen);lia.
+ split;[now rewrite Ix|split;[exact Width|split;[exact Order|split;[exact ReadyTop|split;[|exact Scratch]]]]].
intros b len c k [Prefix|[(-> & ->)|Peer]] Segment.
* exact(Apart b len c k (or_introl Prefix) Segment).
* right;pose proof(instance_span s hp r c k Ready Segment)as(_ & Bound);lia.
* exact(Apart b len c k (or_intror(or_intror Peer)) Segment).
- intros parts records zones (Peers & IndexView).
split.
+ intros other B' R' q In.
assert(other=items)by(exact(bound_instance_list_unique t top top bs _ other items B' Binding R'
(fun item InItem=>proj1(proj1 Next item InItem)))).
subst other;exact(Peers items Rows (fun item InItem=>proj1(proj1 Group item InItem)) q In).
+ intros q Name Q;assert(q=r).
{ apply(reusable_address_unique t top top q r (fresh_instance_is_reusable t top q Q)
(fresh_instance_is_reusable t top r ReadyTop)).
rewrite Ix,Index in Name;injection Name as E;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End Qz17e4.

Module Qz17e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1443 Qz14f4 Qz1433 Qzd63 Qz14be Qzc30 Qz1444 Qzefa Qz13e7 Qzd69 Qz46 Qz9fd Qzc2d Qzd60 Qz1441 Qz9f7 Qz39b Qzd6a Qz50 Qz9c4 Qz162 Qz6b5 Qz6b0 Qz6af Qz67b Qz183 Qzdb.
Open Scope N_scope.

Import panLang.
Import Ast.
Import Qz17df Qzd54 Qzd55 Qzd5c Qzd24 Qz17 Qz1d Qz5 Qz3 Qz4b Qz9f2 Qz7f Qzdb Qz46.

Import Qz17e1 Qz194 Qz17e0 Qza4.

Import Qz17e4.
Theorem catalog_window_index {F}(s t:state 64 F)bs pl rows n bo arr hp top low:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->w2n bs+80<=w2n hp ->low<=w2n arr ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
indexed_block_tables s bs pl rows n bo arr ->
indexed_block_tables t bs pl rows n bo arr /\forall parts records zones,
block_catalog_views s hp bs parts records zones ->block_catalog_views t top bs parts records zones.
Proof.
intros Hp Top Grow D B Lo BsEnd ArrLo Keep Journal Buffer Ix Index.
apply(catalog_index_piece_frame s t bs pl rows n bo arr hp top Hp Top Grow BsEnd D B).
- intros a [L U];apply Keep;lia.
- intros log buf items Group Rows q In Rdy b len Seg a Cell.
assert(Front:buffer_block_regions bs pl rows n log bo arr buf (n2w 88)(w2n bs+80-88))
by(unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto).
destruct(proj1 Group q In)as(_ & Sep).
pose proof(instance_span s hp q b len Rdy Seg)as(Min & Max).
pose proof(proj1 Rdy)as Base;unfold sourceBase in Base.
specialize(Sep (n2w 88)(w2n bs+80-88)b len Front Seg);unfold segment_apart in Sep;
change(w2n(n2w 88:word 64))with 88 in Sep;destruct Cell;apply Keep;lia.
- intros q Name Ready b len Seg a Cell.
pose proof Index as(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Key & _ & Order & R & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q Ready)
(fresh_instance_is_reusable s hp r R));rewrite Key in Name;now injection Name).
subst q;destruct(instance_span s hp r b len Ready Seg)as(Begin & Bound);destruct Cell;apply Keep;lia.
- exact Journal.
- exact Buffer.
- exact Ix.
- exact Index.
Qed.
End Qz17e5.

Module Qz17e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Lemma catalog_read_table_frame {F}(s t:state 64 F)hp top bs tab owns:
owned_block_read_layout s hp bs tab owns ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
memory t(bs+n2w 72)%w=memory s(bs+n2w 72)%w ->
(forall a,instance_ready s hp(address_table tab a) ->forall b len,
instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
owned_block_read_layout t top bs tab owns.
Proof.
intros R Grow Key Dom Byte Slot Keep.
destruct(block_address_instance s hp bs tab owns R)as(a & Ready & Apart).
destruct Ready as(Base & Width & Wide & Content).
assert(New:instance_ready t top(address_table tab a)).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp top tab 20 24 3 a Content Grow Width eq_refl Dom Byte _).
intros b len x Seg In;exact(Keep a(conj Base(conj Width(conj Wide Content))) b len Seg x In). }
destruct R as(Bs & (D & W) & Floor & Gap & Fit & Sep & _).
split;[now rewrite Key|split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Slot]|]].
repeat first[split;[assumption|]|split;[lia|]].
exact(address_instance_as_table t top tab a owns New Apart).
Qed.
Theorem catalog_owned_words_frame {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall tab,gas_cell s bs 72=Word tab ->forall a,instance_ready s hp(address_table tab a) ->
forall b len,instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
(forall dir parts records zones floor,catalog_directory s hp dir parts records zones ->
block_catalog_views s hp bs parts records zones ->catalog_address_floor dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->catalog_protected_region parts records zones cell 8 ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab DirWords Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_index_piece_frame s t bs pl rows n bo arr hp top H Top (proj1 Span) ltac:(lia) D B Header Peer Builder ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite OutputWord;[exact Value|destruct In as[[= E _]|[[= E _]|[]]];lia].
* apply(catalog_read_table_frame s t hp top bs tab _ Read (proj1 Span) ltac:(key_eq Names) D B).
-- apply Header;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- exact(DirWords directory parts records zones floor Dir Views Address Floor Cell).
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qz17e6.

Module Qz17e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.
Inductive catalog_read_word {F}(s:state 64 F)hp bs pl rows n bo arr cell :word 64 ->Prop:=
| read_payload off:(off=48 \/off=56) ->catalog_read_word s hp bs pl rows n bo arr cell (pl+n2w off)%w
| read_output off:(off=56 \/off=64) ->catalog_read_word s hp bs pl rows n bo arr cell (bo+n2w off)%w
| read_block a:contained_word bs 80 a ->catalog_read_word s hp bs pl rows n bo arr cell a
| read_table tab b len a:instance_ready s hp tab ->instance_segments tab b len ->contained_word b len a ->
((exists log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\List.In tab items) \/
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address tab)) \/
exists dir arrays,gas_cell s bs 72=Word dir /\tab=address_table dir arrays) ->
catalog_read_word s hp bs pl rows n bo arr cell a
| read_directory dir parts records zones floor b len a:catalog_directory s hp dir parts records zones ->
block_catalog_views s hp bs parts records zones ->catalog_address_floor dir records zones floor ->
w2n arr+128<=floor<=w2n hp ->catalog_protected_region parts records zones cell 8 ->
directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->
catalog_read_word s hp bs pl rows n bo arr cell a.
Theorem catalog_read_word_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr cell:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H T Span Dom Byte Keep Keys.
apply(catalog_owned_words_frame s t bo arr pl rows n bs cell hp top M H T Span Dom Byte).
- intros off O;apply Keep;now constructor 1.
- intros off O;apply Keep;now constructor 2.
- intros a I;apply Keep;now constructor 3.
- intros log buf items G Rows q In Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|left;eauto 7].
- intros q Name Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;now left].
- intros dir Name arrays Ready b len S a I;apply Keep;eapply read_table;[exact Ready|exact S|exact I|right;right;eauto].
- intros;apply Keep;eapply read_directory;eassumption.
- exact Keys.
Qed.
Lemma catalog_read_word_below {F}(s:state 64 F)hp bs pl rows n bo arr cell:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
forall a,catalog_read_word s hp bs pl rows n bo arr cell a ->w2n a+8<=w2n hp.
Proof.
intros Hp ((Bs & PlLo & PlEnd & _) & (idx & h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read) & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
destruct Out as(_ & _ & (q & Ptr & Fit & _) & _);unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
intros a W;destruct W as[off Off|off Off|a C|r b len a Ready S C Owner|dir parts records zones floor b len a Cat Views Addr Floor Prot Piece C].
- destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold contained_word in C;lia.
- destruct(instance_span s hp r b len Ready S);unfold contained_word in C;lia.
- pose proof(directory_piece_bounds s hp dir parts records zones Cat b len Piece);unfold contained_word in C;lia.
Qed.
End Qz17e7.

Module Qz17e8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.


Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.
Import Qz17dd Qz17de Qz1741 Qz17e7 Qzcd1 Qz149d Qz2f5 Qz14f7 Qz461 Qz248 Qz191 Qz17db Qz464 Qz466 Qz4b2 Qz465 Qz460 Qz1472 Qz17dc.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The ordinary prefix re-rooted at the state m after state_fresh_tx, with an invariant that freezes the protected
   catalog words of m. Words of allocations made after m lie at or above the heap pointer h0 of m, so they never
   meet those words, whatever allocations intervene. *)
Section Frozen.
Context {F:Type}.
Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Definition frozen_core(t:state 64 F):=
mapped t /\be t=be m /\(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) /\
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,memory_globals x=memory_globals t /\frozen_core x.
Lemma frozen_same s t:memory_globals t=memory_globals s ->frozen s ->frozen t.
Proof. intros E(x & Ex & Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:state_frame t=state_frame s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold memory_globals;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma frozen_core_at t:mapped t ->be t=be m ->frozen t ->frozen_core t.
Proof.
intros Mt Bt(x & E & (Mx & Bx & (top & Top & Span) & Reads & Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold heap_ptr_at;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma frozen_of_core t:frozen_core t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.

Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:heap_ptr_at m h0.

Lemma frozen_inv t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(frozen_core_at t Mt Bt Ft)as(_ & _ & (top & Top & Lo & Hi) & Reads & Keys).
destruct Im as(Out & All);destruct Cells as(c0 & C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->prior_withdrawal_catalog t bo arr pl rows n bs c).
{ intros c Hc;apply(catalog_read_word_frame m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt);
[exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(prefix_catalog_output t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold gas_cell;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(prefix_output_count m bo arr _ Out).
Qed.

Lemma frozen_below c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(catalog_read_word_below m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.

(* A step that keeps every word below the entry heap pointer, the catalog globals and the heap range. *)
Lemma frozen_step u t hu:frozen_core u ->heap_ptr_at u hu ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n hu<=w2n top<=w2n heap_limit) ->
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core t.
Proof.
intros(_ & _ & (top & Top & Lo & _) & Reads & Keys)Hu Mt Bt(top' & Top' & Lo' & Hi')Low K.
unfold heap_ptr_at in Top,Hu;rewrite Hu in Top;injection Top as <-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(frozen_below c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
(* A step that keeps the globals and every word below h0 (for instance a store at or above h0). *)
Lemma frozen_step_low u t:frozen_core u ->mapped t ->be t=be m ->globals t=globals u ->
(forall a,w2n a<w2n h0 ->memory t a=memory u a) ->frozen_core t.
Proof.
intros(_ & _ & (top & Top & Span) & Reads & Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold heap_ptr_at;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(frozen_below c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.

(* Effect of an allocator call: words below the entry heap pointer and the catalog globals are kept,
   and the heap pointer grows within the limit. *)
Lemma allocator_effect {F}(u t:state 64 F)f args b ls rt ret hu:
allocator_site f=true ->mapped u ->Qz7e.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->heap_ptr_at u hu ->w2n hu<=w2n heap_limit ->
(exists top,heap_ptr_at t top /\w2n hu<=w2n top<=w2n heap_limit) /\
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold allocator_site in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs & _ & L & _).
assert(Body:exists g,(exists ps sh,FLOOKUP guest_table f=Some(ps,(function_body g,sh))) /\factory_keys_ok(function_body g)=true /\
(f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=block_factory_name k) /\
(f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=ctor_name env /\function_body g=ctor_body env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g & (ps & sh & Fn) & Kg & Blk & Ctor).
assert(Eb:b=function_body g)by exact(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 decoder_catalog_globals ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold factory_keys_ok in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);
apply Bool.andb_true_iff in Kg as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Ctor Fc)as(env & -> & _).
assert(Floor:ctor_floor(ctor_name env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(ctor_floor_sound(w2n hu)(ctor_name env)Floor vs b ls rt L'(dec_clock u)t ret Mu
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Ctor Fc)as(env & _ & Eg);rewrite Eb,Eg in Run.
destruct(ctor_heap_prefix env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p & P & Keep).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock u))hu)by exact H.
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as <-.
intros a Lo;exact(Keep Limit a Lo).
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
(* the transaction body cut at invoke_message: reached states from it never enter process_message_call *)
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).





(* path_preserves for the cut body: the caller path runs over the full body, the spine over the cut one. *)
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Variable target:prog 64.


End CutSpine.

Section Sites.
Context {F:Type}.
Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis H0:heap_ptr_at m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).






End Sites.

(* ordinary_request_prefix from frozen site obligations, rooted at the cut body and the state after state_fresh_tx. *)
End Qz17e8.

Module Qz17e9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz400 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.
Import Qz465.

Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.
Import Qz17e8 Qz17dd Qz17de Qz1741 Qz17e7 Qz100d Qz93e Qz634 Qz5da Qz5db Qz5d9 Qz5f9 Qz2f4 Qz248 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Stores into fresh records of the ordinary prefix (te+off, m+off, al_addrs). A dataflow over the root activation
   tracks locals bound by te_new/msg_new/alloc, whose results are heap pointers at or above the entry heap pointer;
   callee activations never reach such a store, since the cut body calls no function that can. *)
Definition tracked_alloc f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit ["te";"m";"al_addrs"].
Definition fresh_target(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition fresh_mark(p:prog 64):=match p with panLang.Store a _=>fresh_target a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition keep_in(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition fresh_addr(env:list varname)(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env && (w2n c<=?4096)
|Var Local x=>existsb(fun k=>bool_decide(x=k))env |_=>false end.
Lemma fresh_addr_inv env(a:exp 64):fresh_addr env a=true ->
(exists x,a=Var Local x /\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env /\w2n w<=4096).
Proof.
unfold fresh_addr;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H & Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k & In & E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fr env a && fr(keep_in a env)b
|If _ a b=>fr env a && fr env b
|While _ b=>fr(keep_in b env)b
|Dec y _ _ b=>fr(drop y env)b
|DecCall y _ f _ b=>fr(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end
|panLang.Store a _=>negb(fresh_target a) || fresh_addr env a
|_=>true end.
Definition fresh_ok {F} low(env:list varname)(s:state 64 F):=
forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n heap_limit.
Lemma fresh_ok_keep {F}(s u:state 64 F)low env pr:fresh_ok low env s ->
(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->fresh_ok low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I & Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.

(* The value returned by a tracked allocator is the caller's heap pointer. *)
Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=guest_table ->tracked_alloc f=true ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
heap_ptr_at s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs & _ & L & _).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock s))hp)by exact H.
unfold tracked_alloc in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nv & _ & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock s))u nv val C ltac:(unfold has_word;exact Ln)Run)
as(p & P & _ & _ & -> & _).
unfold heap_ptr_at in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_message_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.

Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fr];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.

Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).

(* Functions that may (transitively) reach a fresh-target store: none of them is called from the cut body. *)
Fixpoint has_mark(p:prog 64):bool:=fresh_mark p || match p with
|Seq a b|If _ a b=>has_mark a || has_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_mark b |_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with
|Seq a b|If _ a b=>callees a++callees b
|While _ b|Dec _ _ _ b=>callees b
|DecCall _ _ f _ b=>f::callees b
|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[] end
|_=>[] end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad || existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l) end.
Definition marked_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_mark(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f marked_callers).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(excluded_entry fresh_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(excluded_entry no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition tracked_observer(p:prog 64):=match p with DecCall _ _ f _ _=>tracked_alloc f|_=>false end.
Example tracked_observer_checked:forallb(excluded_entry tracked_observer Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.

Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u body_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.

(* ordinary_request_prefix with the fresh-record stores also discharged. *)
End Qz17e9.

Module Qz17ea.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a Qz7.
Definition destination_key:=panLang.Load One(message_slot 32).











Local Opaque destination_key.
End Qz17ea.

Module Qz17eb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a Qz7.
Import Qz1b Qz19f Qz29f Qzdc5.
Definition destination_operand(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.


Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with
|Seq a b=>destination_fields lo hi a &&destination_fields lo hi b|panLang.Skip=>true
|Store a e=>match fixed_offset(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&destination_operand e|_=>false end
|_=>false end.
End Qz17eb.

Module Qz17ec.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a Qz7.
Import Qz17ea Qz17eb Qzdc7 Qz1b.
Import Qzdc5.
Definition recipient_choice:=match after_storage_warming with Seq _ (DecCall _ _ _ _ (Seq branch _))=>branch|_=>panLang.Skip end.


Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qz17ec.

Module Qz17ed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Definition contract_digest_binding:=match find_binding(strlit "h")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_digest_tail:=match contract_digest_binding with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition contract_hash_input:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition contract_hash_length:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition contract_hash_call:=discard "keccak256"[contract_hash_input;contract_hash_length;loc "h"].
Definition contract_copy_call:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma contract_digest_shape:contract_digest_binding=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]contract_digest_tail /\
contract_digest_tail=Seq contract_hash_call(Seq contract_copy_call(heap_scope_exit(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem contract_digest_frame {F}(s t:state 64 F) ret st pad h out mark frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "h")h ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->hash_permissions frame st pad h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_tail,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 contract_digest_shape) in Run.
destruct(returning_sequence contract_hash_call _ _ _ _ eq_refl Run) as(u & Hash & After).
destruct(returning_sequence contract_copy_call _ _ _ _ eq_refl After) as(v & Copy & Done).
unfold heap_scope_exit in Done;destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl Done) as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) as Cv.
destruct(hash_call_length_operand s u _ _ _ C Hash) as(len & Len).
pose proof(word_keccak_call_frame s u contract_hash_input contract_hash_length (loc "h") st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own) as Hashed.
pose proof(discard_call_locals _ _ _ _ Hash) as Lu;pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact Out).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v (loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20)) out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Ro Copy) as Writes.
destruct(release_mark_effect v z mark Cv Mv Release) as(_ & Mem & G).
apply returned_empty_locals in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(frame_byte_range u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz17ed.

Module Qz17ee.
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
Import Qz1 Qz3 Qz5 Qz3ac Qz3a9.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem list_header_output_range {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->
w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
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
apply(rlp_header_output_range entry z dst len ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz17ee.

Module Qz17ef.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Definition contract_header_binding:=match find_binding(strlit "hl")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_header_call:=discard "rlp_encode_list_header"[contract_hash_input;loc "payload"].
Example contract_header_shape:contract_header_binding=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq contract_header_call contract_digest_binding).
Proof. reflexivity. Qed.
Lemma contract_header_store {F}(s t:state 64 F) buf width:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(contract_header_call,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s contract_hash_input=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width))) in Hl;unfold contract_hash_input;cbn [eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[contract_hash_input;loc "payload"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite Dst in Args;destruct(eval s(loc "payload")) as[v|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9) by(apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width) by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(returning_list_header st z dst rv C ltac:(unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ltac:(lia) Body) as(k & _ & _ & G & Mem) end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qz17ef.

Module Qz17f0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz400.
Theorem contract_digest_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 contract_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(contract_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.
End Qz17f0.

Module Qz17f1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Theorem contract_header_digest {F}(s t:state 64 F) buf payload h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_header_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(loc "payload")=Some(ValWord payload)) in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s)) z _ C Measure) as Data.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")payload) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z payload result C L Measure) as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
destruct(returning_sequence contract_header_call _ _ _ _ eq_refl Next) as(u & Store & Tail).
destruct(contract_header_store b u buf width Cb ltac:(apply bind_other;[discriminate|exact Buf]) ltac:(apply bind_same) Small BufRoom Store) as(G & Keep).
assert(Gu:globals u=globals s) by exact(eq_trans G (f_equal snd Data)).
pose proof(discard_call_locals _ _ _ _ Store) as Loc.
apply(contract_digest_allocation u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) Cb).
- unfold heap_ptr_at;rewrite Gu;exact Hp.
- exact Fit.
- unfold keccak_scratch_layout;rewrite Gu;exact Layout.
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(frame_below frame buf (memory b) (memory u) Keep Low).
change(holds frame(memory z));rewrite (f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End Qz17f1.

Module Qz17f2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qza5 Qz17f1 Qz3b5 Qz3b1.
Definition contract_word_call:=width_call(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition contract_payload:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)]) contract_header_binding.
Definition contract_nonce_suffix:=Seq contract_word_call(Seq cursor_advance contract_payload).
Definition contract_address_bytes:=match find_binding(strlit "w")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:contract_address_bytes=DecCall(strlit "w")One(strlit "rlp_encode_bytes")
[loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance contract_nonce_suffix).
Proof. reflexivity. Qed.
Theorem contract_nonce_digest {F}(s t:state 64 F) p buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_nonce_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(returning_sequence contract_word_call _ _ _ _ eq_refl Run) as(v & Call & Rest).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Rest) as(u & Advance & Pay).
assert(Emit:evaluate(emit_word(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq contract_word_call cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(word_emission_range s u p (loc "nonce") C P Pr Emit) as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay) as(val & last & Sub & Tail & ->).
destruct(op_returns_word _ _ _ _ Sub) as(payload & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit) C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
apply(contract_header_digest b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(heap_ptr_at u h);unfold heap_ptr_at;rewrite G;exact Hp.
- change(keccak_scratch_layout u st pad frontier);unfold keccak_scratch_layout;rewrite G;exact Layout.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "buf") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply bind_same.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "out") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Out.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "mark") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(frame_below frame buf (memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qz17f2.

Module Qz17f3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Theorem contract_bytes_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")(buf+n2w 9)%w ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_address_bytes,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w) in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(loc "addr")) as[arg|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9) by(unfold p;apply frame_slot_offset;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) result C D Nn ltac:(vm_compute;discriminate) ltac:(lia) Encode) as(k & Bound & -> & G & Writes).
change(1<=k<=21) in Bound.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Next) as(u & Advance & Tail).
destruct(advance_by_width s z u p k P Advance) as(NextP & Gu & Mu).
assert(Glob:globals u=globals s) by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
apply(contract_nonce_digest u last (p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Glob;exact Hp.
- unfold keccak_scratch_layout;rewrite Glob;exact Layout.
- unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Buf].
- unfold has_word;rewrite(framed_sound (strlit "out") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite(framed_sound (strlit "mark") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Mark].
- rewrite Mu;apply(frame_below frame buf (memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qz17f3.

Module Qz17f4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qzdb2 Qz5d1.
Import Qzdb4 Qzdb6 Qzdb3 Qzdb7 Qz679 Qz66d Qz66e Qz5d0.
Import Qzdb8 Qz39b Qzdbf Qzdbc Qz538.
Import Qz2ff Qz19a.
Import Qz1b Qz19f Qz29f Qzdc5.
Import Qz17ea Qz17ec Qz17eb Qzdc7.
Import Qz7 Qz6a3 Qz3fa Qz3fc Qz748 Qz305.
Import Qz17ed Qz5ff Qz17ee Qz3b6 Qz3a9 Qz51.
Import Qz3ae Qz17ef Qz17f0 Qz400.
Import Qz17f1 Qz3b5 Qz3b1.
Import Qz17f2 Qz3b0.
Import Qz17f3 Qz401.
Theorem contract_address_preserves_journals {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 64) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next) as(v & end_ & V & Tail & ->).
assert(Buf:has_word b(strlit "buf")hp) by apply bind_same.
change(eval b(increment(strlit "buf")(n2w 9))=Some v) in V;rewrite(increment_eval _ _ _ _ Buf) in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a) in * end.
apply(contract_bytes_digest u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals u) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals u) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_other;[discriminate|exact Buf].
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold u,b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016) in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u) with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qz17f4.

Module Qz17f5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.
Import Qz465.

Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.
Import Qz17e8 Qz17e9 Qz17dd Qz17de Qz1741 Qz17e7 Qz100d Qz93e Qz634 Qz5da Qz5db Qz5d9 Qz5f9 Qz2f4 Qz248 Qz70 Qz19f Qz4b Qz63 Qz2f9 Qze6d Qz73d Qz461 Qz4b2 Qz466 Qz2f5 Qz1097 Qz149d Qz39b Qz3fa Qz3fc Qz6a2 Qz400 Qz17f4 Qz14f Qza4 Qz436 Qz7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Writer calls into fresh buffers of the ordinary prefix: memcpy into al_keys, keccak256 into txh and
   compute_contract_address into ct. *)
Definition exp_base(e:exp 64):option varname:=match e with
|Var Local x=>Some x |Op asm.Add(Var Local x::_)=>Some x |_=>None end.
Definition dest_base(f:funname)(args:list(exp 64)):option varname:=
if bool_decide(f=strlit "memcpy") then match args with d::_=>exp_base d|_=>None end
else if bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address") then
match args with [_;_;d]=>exp_base d|_=>None end else None.
Definition call_names:=map strlit ["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match dest_base f args with
|Some x=>negb(memb x call_names) || memb x env |None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fw env a && fw(keep_in a env)b
|If _ a b=>fw env a && fw env b
|While _ b=>fw(keep_in b env)b
|Dec y _ _ b=>fw(drop y env)b
|DecCall y _ f args b=>dest_ok env f args && fw(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o f args=>dest_ok env f args && match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end
|_=>true end.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>match dest_base f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p || match p with
|Seq a b|If _ a b=>has_call_mark a || has_call_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_call_mark b |_=>false end.
Definition call_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition call_clean f:=negb(memb f call_callers).
Example call_clean_marks:forallb(excluded_entry call_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(excluded_entry no_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition fresh_writers:=map strlit ["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l)) end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::fresh_writers).
Definition writer_member f:=memb f writer_family.
Example writer_family_closed:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))writer_member)(functions guestAst)=true /\
forallb writer_member fresh_writers=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition writer_keys_ok(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qz2f5.entry_ok k allow)(functions guestAst) &&
keeps_key k allow b)keys.
Definition hash_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"memcpy";"keccak256"]).
Definition hash_member f:=memb f hash_family.
Example memcpy_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:writer_keys_ok writer_member decoder_catalog_globals(function_body guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition sponge_allow f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qz2f5.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

(* Call-level frames. *)
Lemma writer_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f fresh_writers ->Qz7e.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Lemma memcpy_keep {F}(u z:state 64 F)args b ls rt r low:code u=guest_table ->
Qz7e.entry_call u(strlit "memcpy")args b ls rt ->
(forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
low<=w2n dv /\w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo & Room & Fit).
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(copied_range en z dv(w2n nv)r ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.

Lemma keccak_keep {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=guest_table ->
Qz7e.entry_call u(strlit "keccak256")args b ls rt ->
FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
(forall a,R a ->w2n st+200<=w2n a /\w2n pad+136<=w2n a) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+32<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
assert(Perm:hash_permissions frame st pad ov).
{ unfold hash_permissions,overlaps_bytes;cbn[cells frame sender_snapshot].
split;[|split];intros a Ra(Hi & Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(word_keccak256_preserves_frame en z st pad ov(w2n nv)r Cu Kst Kpd
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)
(w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.

Lemma contract_keep {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=guest_table ->
Qz7e.entry_call u(strlit "compute_contract_address")args b ls rt ->
keccak_scratch_layout u st pad sponge_frontier ->heap_ptr_at u hp ->w2n hp<=w2n heap_limit ->
(forall a,R a ->w2n sponge_frontier<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+20<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\heap_ptr_at z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>
destruct(contract_address_preserves_journals en z hp ov st pad sponge_frontier r frame Cu Hp Fit Layout
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low
ltac:(intros a Ra(Hi & Lo);pose proof(Out a Ra);unfold overlaps_bytes in *;lia)(fun a _=>eq_refl)Run)as(Kept & Hz) end.
exact(conj Kept Hz).
Qed.

(* The dataflow fw: fr's tracking, plus at each call into a fresh writer the destination base is a tracked local. *)
Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma writer_step env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fw];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem writer_sound env q(u:state 64 F):fw env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(writer_step env' p s q u R A' O' L).
Qed.
End WriterTracker.

Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).
Definition memcpy_shape(args:list(exp 64)):=match args with d::_=>match exp_base d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with [_;_;Var Local x]=>memb x call_names|_=>false end.
Definition site_shape(q:prog 64):=match q with
|panLang.Call _ f args|DecCall _ _ f args _=>
(negb(bool_decide(f=strlit "memcpy")) || memcpy_shape args) &&
(negb(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address")) || out_shape args)
|_=>true end.







Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).

Lemma frozen_step_reads u t:frozen_core bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) ->(forall a,R a ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core bo arr pl rows n bs cells m h0 t.
Proof.
intros(_ & _ & _ & Reads & Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.

Lemma writer_keys(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=guest_table ->writer_keys_ok allow keys(function_body g)=true ->
evaluate(function_body g,set_locals ls(dec_clock u))=(r,t) ->
forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.

Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

(* The sponge globals at every state reached from the cut body are those of m. *)
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* The memcpy destinations into al_keys: the access-list index premise, kept explicit. *)
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma writer_site_shape q f args:site_shape q=true ->calls_here q f args ->
(f=strlit "memcpy" ->memcpy_shape args=true) /\
(f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[site_shape]in A;apply Bool.andb_true_iff in A as(A1 & A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.



Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma out_dest(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->
extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as <-;cbn in N2;injection N2 as ->;reflexivity.
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.



End FrozenWriters.

(* ordinary_request_prefix with the fresh-buffer writers (memcpy into al_keys, keccak256 into txh,
   compute_contract_address into ct) also discharged. *)
End Qz17f5.

Module Qz17f6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz191 Qz2c8 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qzfe5.
Import Qzfe7 Qz172.
Import Qz1092.
Import Qz1093 Qz1565 Qz248 Qz19b Qzbe8 Qz34f Qz320 Qzb19 Qz1091 Qz5f2 Qz196 Qzfe2 Qz2f4.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition encoded_store_mark (high:bool)(q:prog 64):=match high,q with
| false,Store _ (RField 0 (Var Local k))
| true,Store _ (RField 1 (Var Local k))=>bool_decide(k=strlit "enc")
| _,_=>false end.
End Qz17f6.

Module Qz17f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.
Definition misses_block_instances {F}(s:state 64 F) hp bs pl rows n bo arr dst:=
forall log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->forall b len,instance_segments q b len ->~contained_word b len dst.
End Qz17f7.

Module Qz17f8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz434 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d Qz43c.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz62f Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.


Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.
Import Qz17e8 Qz17e9 Qz17f5 Qz17dd Qz17de Qz1741 Qz17e7 Qz1569 Qz248 Qz191 Qz17dc Qz464 Qz466 Qz4b2 Qz465 Qz460 Qz461 Qz400 Qz436 Qz31c Qz1740.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The ordinary prefix split at `var aa = htab_new(20,64)`: the frozen spine runs over the body cut at that binding,
   and the warming tail from the binding to invoke_message is a separate obligation. *)
Definition aa_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")|_=>false end.
Definition mark_aa p:=process_message_binding p || aa_binding p.
Local Abbreviation full:=(transaction_after_fresh false).
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example body_aa_cut:body_aa=before_mark mark_aa body.
Proof. vm_compute;reflexivity. Qed.











(* path_preserves for a cut body under any mark that only looks at the head of a node. *)
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem cut_path_preserves_head u p s:caller_path mark target u p s ->
reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.

(* A caller path to invoke_message either avoids the aa binding or passes through it. *)



(* Reaching a node of the aa-cut body reaches a node of the invoke-cut body. *)
Lemma reached_aa_image {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u /\cut_image mark_aa src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark mark_aa body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site & Path & Rel);destruct(cut_child _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma reached_aa_store {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(reached_aa_image m _ u R)as(src & Path & [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(mark_aa _);try discriminate E;injection E as -> ->;exact Path.
Qed.









Lemma split_reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.

(* ordinary_request_prefix from the frozen obligations of the aa-cut spine and the warming tail. *)



(* The prefix obligations discharged with the frozen site lemmas; the warming tail stays explicit. *)
End Qz17f8.

Module Qz17f9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz2c8 Qz248 Qz630.
Import extra.
Import Qz51 Qz45b Qz45f Qz460.
Import Qze6 Qz3e.
Import Qz461.
Import Qz1740 Qz1741.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
Import Qza15.
Import Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz7 Qz7f.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz31f Qz316.
Import Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194.
Import Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzbd1 Qzbd4.
Import Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz511.
Import Qzcd0.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce5.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze68 Qze69 Qze6b Qze6c Qze70 Qz4d1.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qzd86 Qz4ce.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8e Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qzd8a.
Import Qzec6.
Import Qz114a Qz1744 Qz1197 Qz113c.
Import Qz1149 Qz1146 Qz1147 Qzedb Qz6db Qz4ac.
Import Qz1743.
Import Qz158a.
Import Qzec7.
Import Qz1745.
Import Qz121a Qzef9.
Import Qz1746 Qz11a8.
Import Qz1747.
Import Qze5 Qz334.
Import Qze78.

Import Qzdd5 Qze7f.

Import Qzec9 Qzeca Qzec8 Qz322 Qzaf0 Qzd8e Qzed1.
Import Qzf09.
Import Qzf40 Qz1748 Qzf00 Qz2b2 Qz2f0.
Import Qz1749 Qz11ab.
Import Qz174a Qzfad.
Import Qz174b.
Import option.
Import Qzc Qz10 Qz11 Qz25a.
Import Qz39b Qz2b7 Qz2b8.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz4d6 Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773 Qzd67 Qz161.
Import Qz1774.
Import Qz100d Qz4d Qz469 Qzd89 Qz12cf Qz4c.
Import asm.
Import list.
Import alist.
Import Qzc31 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qzf66 Qz25b.
Import Qz1779 Qz9fa.
Import Qze1d Qze55 Qze58 Qz15f0 Qz17c2 Qz17c3.
Import Qz17c4 Qz17c5 Qz17c9.

Import Qz17ca.
Import Qz1137.
Import Qz743 Qz9c1.
Import Qz1138.
Import Qz1130.
Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz2c9.
Import Qz4ba.
Import Qz2cd Qz64 Qz4d2 Qza6 Qz4d4 Qz4bb Qza4 Qz2c7.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz70 Qz399 Qz3a8 Qz3a7.
Import Qz4dc.
Import Qz4eb.
Import Qzb00.
Import Qzb01 Qz682 Qz63c.
Import Qzb02.

Import Qz13b2 Qz869 Qz865.
Import Qz17cb.

Import Qz3c Qz60 Qz49 Qz6f Qz29f Qza5.
Import Qz3a3.
Import Qz3a4 Qz2f7.
Import Qz4cc.
Import Qz4cd Qz52.
Import Qz321 Qzca.
Import Qz4cf Qz131.
Import Qz6d6.
Import Qz73e Qz9d5 Qz9d6 Qz2ec Qz4b7 Qz6d7 Qz2ee.
Import Qz2b4.
Import Qz843 Qzdc8 Qzd91.
Import Qzdf6.
Import Qz153.
Import Qz1c8 Qz2b5.
Import Qzf51 Qze8b.

Import Qz19a.
Import Qz17cc.
Import Qzd87.
Import Qz58 Qz8f.
Import Qz14d Qz7d Qzce.
Import Qz4db.
Import Qz9ba Qz9bc.
Import Qz9c7 Qz9ce Qz73d.
Import Qze76 Qz9c2 Qzdd0 Qzdd1.
Import Qzafd Qz9d2.
Import Qzdcf.
Import Qzf0a Qz9d4.

Import Qzce7.
Import Qz9ee Qzcdf.
Import Qzae8 Qzcee.
Import Qz9d3.
Import Qzcf2 Qzcef.
Import Qz17cd Qzd04 Qzd0b Qz17ce Qz17cf Qz17d0 Qzcfe.
Import Qzca7 Qz5eb.
Import Qzcea Qzce9 Qz5d6 Qzc97.
Import Qzcec Qz9e3 Qz890 Qzaea.
Import Qzd06.
Import Qz17d1.
Import Qz17d2.
Import Qze8c.
Import Qz514 Qz1b Qza1.
Import Qz6d3 Qz6d5 Qz6d4.
Import Qz638 Qz5d5 Qz63b.
Import Qz4cb.
Import ffi.
Import Qz34b.
Import Qzd88 Qze72.
Import Qze73.
Import Qz88a Qz998 Qz999.
Import Qz67a.
Import Qzae4.
Import Qzae5.
Import Qzae7.
Import Qz9b8 Qz974.
Import Qzaec Qz9c6.
Import Qzafe Qzaff Qz752.
Import Qz510 Qz79c Qz19f Qzaeb.
Import Qz4c1 Qz5d1.
Import Qzb05.
Import Qzcf0 Qzcde.
Import Qze6a.
Import Qz8d2.
Import Qz94 Qz4a Qz2f9 Qz356 Qz72.

Import Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b.
Import Qz387.
Import Qz3b6.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz31 Qz3bb Qz3ae Qz33d.
Import Qz3bc Qz75.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz432.
Import Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz43d.
Import Qz31b Qz31d Qz31e.
Import Qz5d4 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2.
Import Qz5e3 Qz5e5.

Import Qz50e Qz1ad Qz3ac.
Import Qz50f Qz1b1 Qz71 Qz97.
Import Qz1af Qz1b3 Qz3a2.
Import Qz512 Qz513 Qz3fb.
Import Qz515.

Import Qzcff.
Import Qzce2.
Import Qzd00.
Import Qz15d Qz5f7.
Import Qz63a.

Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz525.
Import Qz5c6 Qz562.
Import Qz656 Qz657.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d.
Import Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e.


Import Qz992.
Import Qzd61.
Import Qz17d4 Qz17d3.
Import Qzd69.
Import Qzde6 Qzd0d Qzd19 Qzd18.
Import Qzcdd Qzce0.
Import Qzce1.

Import Qz17d5.
Import Qz17d6.

Import Qzd6c Qzf17 Qz9dc Qz97e.
Import Qzc95.
Import Qz17d7.
Import Qz1433 Qz1442 Qz1441 Qz13e7.

Import Qz14be Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzc88 Qzc93 Qz942 Qzd01 Qz9f2 Qzcf6.
Import Qz14f3 Qzd59 Qz14ef.
Import Qz14a5.
Import Qz17d8.

Import Qz99f.
Import Qz1444 Qzefa.
Import Qz17da.
Import Qz465.
Import Qz466.
Import Qz315.
Import Qz323 Qz324.
Import Qz325.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349.
Import Qz2e.
Import Qz353.
Import Qz354 Qz2b9.
Import Qz355 Qz449.
Import Qz34d.
Import Qz44a Qz151 Qz150 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f.
Import Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz1bf.

Import Qz90 Qz352.
Import Qz45c.
Import Qz45d Qz45e.

Import Qz3b1 Qz3b5 Qza17 Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c.
Import Qzd4c Qzb24 Qzcf4 Qz9f3.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf3 Qzd53.
Import Qz9f6.
Import Qz17f8 Qz17e8 Qz17e9 Qz17f5 Qz17dd Qz17de Qz1741 Qz17e7 Qz1569 Qz248 Qz191 Qz17dc Qz461 Qz400 Qz436 Qz6af Qz681 Qz9f7 Qz164c Qz62f Qz5f Qz31c Qz431 Qz1d Qz441 Qz43a Qz60f Qz43c Qz5f2 Qz434.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The warming tail of the ordinary prefix: the aa constructor at the concrete binding. *)
Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=
if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma caller_path_first {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];
destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(transaction_after_fresh false).
Definition aa_node:=Eval vm_compute in match first_mark mark_aa(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition aa_cont:=match aa_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.


Example aa_node_shape:aa_node=DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 32)aa_cont.
Proof. vm_compute;reflexivity. Qed.

Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).



End Constructor.

(* TAIL of ordinary_prefix_split_writers from the level-2 obligation after the aa constructor. *)
Lemma reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.



Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
(* ordinary_request_prefix with the aa constructor discharged: the tail obligation starts after the binding,
   with the table address fixed and the table freshly created. *)
End Qz17f9.

Module Qz17fa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Import Qz5df Qz40a Qz3d.
Import Qz73b Qz5e0 Qz5d1.


Import Qz73c Qz2ff.
Import Qz73d Qz744.
Import Qz749 Qz748 Qz39b Qz400 Qz3fa Qz3fc Qz401 Qz74a Qz180.
Import Qz74b Qz7 Qz1b Qz73f Qze6.
Import Qz74c Qz436.
Import Qz19 Qz15f Qz46 Qz1 Qz60.
Import asm.
Import Qz74d Qz6aa Qz3c Qz305 Qz745.
Import Qz74e Qz74f Qz100d Qz465 Qz101a Qz100e Qz1017 Qz46b Qz1738 Qz17f5 Qz17e9 Qz1569 Qz17f6 Qz17f7 Qzfe2 Qz3e Qz159.
Lemma inner_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_copy_body,s)=(None,t) ->key_area initial keys t.
Proof.
intros (M & Keys & (k & K & R) & W) Run.
destruct(key_copy_iteration s t keys k M Keys K R Run) as(Kv & Room & Keep).
split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;rewrite(Qz3e.framed_sound (strlit "al_keys") key_copy_body eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma outer_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_outer_body,s)=(None,t) ->key_area initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))),u)=(None,v)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(x & a & X & A & ->).
destruct(normal_decl _ _ _ _ _ _ A) as(y & b & Y & B & ->).
destruct(normal_decl _ _ _ _ _ _ B) as(z & c & Z & C & ->).
destruct(seq_done _ _ _ _ C) as(d & Loop & Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:key_area initial keys st) by(apply(key_area_locals initial u _ keys Area (proj1 Area));unfold set_var,set_locals;cbn [locals];rewrite ?FLOOKUP_UPDATE;reflexivity) end.
pose proof(inner_keys_safe initial _ d keys E Loop) as Mid.
destruct(assignment_state _ _ _ _ Next) as(w & V & ->).
apply(key_area_locals initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.

Definition copy_site(high:bool):prog 64:=if high then copy_call key_payload_expr(snd key_copy_sources)(panLang.Const(n2w 32))
else copy_call key_address_expr(fst key_copy_sources)(panLang.Const(n2w 20)).
Definition key_copy_leaf(p:prog 64):=match p with
|panLang.Call _ f (a::_)=>bool_decide(f=strlit "memcpy") && match exp_base a with
|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma copy_leaf_in {F} p(s u:state 64 F)high:
lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites key_copy_leaf p).
Proof. intro P;apply(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma copy_inner_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_inner_guard key_copy_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_inner_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_copy_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(inner_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_copy_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (Mx & Ks & (k & K & Room) & _) & _ & _ & Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Left|(mid & Put & Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(z & v & Edge & _)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad & _)|[Second|(z & E & Rest)]];[destruct high;discriminate Bad| |].
+ destruct(lreach_first _ _ _ _ Second)as[(_ & ->)|(z & v & Edge & _)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(discard_call_locals _ _ _ _ Put)).
exists k;unfold has_word;rewrite Loc;auto.
+ pose proof(copy_leaf_in _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Lemma copy_outer_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_outer_guard key_outer_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_outer_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_outer_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(outer_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_outer_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & Ax & _ & _ & Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(acc & _ & D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad & _)|(ns & _ & D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad & _)|(j & _ & D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad & _)|[Loop|(z & _ & Inc)]];[destruct high;discriminate Bad| |].
- eapply(copy_inner_site initial _ u keys high);[|exact Loop].
apply(key_area_locals initial x _ keys Ax (proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Import Qz1565 Qz19b Qz17f8 Qz17dd Qz1741 Qz1d Qz14f7 Qz173e Qz634 Qz162 Qz10c6 Qzc7e Qz17f9 Qz461.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition cut_key_tail:=before_mark process_message_binding key_allocation_tail.
Definition cut_key_fields:=before_mark process_message_binding fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Definition memcpy_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example ordinary_copy_sites:filter memcpy_site sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then
[key_payload_expr;snd key_copy_sources;panLang.Const(n2w 32)] else
[key_address_expr;fst key_copy_sources;panLang.Const(n2w 20)].
Lemma copy_bounds_from_cursor {F}(s:state 64 F)keys k high vs dv nv:
has_word s(strlit "al_keys")keys ->has_word s(strlit "k")(n2w k) ->key_cursor_room keys k ->
extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,copy_args high=d::rest ->exp_base d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold key_cursor_room in Room;change heapEnd with 33806089704 in Room.
set(base:=indexed_word keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s key_address_expr=Some(ValWord base))by(exact(indexed_eval s _ _ _ _ _ Keys K)).
assert(E:eval s key_payload_expr=Some(ValWord(base+n2w 20)%w)).
{ unfold key_payload_expr;cbn [eval extra.OPT_MMAP];unfold has_word in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)eqn:Src end;
cbn[eval];intros V A N;try discriminate V;injection V as <-;cbn[nth_error]in A,N;injection A as <-;injection N as <-.
all: split;[intros d rest x ak [= <- <-] [= <-] Ak;unfold has_word in Keys;rewrite Keys in Ak;injection Ak as <-;lia|
change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q sites_aa ->calls_here q(strlit "memcpy")args ->
memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qz17fa.

Module Qz17fb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1c7 Qz3a6 Qz4be Qz4bf.
Import Qzc7a Qzc7f Qzc79 Qzc7c Qz14f6 Qz1a3 Qzf Qz46c Qz9ff Qz50 Qz31c.
Theorem decoder_before_dispatch_frame {F}(start u:state 64 F):mapped start ->reached Qz1d.entry_call start tx_call u ->
exists iter ls rv last,reached Qz1d.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz7e.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
state_frame u=state_frame last /\clock u=clock last.
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.

Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached Qz1d.entry_call start tx_decoder_body u ->
evaluate(tx_decoder_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->
evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma prior_iteration_invariant init head j:
mapped start ->reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->
earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(prefix_loop_path _ _ _ Hist)as Loop.
assert(At:reached Qz1d.entry_call start tx_loop prior)
by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(transaction_iteration_invariant I Frame start lower Decode Body (dec_clock prior) s M Iter H0 Cut).
apply(Frame prior (dec_clock prior) eq_refl);apply (IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem reached_transaction_entry_invariant en:
mapped start ->reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(reached_transaction_caller_edge start en M Root)as(u & Site & Called & _).
assert(Fen:state_frame en=state_frame u)by(inversion Called;subst;reflexivity).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Called))as Tcall.
destruct(decoder_before_dispatch_frame start u M Site)as(iter & ls & rv & last & At & To & Enter & Run & Fu & Cu).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(prior_iteration_invariant init head j M R Hist T (Seed init R))as Ih.
assert(Rd:reached Qz1d.entry_call start tx_decoder_body(set_locals ls(dec_clock(dec_clock head))))
by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head (set_locals ls(dec_clock(dec_clock head))) eq_refl Ih))as Iz.
exact(Frame last en (eq_trans Fen Fu) Iz).
Qed.
End Prefix.
End Qz17fb.

Module Qz17fc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Lemma ordinary_mark_layout_extend {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra (regions:word 64->N->Prop) hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
(forall b len,regions b len ->extra b len \/
(88<=w2n b /\24<=len /\w2n hp<=w2n b /\w2n b+len<=w2n next)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions last.
Proof.
intros (G & Bounds & ExtraApart) Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in *.
destruct G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+ intros top H b len E;unfold heap_ptr_at in H;rewrite Stop in H;injection H as <-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+ intros top os fs H B T Gr' item I.
destruct(record_groups_agree last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_ & _ & Above & _)].
* exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
* pose proof(instance_span en hp item d size (proj1(proj1 Gr item I)) Seg).
unfold segment_apart;lia.
Qed.

Lemma ordinary_mark_layout_older {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(ordinary_mark_layout_extend en last bs pl rows n bo arr tx log buf extra extra hp next
L G H T Grow Dom Byte Old (fun _ _ R=>or_introl R)).
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
intros b len a E [L H];destruct(EF b len E)as(A & B).
specialize(Bounds hp (proj1 Dir) b len E);apply Keep;lia.
Qed.

Import Qz2f5 Qz3 Qz890 Qzaea Qz99a.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Lemma optional_nibble_stable:keeps_key nibble_key after_mpt_calls optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) _ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib.
Qed.
End Qz17fc.

Module Qz17fd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Example early_sender_exclusion:forallb(excluded_entry sender_alloc_origin early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_sender {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site sender_alloc_origin early_calls a=true ->sender_alloc_origin p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem sender_allocation_sponge {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
sender_alloc_origin p=true ->reached Qz1d.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_sender first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_sender sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_sender sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qz2f5.
Theorem sender_descendant_sponge {F}(start alloc u:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start sender_allocation alloc ->
reached sender_allocation alloc p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B At Path;destruct(sender_allocation_sponge start alloc sender_allocation M B eq_refl At)as(S & P & Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys)as(Cs & Cp).
unfold keccak_scratch_layout;rewrite(proj2(reached_keeps_key _ _ Cs _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_st") after_keccak_init sender_allocation=true) Path)),
(proj2(reached_keeps_key _ _ Cp _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_pad") after_keccak_init sender_allocation=true) Path));auto.
Qed.

Theorem sender_body_sponge {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start sender_body u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Site;destruct(recover_route _ _ _ _ start u recovery_sender_route (proj1 M) Site)as(s & At & p & z & [= <-] & Edge & _ & <-).
exact(sender_descendant_sponge start s z sender_body M B At (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)).
Qed.
End Qz17fd.

Module Qz17fe.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.
Import Qz3ff Qz1ad Qz3b2 Qz387 Qz131 Qza6 Qz1a3.
Import Qz1014 Qz436 Qz1c8 Qz19b Qz46 Qza8 Qza3 Qz6.
Definition recover_public_call:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";
Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition derive_address_call:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq address_release(panLang.Return(panLang.Const(n2w 0))).
Definition recovery_tag:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma public_call_keeps_scratch {F} (s t:state 64 F) st pad frontier:
code s=guest_table ->keccak_scratch_layout s st pad frontier ->
evaluate(recover_public_call,s)=(None,t) ->keccak_scratch_layout t st pad frontier.
Proof.
intros C (S & P & Bound) E;destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys) as (Cs & Cp).
unfold keccak_scratch_layout;rewrite(run_keeps_key _ _ Cs (recover_public_call,s) C eq_refl _ _ E),
(run_keeps_key _ _ Cp (recover_public_call,s) C eq_refl _ _ E);auto.
Qed.
Import Qzc43 Qz9b4.
Theorem recovery_preserves_reached_frame {F} (s t:state 64 F) tx cid hp sender st pad frontier ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender ->
(forall (entry last:state 64 F) value,reached recovery_routine s public_key_routine entry ->code entry=guest_table ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 72))) ->
keccak_scratch_layout entry st pad frontier ->evaluate(public_key_routine,entry)=(Some(panSem.Return value),last) ->
holds frame(memory entry) ->holds frame(memory last)) ->
evaluate(recovery_routine,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(marked_scope_path s t (strlit "pk") 72 tagged_public_key hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & AtTag & Tail & Cu & Mark & Pk & Mu & Gu & Space & Cap & Names & Gt & Mt & _).
destruct(seq_return_after recovery_tag recovery_after_tag u last ret (fun a b v R=>byte_assign_exit recovery_tag eq_refl a b _ R) Tail)
as (v & Tag & Calls).
destruct(byte_write_range (local_arg "pk") _ u v hp (w2n hp) 1 Pk ltac:(lia) Tag) as (Lv & Gv & W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame (memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag) Cu).
assert(Lay:keccak_scratch_layout v st pad frontier).
{ destruct Layout as (St & Pad & Rest);unfold keccak_scratch_layout;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=heap_next hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence recover_public_call (Seq derive_address_call release_return) v last ret eq_refl Calls) as (z & Pub & Suffix).
pose proof(public_call_keeps_scratch v z _ _ _ Cv Lay Pub) as Lz.
pose proof(discard_call_locals _ _ _ _ Pub) as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub) Cv) as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(ordinary_call_exit _ _ _ _ _ Pub Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Rcall:reached recovery_routine s recover_public_call v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached recovery_routine s pc (set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(returned_discard_has_clock _ _ _ _ Pub)]]]. }
assert(Tv:has_word v(strlit "tx")tx) by (unfold has_word;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:has_word v(strlit "chain_id")cid) by (unfold has_word;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:has_word v(strlit "pk")hp) by (unfold has_word;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs) in A.
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Tv,Iv,(increment_eval _ _ _ _ Pv) in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(public_key_routine,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
split;[exact(public_key_restores_heap entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as (Hz & Oz).
destruct(returning_sequence derive_address_call release_return z last ret eq_refl Suffix) as (y & Address & Final).
pose proof(discard_call_locals _ _ _ _ Address) as La.
assert(Oy:holds frame(memory y)).
{ destruct(ordinary_call_exit _ _ _ _ _ Address Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Pz:has_word z(strlit "pk")hp) by (unfold has_word;rewrite Lpub,Lv;exact Pk).
assert(Outz:has_word z(strlit "out20")sender) by (unfold has_word;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Pz,Outz in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(function_body guestFn_sender_address_from_public_key,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
refine(sender_address_preserves_allocated_frame entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia) Run frame Above _ _ Oz).
- unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K [_ Over];specialize(Below k K);lia. }
destruct(returning_sequence address_release _ y last ret eq_refl Final) as (end_ & Release & Ret).
assert(My:has_word y(strlit "mark")hp) by (unfold has_word;rewrite La,Lpub,Lv;exact Mark).
destruct(release_mark_call y end_ hp (eq_trans(evaluate_code_invariant _ _ _ _ Address) Cz) My Release) as (Ptr & Mem).
destruct(encoding_return end_ last (panLang.Const(n2w 0))(n2w 0) ret eq_refl Ret) as (-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qz17fe.

Module Qz17ff.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz7e Qz19d Qz659 Qz9de Qz3ff Qz19e Qz5f7.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz16c6 Qz16c9 Qz3ae Qzbe7 Qz5f Qz17 Qz2ff Qz6a2 Qz3fc Qz400 Qz7 Qz3fa Qz39b Qzca5 Qz1 Qz1a3.
Definition recovery_encoder_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en encoding_program u ->
exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp /\w2n a+8<=w2n hp.
Definition recovery_hash_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en hash_body u ->
exists st pad frontier out n,keccak_scratch_layout u st pad frontier /\w2n frontier<=w2n a /\
has_word u(strlit "out")out /\has_word u(strlit "n")n /\w2n a+8<=w2n out /\w2n out+32<=dimword 64.
Definition recovery_curve_regions {F}(en:state 64 F) (a:word64) :=
forall u t rv,reached public_key_routine en curve_recovery u ->evaluate(curve_recovery,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.


Theorem public_recovery_regions_word {F}(en z:state 64 F) a rv:
mapped en ->recovery_encoder_regions en a ->recovery_hash_regions en a ->recovery_curve_regions en a ->
evaluate(public_key_routine,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(public_recovery_word en z a rv (proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold recovery_word_writer in Ok;apply existsb_exists in Ok as(nm & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look (function_body guestFn_tx_encode_generic);destruct(Enc _ At)as(hp & fp & sp & Ar & Ord & Low).
destruct(generic_encoding_frame u t hp fp sp v Mu Ar Ord Body)as(next & _ & _ & _ & Frame);exact(Frame a Low).
- lookup_merge_table_body Look (function_body guestFn_keccak256);destruct(Hash _ At)as(st & pad & frontier & out & n & (St & Pad & Ast & Apad & Bs & Bp) & Low & Out & Len & Disj & Fit).
rewrite <-(n2w_w2n n) in Len.
apply(word_keccak256_preserves_frame u t st pad out (w2n n) v (proj1 Mu) St Pad Out Len (w2n_lt n)
Ast Apad ltac:(pose proof(w2n_lt a);lia) ltac:(pose proof(w2n_lt a);lia) Fit Body (word_points_to a(memory u a))).
+ unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
+ reflexivity.
- lookup_merge_table_body Look (function_body guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qz17ff.
