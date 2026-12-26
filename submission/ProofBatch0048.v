From Candidate Require Import ProofBatch0043 ProofBatch0012 ProofBatch0000 ProofBatch0003 ProofBatch0036 ProofBatch0035 ProofBatch0002 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0027 ProofBatch0044 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0033 ProofBatch0032 ProofBatch0028 ProofBatch0031 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0045 ProofBatch0041 ProofBatch0021 ProofBatch0020 ProofBatch0037 ProofBatch0047 ProofBatch0046 ProofBatch0009 ProofBatch0011 ProofBatch0008 ProofBatch0014 ProofBatch0018 ProofBatch0007 ProofBatch0034 ProofBatch0038 ProofBatch0017 ProofBatch0042 ProofBatch0022 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module Qza80.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz12 Qzdb Qz427 Qz2.
Lemma collapse_child_reads {F}(s:state 64 F) h hp live kinds node j val ck:
mapped s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
eval s(panLang.Load One in_child_slot)=Some val ->
eval(set_var(strlit "child")val s)(panLang.Load One(increment(strlit "child")(n2w 0)))=Some ck ->
exists child,val=ValWord child /\live child /\child<>n2w 0 /\
memory s(slot_address node j)=panSem.Word child /\ck=Val(memory s child) /\
theWord(memory s child)=trie_block_tag(kinds child).
Proof.
intros (_ & M) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) In K Node Idx Small Read Kind.
set(one:=set_var(strlit "child")val s) in *.
assert(V:FLOOKUP(locals one)(strlit "child")=Some val) by (unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval increment extra.OPT_MMAP] in Kind;rewrite V in Kind;destruct val as [[child] | | ];try discriminate Kind.
change (mem_load One (child+(n2w 0+n2w 0))%w (memaddrs one) (memory one) (structs one)=Some ck) in Kind;rewrite !(proj1 WORD_ADD_0) in Kind.
assert(A:eval s in_child_slot=Some(ValWord(node+n2w(32+j*8))%w)).
{ unfold in_child_slot,named;cbn [eval extra.OPT_MMAP];rewrite Node,Idx.
change(Some(ValWord(node+(n2w 32+((n2w j*n2w 8)+n2w 0)))%w)=Some(ValWord(node+n2w(32+j*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
pose proof(read_cell_word s in_child_slot _ child A Read) as Slot.
cbn [mem_load mem_load_f is_wf_shape] in Kind;destruct(classical_dec _) as [Dom|];[|discriminate Kind].
change(memaddrs s child)in Dom;rewrite M in Dom.
assert(Non:child<>n2w 0)by(intro E;subst child;destruct(ordinary_cell _ Dom)as[Bad _];change(sourceBase<=0)in Bad;unfold sourceBase in Bad;lia).
destruct(Graph node In)as(_ & Edges);rewrite K in Edges;specialize(Edges j Small).
change(live_child live(theWord(memory s(node+n2w(32+j*8))%w)))in Edges;rewrite Slot in Edges.
destruct Edges as[Bad|Member];[contradiction|].
change(Some(Val(memory s child))=Some ck)in Kind;injection Kind as <-.
exists child;split;[reflexivity|split;[exact Member|split;[exact Non|split;[exact Slot|split;[reflexivity|exact(proj1(Graph child Member))]]]]].
Qed.
End Qza80.

Module Qza81.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza80 Qz383 Qz35a Qza1.
Theorem collapse_selected_allocation {F}root(start s t:state 64 F)h hp live kinds node j ret:
mapped s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
reached root start collapse_one s ->evaluate(collapse_one,s)=(Some(panSem.Return ret),t) ->
exists child entry last,live child /\child<>n2w 0 /\kinds child<>hashed_block /\
entry=set_var(strlit "ck")(ValWord(trie_block_tag(kinds child)))(set_var(strlit "child")(ValWord child)s) /\
reached root start collapse_alloc entry /\evaluate(collapse_alloc,entry)=(Some(panSem.Return ret),last) /\
t=set_locals(locals t)last.
Proof.
intros M Pool In K N Id Small Site E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(val & u & Read & _ & At & R & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At R)as(ck & last & TagRead & _ & Hit & Body & ->).
destruct(collapse_child_reads s h hp live kinds node j val ck M Pool In K N Id Small Read TagRead)as(child & -> & Member & Non & Slot & -> & Tag).
set(one:=set_var(strlit "child")(ValWord child)s)in *.
set(entry:=set_var(strlit "ck")(Val(memory s child))one)in *.
pose proof(returning_mpt_guard_false _ _ _ entry last ret (proj1 M) Body)as G.
assert(V:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof G as Test;cbn[eval]in Test;rewrite V in Test.
destruct(memory s child)as[w]eqn:Cell.
change(w=trie_block_tag(kinds child))in Tag;subst w.
assert(NotHash:kinds child<>hashed_block)by(intro H;rewrite H in Test;discriminate Test).
assert(Reach:reached root start collapse_alloc entry).
{ eapply reached_child;[exact Hit|apply seq_right_run;rewrite (evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity]. }
exists child,entry,last;split;[exact Member|split;[exact Non|split;[exact NotHash|split;[unfold entry;try rewrite Cell;reflexivity|split;[exact Reach|split;[exact(after_mpt_guard _ _ _ entry last ret (proj1 M) Body)|reflexivity]]]]]].
Qed.
End Qza81.

Module Qza82.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz384.
Lemma binding_byte_prefix {F}k sh f args a b q root(start s t:state 64 F)ret:
reached root start(DecCall k sh f args(Seq(StoreByte a b)q))s ->
evaluate(DecCall k sh f args(Seq(StoreByte a b)q),s)=(Some(panSem.Return ret),t) ->
exists mid last,evaluate(DecCall k sh f args(StoreByte a b),s)=(None,leave_local s mid k) /\
reached root start q mid /\evaluate(q,mid)=(Some(panSem.Return ret),last) /\t=leave_local s last k /\
exists vs pc ls rt val z,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\evaluate(StoreByte a b,set_var k val(set_locals(locals s)z))=(None,mid).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E].
destruct(evaluate(Seq(StoreByte a b)q,_))as[r last]eqn:Body;injection E as -> <-.
destruct(after_byte_store _ _ _ _ _ _ Body)as(mid & Byte & Tail).
assert(Enter:entry_call s f args pc ls rt)by(exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Tick]]).
assert(Hit:reached root start q mid).
{ eapply reached_child;[eapply reached_child;[exact Site|apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T;eapply continuation_run;eassumption]|apply seq_right_run;exact Byte]. }
exists mid,last;split;[|split;[exact Hit|split;[exact Tail|split;[reflexivity|exists vs,pc,ls,rt,v,z;repeat first[assumption|split]]]]].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L,Tick,fix_clock_evaluate,Call,Sh,Byte;reflexivity.
Qed.
End Qza82.

Module Qza83.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import alignment.
Import Qza6f Qza4 Qz6bc Qz6be.
Lemma collapse_index_buffer {F}(s t:state 64 F)(h hp next:word 64)live kinds j:
has_word s(strlit "nib")hp ->has_word s(strlit "idx")(n2w j) ->j<16 ->
w2n h+16<=w2n hp ->aligned 3 hp ->w2n hp+8<=w2n next ->trie_blocks(w2n hp)live kinds ->
evaluate(StoreByte(named "nib")(named "idx"),s)=(None,t) ->
split_buffer t h next live kinds hp(n2w 1) /\locals t=locals s /\globals t=globals s /\
unchanged_around_bytes s t(w2n hp)8.
Proof.
intros N I Small Low Align Fit Blocks Run.
assert(Size:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(small_store s t (named "nib") (named "idx") hp (n2w j) N I Size Run)as(Byte & _).
split;[|exact(byte_write_range (named "nib") (named "idx") s t hp (w2n hp) 8 N ltac:(lia) Run)].
apply(newly_allocated_split_buffer t h hp next live kinds (n2w 1) Low Align Blocks).
split;[change(w2n hp+1<=w2n next);lia|].
intros i B;change(i<1)in B;assert(i=0)by lia;subst i;rewrite(proj1 WORD_ADD_0);exact Byte.
Qed.
End Qza83.

Module Qza84.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import alignment.
Import Qz2a5 Qza83 Qza6f Qza4 Qza6 Qz4b Qz93 Qz5f.
Definition collapse_byte_prefix:prog 64:=DecCall(strlit "nib")One(strlit "alloc")[Const(n2w 8)](StoreByte(named "nib")(named "idx")).
Theorem collapse_byte_prefix_frame {F}(s t:state 64 F)h hp fp sp live kinds hdr j:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_byte_prefix,s)=(None,t) ->
let next:=heap_next hp(n2w 8)in
split_path_pool t h next live kinds /\sponge_block_table t hdr /\split_buffer t h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low Id Small E.
pose proof Pool as(out & dst & sec & _ & _ & _ & Room & _ & _ & _ & _ & Blocks & _).
pose proof O as(_ & _ & _ & _ & _ & Align & _).
pose proof E as Run;destruct(normal_bind _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & mid & [= <-] & L & Alloc & Byte & ->).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp val C P O L Alloc)as(-> & Fit & Pz & Oz & Mem).
change(w2n hp+8<=w2n(heap_next hp(n2w 8)))in Fit.
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(N:has_word entry(strlit "nib")hp /\has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct N as(N & I).
destruct(collapse_index_buffer entry mid h hp(heap_next hp(n2w 8))live kinds j N I Small Room Align Fit Blocks Byte)as(Buf & _ & G & Around).
set(final:=leave_local s mid(strlit "nib"))in *.
assert(Gf:forall k,List.In k [strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->FLOOKUP(globals final)k=FLOOKUP(globals s)k).
{ intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s final _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp \/w2n hp+8<=w2n a ->memory final a=memory s a)by(intros a B;change(memory mid a=memory s a);rewrite(Around a B);change(memory z a=memory s a);rewrite Mem;reflexivity).
assert(Hp:FLOOKUP(globals final)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 8))))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 8))));rewrite G;exact(proj1 Pz)).
split;[apply(split_pool_fresh_bytes s final h hp (heap_next hp(n2w 8)) live kinds _ _ Pool Align ltac:(lia) Run Hp);[intros k [<-|[<-|[]]];apply Gf;cbn;tauto|intros;apply Keep;left;assumption]|].
split;[apply(sponge_block_table_frame s final hdr hdr Table(N.le_refl _));[apply Gf;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Keep;left;lia]|].
split;[exact Buf|split;intros a B;apply Keep;[right;destruct Oz as(_ & Cap & Fp & _);lia|left;exact B]].
Qed.
End Qza84.

Module Qza85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz887 Qz865 Qz869.
Import Qz37e.
Import Qz8a5.
Import Qz383.
Definition collapse_nibble_observer(p:prog 64):bool:=match p with
|DecCall k _ f _ (Seq (StoreByte _ _) _) => bool_decide(k=strlit "nib") && bool_decide(f=strlit "alloc")
|_=>false end.


Example collapse_nibble_excludes_writers:forallb(excluded_entry collapse_nibble_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example collapse_nibble_excludes_initializers:forallb(excluded_entry collapse_nibble_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem collapse_nibble_arenas {F}(s u:state 64 F) lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->saved_pair_words Qz1d.entry_call s lower ->
reached Qz1d.entry_call s collapse_alloc u ->lower<=clock u ->guest_arenas u.
Proof.
intros M B Early Saved At Bound.
apply(paired_source_arena collapse_nibble_observer s u collapse_alloc lower collapse_nibble_excludes_writers collapse_nibble_excludes_initializers);try assumption;try reflexivity.
Qed.
End Qza85.

Module Qza86.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza82 Qz383 Qza84 Qza4 Qza6 Qza85.
Definition collapse_node_choice:=match collapse_alloc with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Theorem installed_collapse_nibble {F}(start s t:state 64 F) h hp live kinds hdr j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_alloc s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->evaluate(collapse_alloc,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let next:=heap_next hp(n2w 8) in exists mid last,
reached Qz1d.entry_call start collapse_node_choice mid /\evaluate(collapse_node_choice,mid)=(Some(panSem.Return ret),last) /\
locals mid=(locals s |+ (strlit "nib",ValWord hp)) /\split_path_pool mid h next live kinds /\
sponge_block_table mid hdr /\split_buffer mid h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=leave_local s last(strlit "nib").
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(path_code _ _(proj1 M)_ _ Site)as C.
destruct(collapse_nibble_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp0 & fp & sp & Ptr & Ord).
pose proof Pool as(out & dst & sec & H & _);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as <-.
destruct(binding_byte_prefix _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid & last & Prefix & Hit & Tail & End & vs & pc & ls & rt & val & z & [= <-] & L & Alloc & Byte).
destruct(collapse_byte_prefix_frame s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P & T & B & High & Below).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp val C Ptr Ord L Alloc)as(-> & _).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:has_word entry(strlit "nib")hp)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia) Byte)as(Loc & _).
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below End)))) )]]].
Qed.
End Qza86.

Module Qza87.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz29f.
Import Qz92b Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz8f3 Qz36c Qz8f2 Qz383 Qz3ac.
Import Qz925 Qza40.
Import Qz92a.
Theorem returning_extension_constructor {F}(start s t:state 64 F) h hp live kinds hdr nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table N L Ch In Run.
destruct(split_extension_paths start s t h hp live kinds nib len child ret M B Site Pool Buf N L Ch In Run) as(R & P).
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl Site)as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s)by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(extension_fresh s t hp ret(path_code _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_ & Size & Limit & G & Mem).
split;[exact R|split;[exact P|split;[apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|]]].
intros addr Bound;apply Mem;right;change(w2n(heap_next hp(n2w 56))<=scratchStart)in Limit;lia.
Qed.
Theorem tail_returning_extension {F}(start s t:state 64 F) h hp live kinds hdr x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args call M B At Pool Buf Low Table Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
destruct(returning_extension_constructor start entry u h hp live kinds hdr nib len child ret M B Site Pool Buf Low Table N Len Ch Valid Run)as(R & P & T & Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End Qza87.

Module Qza88.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz385 Qza87 Qza86 Qz383.
Theorem collapse_node_selection {F}(start s t:state 64 F) h hp live kinds hdr nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start collapse_node_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib(n2w 1) ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_node_choice,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block /\ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a)) \/
(kinds child<>branch_block /\reached Qz1d.entry_call start collapse_concat s /\evaluate(collapse_concat,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in collapse_node_choice in change(reached Qz1d.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(ext:=call)in *;change q with collapse_concat in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
left;split;[exact Kind|eapply(tail_returning_extension start s u h hp live kinds hdr (named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|exact Low|exact T|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End Qza88.

Module Qza89.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz8f2 Qz385 Qz383 Qz345 Qza73 Qza87.
Definition collapse_cat_choice:=match collapse_concat with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition collapse_path_sum:exp 64:=Op asm.Add[Const(n2w 1);collapse_child_len].
Theorem collapse_cat_constructor {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start collapse_cat_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(n2w 1+bl)%w ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->path_block(kinds child) ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
has_word s(strlit "cat")cat ->eval s collapse_child_len=Some(ValWord bl) ->
evaluate(collapse_cat_choice,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s collapse_path_sum=Some(ValWord(n2w 1+bl)%w)).
{ unfold collapse_path_sum;cbn[eval];fold collapse_child_len;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in collapse_cat_choice in change(reached Qz1d.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(leaf:=call)in *;set(ext:=q)in * end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?v;?n],_)=_=>exact(tail_returning_leaf start s u h hp live kinds hdr x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Low Table Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(returning_tail_data s t _ _ ret E)as(vs & pc & ls & rt & u & Args & _).
change(extra.OPT_MMAP(eval s)[named "cat";collapse_path_sum;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;cbn[stored_edges]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>exact(tail_returning_extension start s t h hp live kinds hdr x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat Sum Read E)end.
Qed.
End Qza89.

Module Qza8a.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza71 Qza74 Qz37f Qz382 Qz172 Qz345 Qza75.
Import Qz383 Qza89.
Theorem collapse_concat_paths {F}(start s t:state 64 F) h hp live kinds hdr seg child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_concat s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg(n2w 1) ->
live child ->path_block(kinds child) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "nib")seg ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_concat,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s collapse_child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")(n2w 1) /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[trie_block_bytes]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "child")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en collapse_child_len=Some(ValWord bl)).
{ unfold collapse_child_len;cbn[eval];rewrite(increment_eval en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(collapse_cat_constructor start en last h(heap_next hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(V & Own & T & Final).
exists(heap_next hp(n2w 1+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End Qza8a.

Module Qza8b.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz2ff Qza81 Qza86 Qza88 Qza8a.
Theorem returning_single_child {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_one s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_one,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(collapse_selected_allocation _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At) Pool In Kind Node Id Small At E)as(child & en & last & Member & Non & NotHash & -> & Site & Run & End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(I:has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(installed_collapse_nibble start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)
as(mid & final & Choice & Tail & Loc & P & T & Buf & High & Below & Finish).
assert(Args:has_word mid(strlit "nib")hp /\has_word mid(strlit "child")child /\has_word mid(strlit "ck")(trie_block_tag(kinds child)))by(unfold has_word;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N & Ch & K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r,ret=ValWord r ->path_returned_root final h r ->sponge_block_table final hdr ->
(forall a,scratchStart<=w2n a ->memory final a=memory mid a) ->
exists root,ret=ValWord root /\path_returned_root t h root /\sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a)).
{ intros r R P0 T0 H;exists r;rewrite End;rewrite Finish;split;[exact R|split;[exact P0|split;[exact T0|]]].
intros a Up;change(memory final a=memory s a);rewrite H by exact Up;exact(High a Up). }
destruct(collapse_node_selection start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)
as[(_ & R & P0 & T0 & H)|(NotBranch & Hit & Cat)];[eapply Lift;eassumption|].
assert(Path:path_block(kinds child))by(destruct(kinds child);unfold path_block in *;intuition congruence).
destruct(collapse_concat_paths start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r & R & P0 & T0 & H).
exact(Lift r R P0 T0 H).
Qed.
End Qza8b.

Module Qza8c.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz922 Qz4c Qz40c Qz91f.
Import Qz926 Qz9ed.
Import Qz8f5.
Lemma framed_branch_value_store (track:bool) {F}(s t:state 64 F) h hp live kinds hdr node off rhs value:
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->(off=160 \/off=168) ->
(index_table_frame track) s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->eval s rhs=Some(ValWord value) ->
evaluate(panLang.Store(increment(strlit "node")(n2w off))rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\locals t=locals s /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
memory t(node+n2w off)%w=panSem.Word value /\(forall a,a<>(node+n2w off)%w ->memory t a=memory s a).
Proof.
intros Pool In K I Table Low N V E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
destruct(stored_word s t _ rhs _ _ (increment_eval _ _ _ _ N)V E)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size.
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ apply(heap_frame _ (fun a=>a=(node+n2w 160)%w \/a=(node+n2w 168)%w)(memory s)(memory t));[|exact(branch_payload_separates (w2n hp)kinds live node ltac:(lia) Blocks In K)|exact Graph].
intros a H;apply Away;destruct I as[->| ->];tauto. }
assert(Off:forall i,List.In i [off] ->i+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->i<>32 /\i<>40)).
{ intros i [<-|[]];rewrite K;destruct I as[->| ->];cbn;intuition discriminate. }
assert(W:writes_within(node_changed node [off])(memory s)(memory t))by(intros a H;apply Away;intros ->;apply H;exists off;cbn;auto).
destruct(pool_node_change s t h hp live kinds node [off] _ Pool In Off E G Post W)as(P & Buf).
split;[exact P|split;[|exact(conj L(conj Buf(conj Cell Away)))]].
apply((transport_index_table_frame track) s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Cap;apply Away;intros ->;specialize(Above node In);rewrite frame_slot_offset in Cap by(destruct I;lia);lia.
Qed.
Definition branch_value_store {F} := @framed_branch_value_store true F.
End Qza8c.

Module Qza8d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Import Qza7f.

Import Qza8c Qz62a.
Theorem terminal_value_exit {F} root(start s t:state 64 F)h hp live kinds hdr node len:
reached root start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->
exists u,reached root start collapse_delete_site u /\evaluate(collapse_delete_site,u)=(None,t) /\
locals u=locals s /\split_path_pool u h hp live kinds /\sponge_block_table u hdr /\
memory u(node+n2w 160)%w=panSem.Word(n2w 0) /\memory u(node+n2w 168)%w=panSem.Word(n2w 0) /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr).
Proof.
intros Site Pool In Kind Low Table N Level Len Value Run.
let p:=eval hnf in delete_branch_arm in change(evaluate(p,s)=(None,t))in Run;change(reached root start p s)in Site.
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);
pose proof(reached_child _ _ _ _ _ _ Site(branch_run g yes no s _ G))as Test;rewrite(take_true _ _ _ _ G)in Run end.
destruct(memory s(node+n2w 168)%w)as[w]eqn:Cell;assert(Nz:w<>n2w 0)by(intros ->;contradiction).
lazymatch type of Run with evaluate(If ?g ?yes ?no,_)=_=>set(guard:=g)in *;
assert(Chosen:eval s guard=Some(ValWord(n2w 0)))by(
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
unfold guard in *;lazymatch type of E with context[eval s(Cmp _ ?x _)]=>set(field:=x)in * end;
cbn[eval]in E|-*;fold field in E|-*;destruct(eval s field)as[v|]eqn:Read;[|discriminate E];
pose proof(node_field_value s node 168 w v N Cell Read)as ->;cbn[ValWord asm.word_cmp];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]);
pose proof(reached_child _ _ _ _ _ _ Test(branch_run guard yes no s _ Chosen))as Writes;rewrite(take_false _ _ _ _ Chosen)in Run end.
destruct(seq_done _ _ _ _ Run)as(mid & A & Rest).
pose proof(reached_child _ _ _ _ _ _ Writes(seq_right_run _ _ _ _ A))as After.
destruct(seq_done _ _ _ _ Rest)as(u & B & End).
pose proof(reached_child _ _ _ _ _ _ After(seq_right_run _ _ _ _ B))as Call.
destruct(branch_value_store s mid h hp live kinds hdr node 160 (Const(n2w 0))(n2w 0) Pool In Kind (or_introl eq_refl) Table Low N eq_refl A)as(P1 & T1 & L1 & Buf1 & C1 & Keep1).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite L1;exact N).
destruct(branch_value_store mid u h hp live kinds hdr node 168 (Const(n2w 0))(n2w 0) P1 In Kind (or_intror eq_refl) T1 Low Nm eq_refl B)as(P2 & T2 & L2 & Buf2 & C2 & Keep2).
exists u;split;[exact Call|split;[exact End|split;[exact(eq_trans L2 L1)|split;[exact P2|split;[exact T2|]]]]].
split;[rewrite Keep2;[exact C1|intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate]|split;[exact C2|split]].
- intros k l Buf;exact(Buf2 k l(Buf1 k l Buf)).
- intros addr X Y;rewrite Keep2 by exact Y;apply Keep1,X.
Qed.
End Qza8d.

Module Qza8e.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz52 Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Theorem cleared_branch_scan {F}root(start s t:state 64 F)h hp live kinds hdr node ret:
code s=guest_table ->reached root start(function_body guestFn__collapse_branch)s ->has_word s(strlit "node")node ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(exists u last j,reached root start collapse_one u /\evaluate(collapse_one,u)=(Some(panSem.Return ret),last) /\
j<16 /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "node")node /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\memory u=memory s /\
(forall ptr len,split_buffer s h hp live kinds ptr len ->split_buffer u h hp live kinds ptr len) /\t=set_locals(locals t)last).
Proof.
intros C At Node Empty Pool Table E.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in *;change(evaluate(Seq collapse_scan q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(seq_return_after _ _ _ _ _ (fun a b w R=>ordinary_while scan_guard scan_piece (@falls_through_sound F scan_piece eq_refl) a b _ R) E)as(mid & Scan & Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:has_word entry(strlit "node")node /\has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "idx")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne & I & J);assert(I0:idx_bounded entry)by(exists 0;split;[lia|exact J]).
destruct(collapse_scan_idx entry mid 0 ltac:(lia) I I0 Scan)as(j & Bound & Jm).
pose proof(read_only_sound no_reads (@no_reads_sound F) collapse_scan eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & End & _).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite(framed_sound(strlit "node")collapse_scan eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl & last & Read & _ & Site & Run & ->).
assert(V:vl=ValWord(n2w 0))by(apply(list_field_value mid(strlit "node")node 168(n2w 0)vl Nm);[change(memory mid(node+n2w 168)%w=panSem.Word(n2w 0));rewrite Mem;exact Empty|exact Read]);subst vl.
set(u:=set_var(strlit "vl")(ValWord(n2w 0))mid)in *.
assert(Loc:has_word u(strlit "node")node /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "vl")(n2w 0))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N & Id & Vl).
destruct(split_read_frame s u h hp live kinds Mem G Dom End)as(P & Buf).
assert(T:sponge_block_table u hdr)by(apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
assert(Cu:code u=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Scan) C)).
destruct(cleared_collapse_cases root start u last node ret Cu Site Vl N Run)as[(-> & ->)|(Child & Call)].
- left;exact(conj eq_refl(conj Mem(conj G(conj(P Pool)T)))).
- right;exists u,last,j;split;[exact Child|split;[exact Call|split;[exact Bound|split;[exact Id|split;[exact N|split;[exact(P Pool)|split;[exact T|split;[exact Mem|split;[exact Buf|reflexivity]]]]]]]]].
Qed.
End Qza8e.

Module Qza8f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza8e.
Theorem cleared_branch_call {F}root(start s t:state 64 F)h hp live kinds hdr node:
code s=guest_table ->reached root start collapse_delete_site s ->has_word s(strlit "node")node ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
evaluate(collapse_delete_site,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(exists u last j ret,reached root start collapse_one u /\evaluate(collapse_one,u)=(Some(panSem.Return ret),last) /\
j<16 /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "node")node /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\memory u=memory s /\
(forall ptr len,split_buffer s h hp live kinds ptr len ->split_buffer u h hp live kinds ptr len) /\
t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At N Empty Pool Table E.
pose proof(assigned_call_clock _ _ _ _ _ E)as Tick.
destruct(assignment_call _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & Args & L & Run & ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[named "node"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "node")=Some(ValWord node))in N;rewrite N in Args;injection Args as <-.
assert(Site:reached root start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some
([(strlit "node",One)],(function_body guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(cleared_branch_scan root start entry z h hp live kinds hdr node rv C Site En Empty Pool Table Run)as[(-> & Mem & G & P & T)|(u & last & j & Reach & Tail & Bound & Id & Node & P & T & Mem & B & Eq)].
- left;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem(conj G(conj P T)))].
- right;exists u,last,j,rv;split;[exact Reach|split;[exact Tail|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[exact Mem|split;[exact B|rewrite Eq at 1;reflexivity]]]]]]]]].
Qed.
End Qza8f.

Module Qza90.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7f Qza8d Qza8f.
Theorem terminal_branch_collapse {F}root(start s t:state 64 F)h hp live kinds hdr node len:
code s=guest_table ->reached root start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory t addr=memory s addr)) \/
(exists u last j ret,reached root start collapse_one u /\evaluate(collapse_one,u)=(Some(panSem.Return ret),last) /\
j<16 /\has_word u(strlit "idx")(n2w j) /\has_word u(strlit "node")node /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l) /\
(forall addr,addr<>(node+n2w 160)%w ->addr<>(node+n2w 168)%w ->memory u addr=memory s addr) /\
t=set_var(strlit "res")ret(set_locals(locals s)last)).
Proof.
intros C At Pool In K Low Table N Level Len Non E.
destruct(terminal_value_exit root start s t h hp live kinds hdr node len At Pool In K Low Table N Level Len Non E)as(a & Site & Call & Loc & Pa & Ta & _ & Clear & Buf & Frame).
assert(Ca:code a=guest_table)by(rewrite <-(evaluate_code_invariant _ _ _ _ Call),(evaluate_code_invariant _ _ _ _ E);exact C).
assert(Na:has_word a(strlit "node")node)by(unfold has_word;rewrite Loc;exact N).
destruct(cleared_branch_call root start a t h hp live kinds hdr node Ca Site Na Clear Pa Ta Call)as[(Res & Mem & G & P & T)|(u & last & j & ret & Hit & Run & Bound & Id & Node & P & T & Mem & B & End)].
- pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & End & _).
destruct(split_read_frame a t h hp live kinds Mem G Dom End)as(_ & Bt).
left;split;[exact Res|split;[exact P|split;[exact T|split;[intros;apply Bt,Buf;assumption|intros;rewrite Mem;auto]]]].
- right;exists u,last,j,ret;split;[exact Hit|split;[exact Run|split;[exact Bound|split;[exact Id|split;[exact Node|split;[exact P|split;[exact T|split;[intros;apply B,Buf;assumption|split;[intros;rewrite Mem;auto|rewrite <-Loc;exact End]]]]]]]]].
Qed.
End Qza90.

Module Qza91.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza8b Qza90 Qza7f.
Theorem returning_terminal_branch {F}(start s t:state 64 F)h hp live kinds hdr node len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\sponge_block_table t hdr /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Fit;rewrite K in Fit;cbn[trie_block_bytes]in Fit.
assert(Away:forall a,scratchStart<=w2n a ->a<>(node+n2w 160)%w /\a<>(node+n2w 168)%w).
{ intros a Up;split;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia. }
destruct(terminal_branch_collapse _ start s t h hp live kinds hdr node len (path_code _ _(proj1 M)_ _ At) At Pool In K Low Table N Lv Len Non E)
as[(R & P & T & _ & Frame)|(u & last & j & ret & Hit & Run & Small & Id & Node & P & T & _ & Frame & End)].
- exists node;split;[exact R|split;[apply pool_returned_root;exists hp,live,kinds;split;[exact P|right;exact In]|split;[exact T|intros a High;destruct(Away a High);auto]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(returning_single_child start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r & -> & Own & Tab & High).
exists r;rewrite End;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Own|split;[exact Tab|]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;destruct(Away a Up);auto.
Qed.
End Qza91.

Module Qza92.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz60 Qza7b Qza7c Qz37c.
Lemma saved_stack_frame {F}(s t:state 64 F)low fs:
saved_stack_at s low fs ->(forall a,low<=w2n a ->memory t a=memory s a) ->saved_stack_at t low fs.
Proof.
intros(Stack & Range & Words)Keep;split;[exact(stack_above _ _ _ _ Stack Keep)|split;[exact Range|exact(preserve_saved_stack fs low _ _ Range Keep Words)]].
Qed.
Lemma saved_stack_tail {F}(s:state 64 F)low f fs:
saved_stack_at s low(f::fs) ->saved_stack_at s low fs.
Proof.
intros((Lo & _ & _ & Stack) & R & _ & _ & Words);inversion R as[|? ? _ Range];subst.
split;[|exact(conj Range Words)]. destruct fs as[|g rest];[exact I|].
destruct Stack as(Next & Nz & Parent & More);split;[lia|exact(conj Nz(conj Parent More))].
Qed.
Theorem pop_saved_trie_frame {F}(s t:state 64 F)low f fs r:
saved_stack_at s low(f::fs) ->has_word s top_key(saved_address f) ->has_word s(strlit "res")r ->
evaluate(unwind_pop,s)=(None,t) ->
has_word t top_key(saved_top fs) /\has_word t(strlit "res")r /\saved_stack_at t low fs /\
memory t=memory s /\globals t=globals s.
Proof.
intros Full Top R E;pose proof Full as((Lo & NZ & Parent & _) & _).
assert(Link:memory s(saved_address f+n2w 0)%w=panSem.Word(saved_top fs))by(rewrite(proj1 WORD_ADD_0);destruct fs;exact Parent).
destruct(assignment_state _ _ _ _ E)as(v & Read & ->).
pose proof(frame_load_value s(saved_address f)0(saved_top fs)v Top Link Read)as ->.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R|split;[exact(saved_stack_tail s low f fs Full)|split;reflexivity]]].
Qed.
End Qza92.

Module Qza93.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Import Qza7f.
Import Qz60f Qza91 Qza8d.
Import Qza7b Qza7c Qza7e Qza92 Qz427 Qz908.
Lemma leave_branch_descent {F}(s t:state 64 F)h hp live kinds hdr n key len lev fs j q child:
branch_descent_state t h hp live kinds hdr n key len lev fs j q child ->
branch_descent_state (leave_local s t(strlit "k")) h hp live kinds hdr n key len lev fs j q child.
Proof.
intros(J & In & N & L & Go & T & K & Len & Rest);unfold branch_descent_state;cbv zeta;split;[exact J|split;[exact In|]].
repeat first[exact Rest|split;[apply leave_word;[discriminate|assumption]|]].
Qed.
Theorem proper_branch_row {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
exists j q,branch_descent_state t h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Nz KeyBuf Table Low N Key Len Lev Less Sp HeapBelow Top Stack Frames E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1d.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
let arm:=eval hnf in delete_branch_arm in change(evaluate(arm,u)=(None,z))in Run;change(reached Qz1d.entry_call start arm u)in Hit.
lazymatch type of Run with evaluate(If ?g ?l ?r,_)=_=>assert(Guard:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Lv,Ln;cbn[ValWord asm.word_cmp];destruct(bool_decide(level=len))eqn:Eq;[apply bool_decide_spec in Eq;subst;lia|reflexivity]);pose proof(reached_child _ _ _ _ _ _ Hit(branch_run g l r u _ Guard))as Binding;rewrite(take_false _ _ _ _ Guard)in Run end.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 6) invalidate_site eq_refl (dispatch_locals s(theWord(memory s node))) u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
assert(Su:saved_stack_at u(w2n sp)fs).
{ apply(saved_stack_frame s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(saved_frame_data u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[saved_frame_data]in *;intuition. }
destruct(indexed_branch_descent start u z h hp live kinds hdr node key len level sp fs lower M B Prior Saved Binding Pu In Kind (Buf _ _ KeyBuf) Tu Low
(Keep (strlit "node") node ltac:(discriminate)ltac:(discriminate) N)(Keep (strlit "key") key ltac:(discriminate)ltac:(discriminate) Key)Ln Lv Less SpU (Keep top_key (saved_top fs) ltac:(discriminate)ltac:(discriminate) Top) Su Fu Run Time)as(j & q & Result).
pose proof(proj1 Result)as Small.
assert(Slot:slot_at(memory u)node j=slot_at(memory s)node j).
{ unfold slot_at,slot_address;rewrite Away;[reflexivity| | |];intros Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists j,q;apply leave_branch_descent;rewrite <-Slot;exact Result.
Qed.
End Qza93.

Module Qza94.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qza7e Qza93 Qz427.
Theorem proper_branch_iteration {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start erase_loop s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
has_word s(strlit "go")(n2w 1) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n hp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(erase_loop,s)=(None,t) ->lower<=clock t ->
exists u j q,reached Qz1d.entry_call start erase_loop u /\evaluate(erase_loop,u)=(None,t) /\clock u<clock s /\
w2n(level+n2w 1)%w=w2n level+1 /\w2n(level+n2w 1)%w<=w2n len /\
branch_descent_state u h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At P In Kind Nz Buf Table Low N Key Len Lv Less Go Sp Floor Top Stack Frames E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
unfold erase_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Site:reached Qz1d.entry_call start erase_step(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(erase_step,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ E)as CU.
destruct(proper_branch_row start(dec_clock s)u h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site P In Kind Nz Buf Table Low N Key Len Lv Less Sp Floor Top Stack Frames Row ltac:(lia))as(j & q & Result).
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
assert(Sum:w2n(level+n2w 1)%w=w2n level+1)by(rewrite frame_slot_offset;[reflexivity|pose proof(w2n_lt len);lia]).
exists u,j,q;split;[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|split;[exact E|split;[lia|split;[exact Sum|split;[lia|exact Result]]]]].
Qed.
End Qza94.

Module Qza95.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qza7e Qza94 Qz427 Qza6c.
Definition saved_branch_cursor {F}(s:state 64 F)h hp live kinds hdr key len fs node level sp:=
live_child live node /\has_word s(strlit "node")node /\has_word s(strlit "level")level /\w2n level<=w2n len /\
has_word s(strlit "go")(n2w 1) /\has_word s top_key(saved_top fs) /\has_word s(strlit "key")key /\has_word s(strlit "klen")len /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\saved_stack_at s(w2n sp)fs /\
split_path_pool s h hp live kinds /\sponge_block_table s hdr /\List.Forall(saved_frame_data s h hp live kinds)fs /\split_buffer s h hp live kinds key len.
Definition is_saved_branch f:=match f with saved_branch _ _ _=>True|_=>False end.
Definition branch_chain_end (kinds:word 64->trie_block_kind)(node level len:word 64):=node=n2w 0 \/kinds node<>branch_block \/level=len.
Theorem follow_branch_chain {F}(start:state 64 F) h hp live kinds hdr key len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->w2n hdr<=w2n h ->
forall s t fs node level sp,reached Qz1d.entry_call start erase_loop s ->evaluate(erase_loop,s)=(None,t) ->lower<=clock t ->
saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
exists u extra next lev top,reached Qz1d.entry_call start erase_loop u /\evaluate(erase_loop,u)=(None,t) /\
saved_branch_cursor u h hp live kinds hdr key len(extra++fs)next lev top /\branch_chain_end kinds next lev len /\
w2n lev=w2n level+N.of_nat(List.length extra) /\clock u<=clock s /\List.Forall is_saved_branch extra /\(extra=[] ->branch_chain_end kinds node level len).
Proof.
intros M B Prior Saved Low s;remember(clock s)as fuel eqn:Clock;revert s Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t fs node level sp Site Loop Time Cursor.
destruct(classic(branch_chain_end kinds node level len))as[Done|NotDone].
- exists s,[],node,level,sp;split;[exact Site|split;[exact Loop|split;[exact Cursor|split;[exact Done|split;[cbn;lia|split;[lia|split;[constructor|auto]]]]]]].
- assert(Nz:node<>n2w 0)by(intro Eq;apply NotDone;left;exact Eq).
assert(Kind:kinds node=branch_block)by(destruct(decide(kinds node=branch_block))as[X|X];[exact X|exfalso;apply NotDone;right;left;exact X]).
destruct Cursor as(Live & N & Lv & Fit & Go & Top & K & Len & Sp & Stack & Pool & T & Frames & Buf).
destruct Live as[Bad|In];[contradiction|].
assert(Less:w2n level<w2n len).
{ destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[exfalso;apply NotDone;right;right;rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity|lia]. }
pose proof(evaluate_clock _ _ _ _ Loop)as Bound.
destruct(delete_concat_arenas start s erase_loop lower M B Prior Saved(proj1 delete_concat_sites)Site ltac:(lia))as(base & fp & scratch & (Heap & Fp & S) & _ & BaseCap & FpLow & SpLow & _).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-;rewrite Sp in S;injection S as <-.
destruct(proper_branch_iteration start s t h hp live kinds hdr node key len level sp fs lower M B Prior Saved Site Pool In Kind Nz Buf T Low N K Len Lv Less Go Sp ltac:(lia)Top Stack Frames Loop Time)as(mid & j & q & Hit & Tail & Drop & Sum & Fits & _ & Edge & Nd & Lev & On & Tp & Key & Size & Scr & St & P & Table & Fr & KeyB).
set(frame:=saved_branch q node(n2w j)).
assert(Next:saved_branch_cursor mid h hp live kinds hdr key len(frame::fs)(slot_at(memory s)node j)(level+n2w 1)%w q)by(repeat first[assumption|split]).
destruct(IH (clock mid) Drop mid eq_refl t (frame::fs) _ _ q Hit Tail Time Next)as(u & extra & n & l & sp2 & At & End & Final & Stop & Gain & Down & Branches & _).
exists u,(extra++[frame]),n,l,sp2;split;[exact At|split;[exact End|split;[rewrite <-List.app_assoc;exact Final|split;[exact Stop|split;[rewrite List.length_app,Nat2N.inj_add;cbn;lia|split;[lia|split;[apply List.Forall_app;split;[exact Branches|constructor;[exact I|constructor]]|destruct extra;discriminate]]]]]]].
Qed.
End Qza95.

Module Qza96.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qza92 Qza79 Qz37c.
Theorem patch_saved_branch {F}(s t:state 64 F) h hp live kinds hdr low q node idx r fs:
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->live_child live r ->
w2n idx<16 ->sponge_block_table s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->
saved_stack_at s low(saved_branch q node idx::fs) ->has_word s top_key q ->has_word s(strlit "fnode")node ->has_word s(strlit "res")r ->
evaluate(delete_child_store,s)=(None,t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\saved_stack_at t low(saved_branch q node idx::fs) /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
locals t=locals s /\globals t=globals s /\memory t(slot_address node(w2n idx))=panSem.Word r /\
(forall a,a<>slot_address node(w2n idx) ->memory t a=memory s a).
Proof.
intros Pool In Kind Valid Small Table Low Floor Stack Top Node R Run.
pose proof Stack as(_ & _ & _ & Words & _).
assert(Slot:memory s(q+n2w 32)%w=panSem.Word idx)by(apply(Words 32 idx);cbn;tauto).
assert(Dom:memaddrs s(q+n2w 32)%w).
{ destruct(classical_dec(memaddrs s(q+n2w 32)%w))as[D|D];[exact D|].
assert(Off:eval s saved_slot=None).
{ unfold saved_slot;cbn[eval];rewrite(increment_eval _ _ _ _ Top);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold delete_child_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(A:eval s delete_child_addr=None)by(unfold delete_child_addr;cbn[eval extra.OPT_MMAP];rewrite Node,Off;reflexivity).
rewrite A in Run;discriminate. }
assert(A:eval s delete_child_addr=Some(ValWord(slot_address node(w2n idx)))).
{ unfold delete_child_addr;cbn[eval extra.OPT_MMAP];rewrite Node,(saved_slot_eval _ _ _ Top Dom Slot).
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node(w2n idx)))).
unfold slot_address;rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;reflexivity. }
destruct(pool_branch_attachment s t h hp live kinds node(w2n idx)r delete_child_addr(Var Local(strlit "res")) Pool In Kind Small Valid A R Run)as(P & Buf).
destruct(stored_word s t delete_child_addr(Var Local(strlit "res"))(slot_address node(w2n idx))r A R Run)as(_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
pose proof(Above node In)as Base.
assert(Range:w2n(slot_address node(w2n idx))=w2n node+32+w2n idx*8)by(unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
split;[exact P|split;[apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ B;apply Away;intros ->;lia]|split;[apply(saved_stack_frame s t low _ Stack);intros a H;apply Away;intros ->;lia|exact(conj Buf(conj L(conj G(conj Cell Away))))]]].
Qed.
End Qza96.

Module Qza97.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import alignment.
Import Qz90f Qza6f.
Lemma growing_split_buffer {F}(s t:state 64 F)h hp next live kinds key len p res:
aligned 3 hp ->w2n hp<=w2n next ->evaluate(p,s)=(res,t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->split_buffer s h hp live kinds key len ->
split_buffer t h next live kinds key len.
Proof.
intros Al Grow E Frame ((Data & Apart) & Low);split;[split;[|exact Apart]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(S:nibble_slice t key len(w2n hp)).
{ apply(frame_key_slice s t p res key len(w2n hp)(fun a=>w2n hp<w2n a+8) E Slice).
- intros a Miss;apply Frame;lia.
- intros a Cell Bad;pose proof(nibble_word_extent key len hp a Al(proj1 Slice)Cell);lia. }
destruct S as(Fit & Bytes);split;[lia|exact Bytes].
Qed.
End Qza97.

Module Qza98.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza82 Qz383 Qza84 Qza4 Qza6 Qza85.
Import Qza86 Qza97.
Theorem installed_borrowed_nibble {F}(start s t:state 64 F) h hp live kinds hdr j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_alloc s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "idx")(n2w j) ->j<16 ->evaluate(collapse_alloc,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
let next:=heap_next hp(n2w 8) in exists mid last,
reached Qz1d.entry_call start collapse_node_choice mid /\evaluate(collapse_node_choice,mid)=(Some(panSem.Return ret),last) /\
locals mid=(locals s |+ (strlit "nib",ValWord hp)) /\split_path_pool mid h next live kinds /\
sponge_block_table mid hdr /\split_buffer mid h next live kinds hp(n2w 1) /\
(forall addr,scratchStart<=w2n addr ->memory mid addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory mid addr=memory s addr) /\t=leave_local s last(strlit "nib") /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer mid h next live kinds k l).
Proof.
cbv zeta;intros M Base Prior Saved Site Pool Table Low Id Small E Time.
pose proof(evaluate_clock _ _ _ _ E)as Bound;pose proof(path_code _ _(proj1 M)_ _ Site)as C.
destruct(collapse_nibble_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp0 & fp & sp & Ptr & Ord).
pose proof Pool as(out & dst & sec & H & _);pose proof(proj1 Ptr)as H0;rewrite H in H0;injection H0 as <-.
destruct(binding_byte_prefix _ _ _ _ _ _ _ _ _ _ _ _ Site E)as(mid & last & Prefix & Hit & Tail & End & vs & pc & ls & rt & val & z & [= <-] & L & Alloc & Byte).
destruct(collapse_byte_prefix_frame s _ h hp fp sp live kinds hdr j C Ptr Ord Pool Table Low Id Small Prefix)as(P & T & B & High & Below).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp val C Ptr Ord L Alloc)as(-> & Room & _).
lazymatch type of Byte with evaluate(_,?st)=_=>set(entry:=st)in Byte end.
assert(N:has_word entry(strlit "nib")hp)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (named "nib")(named "idx")entry mid hp(w2n hp)8 N ltac:(lia) Byte)as(Loc & _).
pose proof Ord as(_ & _ & _ & _ & _ & Al & _).
assert(Keep:forall k l,split_buffer s h hp live kinds k l ->split_buffer mid h(heap_next hp(n2w 8))live kinds k l).
{ intros k l Borrow;change(w2n hp+8<=w2n(heap_next hp(n2w 8)))in Room.
exact(growing_split_buffer s(leave_local s mid(strlit "nib"))h hp(heap_next hp(n2w 8))live kinds k l _ _ Al ltac:(lia)Prefix Below Borrow). }
exists mid,last;split;[exact Hit|split;[exact Tail|split;[exact Loc|exact(conj P(conj T(conj B(conj High(conj Below(conj End Keep))))) )]]].
Qed.
End Qza98.

Module Qza99.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz8f3 Qz36c Qz8f2 Qz383 Qz3ac.
Theorem split_allocated_extension {F}(start s t:state 64 F) h hp live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp extension_block in let next:=heap_next hp(n2w 56)in
ret=ValWord hp /\split_path_pool t h next more ks /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct(extension_constructor_graph start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run) as(New & Post).
destruct(new_extension_fields s t nib len child ret C Ni Ln Ch Run) as(n & Val & _ & K & L & _);rewrite(proj1 Fresh) in Val;injection Val as <-.
split;[exact(proj1 Fresh)|split;[|intros;eapply fresh_split_buffer;eassumption]].
apply(Qz921.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
End Qza99.

Module Qza9a.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz8f2 Qza72 Qz383.
Import Qz925 Qza99 Qza7a.
Theorem tail_retained_leaf {F}(start s t:state 64 F) h hp live kinds x y payload size nib len ret:
let args:=[x;y;payload;size] in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start p s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp leaf_block.
Proof.
intros args p M B At Pool Buf X Y E.
destruct(returning_tail_data s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & _).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Args:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")sizew).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N & Len & Ptr & Size).
destruct(split_allocated_leaf start entry u h hp live kinds nib len ptr sizew ret M B Site Pool Buf N Len Ptr Size Run)as(R & P & Buf1).
rewrite End;split;[exact R|eapply retained_fresh_root;[exact Pool|exact P|exact Buf1]].
Qed.
Theorem tail_retained_extension {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:t=set_locals(locals t)u).
{ unfold call in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
destruct(split_allocated_extension start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run)as(R & P & Buf1).
rewrite End;split;[exact R|eapply retained_fresh_root;[exact Pool|exact P|exact Buf1]].
Qed.
End Qza9a.

Module Qza9b.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz385 Qza87 Qza86 Qz383.
Import Qza7a Qza9a.
Theorem retained_node_selection {F}(start s t:state 64 F) h hp live kinds hdr nib child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start collapse_node_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib(n2w 1) ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->has_word s(strlit "nib")nib ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_node_choice,s)=(Some(panSem.Return ret),t) ->
(kinds child=branch_block /\ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block) \/
(kinds child<>branch_block /\reached Qz1d.entry_call start collapse_concat s /\evaluate(collapse_concat,s)=(Some(panSem.Return ret),t)).
Proof.
intros M B At Pool Buf T Low In N Ch K E.
let code:=eval hnf in collapse_node_choice in change(reached Qz1d.entry_call start code s)in At;change(evaluate(code,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(ext:=call)in *;change q with collapse_concat in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
destruct(decide(kinds child=branch_block))as[Kind|Kind].
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K,Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(ext,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
left;split;[exact Kind|eapply(tail_retained_extension start s u h hp live kinds (named "nib")(Const(n2w 1))(named "child")nib(n2w 1)child ret);[exact M|exact B|exact Hit|exact Pool|exact Buf|right;exact In|exact N|reflexivity|exact Ch|exact Run]].
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;destruct(kinds child);try reflexivity;contradiction).
assert(Skip:evaluate(If guard ext panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
right;split;[exact Kind|split;[eapply reached_child;[exact At|apply seq_right_run;exact Skip]|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E;exact E]].
Qed.
End Qza9b.

Module Qza9c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz8f2 Qz385 Qz383 Qz345 Qza73 Qza87.
Import Qza89 Qza9a Qza7a.
Theorem retained_cat_constructor {F}(start s t:state 64 F)h hp live kinds hdr cat child bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start collapse_cat_choice s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(n2w 1+bl)%w ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live child ->path_block(kinds child) ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
has_word s(strlit "cat")cat ->eval s collapse_child_len=Some(ValWord bl) ->
evaluate(collapse_cat_choice,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp(kinds child).
Proof.
intros M B At Pool Buf Table Low In Kind Ch K Cat Len E.
assert(Sum:eval s collapse_path_sum=Some(ValWord(n2w 1+bl)%w)).
{ unfold collapse_path_sum;cbn[eval];fold collapse_child_len;cbn[extra.OPT_MMAP];rewrite Len;change(Some(ValWord(n2w 1+(bl+n2w 0))%w)=Some(ValWord(n2w 1+bl)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
let p:=eval hnf in collapse_cat_choice in change(reached Qz1d.entry_call start p s)in At;change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq(If ?g ?call panLang.Skip)?q,_)=_=>set(guard:=g)in *;set(leaf:=call)in *;set(ext:=q)in * end.
destruct Kind as[Kind|Kind];rewrite Kind in K.
- assert(G:eval s guard=Some(ValWord(n2w 1)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in E.
destruct(evaluate(leaf,s))as[[r|]u]eqn:Run;[injection E as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
unfold leaf in Run;lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?v;?n],_)=_=>rewrite Kind;exact(tail_retained_leaf start s u h hp live kinds x y v n cat(n2w 1+bl)%w ret M B Hit Pool Buf Cat Sum Run)end.
- assert(G:eval s guard=Some(ValWord(n2w 0)))by(unfold guard;cbn[eval];rewrite K;reflexivity).
assert(Skip:evaluate(If guard leaf panLang.Skip,s)=(None,s))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Skip))as Hit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Skip in E.
unfold ext in E;destruct(returning_tail_data s t _ _ ret E)as(vs & pc & ls & rt & u & Args & _).
change(extra.OPT_MMAP(eval s)[named "cat";collapse_path_sum;panLang.Load One(increment(strlit "child")(n2w 48))]=Some vs)in Args.
change(eval s(named "cat")=Some(ValWord cat))in Cat;cbn[extra.OPT_MMAP]in Args;rewrite Cat,Sum in Args.
destruct(eval s(panLang.Load One _))as[val|]eqn:Read;try discriminate Args.
destruct(memory s(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value s(strlit "child")child 48 grand val Ch Cell Read)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;cbn[stored_edges]in Edges;rewrite Cell in Edges.
lazymatch type of E with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>rewrite Kind;exact(tail_retained_extension start s t h hp live kinds x y z cat(n2w 1+bl)%w grand ret M B Hit Pool Buf Edges Cat Sum Read E)end.
Qed.
End Qza9c.

Module Qza9d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza71 Qza74 Qz37f Qz382 Qz172 Qz345 Qza75.
Import Qz383 Qza89.
Import Qza70 Qza9c Qza7a Qza97 Qza6c.
Theorem retained_collapse_concat {F}(start s t:state 64 F) h hp live kinds hdr seg child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_concat s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg(n2w 1) ->
live child ->path_block(kinds child) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "nib")seg ->has_word s(strlit "child")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(collapse_concat,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\retained_path_root s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "nib";Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "nib")=Some(ValWord seg))in S;rewrite S in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s collapse_child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "child")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "child")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")(n2w 1) /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key(n2w 1)bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[F1|F1];rewrite F1 in Room;cbn[trie_block_bytes]in Room;lia).
assert(Sum:n2w(w2n(n2w 1:word 64)+w2n bl)=(n2w 1+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "child")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Read:eval en collapse_child_len=Some(ValWord bl)).
{ unfold collapse_child_len;cbn[eval];rewrite(increment_eval en _ _ _ Nc);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory en(child+n2w 40)%w))=Some(ValWord bl));rewrite Cell;reflexivity|contradiction]. }
destruct(retained_cat_constructor start en last h(heap_next hp(n2w 1+bl)%w)live kinds hdr hp child bl ret M B Next Pz New Tz Low In Kind Nc Ck Out Read Tail)as(R & Result).
pose proof(evaluate_clock _ _ _ _ Cat)as StartClock.
destruct(delete_concat_arenas start entry _ lower M B Prior Saved(proj2 delete_concat_sites)Site ltac:(lia))as(base & fp & sp & Ptrs & Order).
pose proof Pool as(_ & _ & _ & Hp & _);pose proof(proj1 Ptrs)as Hp0;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
destruct Order as(_ & Cap & _ & _ & _ & Align & _).
assert(Grow:w2n hp<=w2n(heap_next hp(n2w 1+bl)%w)).
{ destruct New as((Dat & _) & _);destruct Dat as[Zero|(Fit & _)];[|lia].
exfalso;pose proof(proj1(separated_nibble_data s h hp live kinds key bl Buf))as LenFit.
rewrite <-Sum in Zero;apply(f_equal (@w2n 64))in Zero;rewrite w2n_n2w,N.mod_small in Zero;change(w2n(n2w 1:word 64))with 1 in *;change(w2n(n2w 0:word 64))with 0 in *;[lia|change(1+w2n bl<18446744073709551616);unfold scratchStart in Cap;destruct LenFit;lia]. }
exists(heap_next hp(n2w 1+bl)%w);split;[exact R|].
apply(retained_root_prefix s en _ h hp(heap_next hp(n2w 1+bl)%w)live kinds _ _);[|exact Result].
intros k l H;exact(growing_split_buffer entry z h hp(heap_next hp(n2w 1+bl)%w)live kinds k l _ _ Align Grow Cat Below H).
Qed.
End Qza9d.

Module Qza9e.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz2ff Qza81 Qza86 Qza88 Qza8a.
Import Qza7a Qza98 Qza9b Qza9d.
Theorem retained_single_child {F}(start s t:state 64 F)h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_one s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_one,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\path_block k /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Table Low Node Id Small E Time.
destruct(collapse_selected_allocation _ start s t h hp live kinds node j ret(path_mapped _ _ _ _ M At) Pool In Kind Node Id Small At E)as(child & en & last & Member & Non & NotHash & -> & Site & Run & End).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(I:has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Id).
assert(Time1:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(installed_borrowed_nibble start entry last h hp live kinds hdr j ret lower M B Prior Saved Site Pool Table Low I Small Run Time1)
as(mid & final & Choice & Tail & Loc & P & T & Buf & High & Below & Finish & Preserve).
assert(Args:has_word mid(strlit "nib")hp /\has_word mid(strlit "child")child /\has_word mid(strlit "ck")(trie_block_tag(kinds child)))by(unfold has_word;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(N & Ch & K).
assert(Tf:lower<=clock final)by(rewrite Finish in Time1;exact Time1).
assert(Lift:forall r k,retained_path_root mid final h(heap_next hp(n2w 8))live kinds r k ->retained_path_root s t h hp live kinds r k).
{ intros r k H;rewrite End,Finish;apply(retained_root_prefix s mid _ h hp(heap_next hp(n2w 8))live kinds r k);[exact Preserve|exact H]. }
destruct(retained_node_selection start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret M B Choice P Buf T Low Member N Ch K Tail)
as[(_ & R & H)|(NotBranch & Hit & Cat)].
- exists(heap_next hp(n2w 8)),extension_block;split;[exact R|split;[right;reflexivity|exact(Lift _ _ H)]].
- assert(Path:path_block(kinds child))by(destruct(kinds child);unfold path_block in *;intuition congruence).
destruct(retained_collapse_concat start mid final h(heap_next hp(n2w 8))live kinds hdr hp child ret lower M B Prior Saved Hit P Buf Member Path Low T N Ch K Cat Tf)as(r & R & H).
exists r,(kinds child);exact(conj R(conj Path(Lift _ _ H))).
Qed.
End Qza9e.

Module Qza9f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qz37f.

Import Qz388 Qz386 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qz3ac Qza78 Qza8b Qza9e Qza7a Qza9a Qza73 Qza77 Qz35a Qza1.
Lemma empty_split_buffer {F}(s:state 64 F)h hp live kinds key:split_buffer s h hp live kinds key(n2w 0).
Proof. split;[split;[left;reflexivity|]|];intros a(j & Bound & _);change(j<0)in Bound;lia. Qed.
Theorem collapse_return_cases {F}(start s t:state 64 F) h hp live kinds hdr node j ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start collapse_cases s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w j) ->j<16 ->
evaluate(collapse_cases,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\
sponge_block_table t hdr /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Table Low N Id Small E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
let body:=eval hnf in collapse_cases in change(reached Qz1d.entry_call start body s)in At;change(evaluate(body,s)=(Some(panSem.Return ret),t))in E.
destruct(scoped_optional_exit _ _ _ _ _ _ _ _ At eq_refl E)as[(Zero & Leaf)|(More & Rest)].
- pose proof(returning_mpt_guard_false _ _ _ s t ret C Leaf)as G.
pose proof(reached_skipped_guard _ _ _ _ _ _ Zero G)as Site.
apply after_mpt_guard in Leaf;[|exact C].
pose proof(empty_split_buffer s h hp live kinds node)as Empty.
lazymatch type of Leaf with evaluate(panLang.Call None _ [?x;?y;?p;?l],_)=_=>destruct(tail_returning_leaf start s t h hp live kinds hdr x y p l node(n2w 0)ret M B Site Pool Empty Low Table N eq_refl Leaf)as(R & _ & T & High);
destruct(tail_retained_leaf start s t h hp live kinds x y p l node(n2w 0)ret M B Site Pool Empty N eq_refl Leaf)as(_ & Root)end.
exists hp,leaf_block;split;[exact R|split;[right;left;reflexivity|exact(conj Root(conj T High))]].
- destruct(scoped_optional_exit _ _ _ _ _ _ _ _ More eq_refl Rest)as[(Hit & One)|(_ & Last)].
+ destruct(returning_single_child start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r & R & _ & T & High).
destruct(retained_single_child start s t h hp live kinds hdr node j ret lower M B Prior Saved Hit Pool In Kind Table Low N Id Small One Time)as(r2 & k & R2 & Path & Root).
rewrite R in R2;injection R2 as <-;exists r,k;exact(conj R(conj(or_intror Path)(conj Root(conj T High)))).
+ destruct(encoding_return s t (Var Local(strlit "node"))node ret N Last)as(-> & ->).
exists node,branch_block;split;[reflexivity|split;[left;reflexivity|split;[|split;[exact Table|intros;reflexivity]]]].
exists hp,live,kinds;split;[exact Pool|split;[exact In|split;[exact Kind|auto]]].
Qed.
End Qza9f.

Module Qzaa0.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz52 Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza9f Qza7a.
Theorem returning_branch_scan {F}(start s t:state 64 F)h hp live kinds hdr node ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn__collapse_branch)s ->has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r k,ret=ValWord r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M Base Prior Saved At Node Pool In Kind Table Low E Time;pose proof(path_code _ _(proj1 M)_ _ At)as C.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with evaluate(Seq _ ?q,?en)=(_,?last)=>set(entry:=en)in *;change(evaluate(Seq collapse_scan q,entry)=(Some(panSem.Return ret),last))in E end.
destruct(seq_return_after _ _ _ _ _ (fun a b w R=>ordinary_while scan_guard scan_piece (@falls_through_sound F scan_piece eq_refl) a b _ R) E)as(mid & Scan & Cases).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Scan))as CasesAt.
assert(Inputs:has_word entry(strlit "node")node /\has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "idx")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Inputs as(Ne & I & J);assert(I0:idx_bounded entry)by(exists 0;split;[lia|exact J]).
destruct(collapse_scan_idx entry mid 0 ltac:(lia) I I0 Scan)as(j & Bound & Jm).
pose proof(read_only_sound no_reads (@no_reads_sound F) collapse_scan eq_refl entry mid _ C Scan)as Data.
pose proof(f_equal fst Data:memory mid=memory s)as Mem;pose proof(f_equal snd Data:globals mid=globals s)as G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & End & _).
assert(Nm:has_word mid(strlit "node")node)by(unfold has_word;rewrite(framed_sound(strlit "node")collapse_scan eq_refl entry mid _ Scan Logic.I);exact Ne).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ CasesAt Cases)as(vl & last & Read & _ & Site & Run & ->).
set(u:=set_var(strlit "vl")vl mid)in *.
assert(Loc:has_word u(strlit "node")node /\has_word u(strlit "idx")(n2w j))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(N & Id).
destruct(split_read_frame s u h hp live kinds Mem G Dom End)as(P & Buf).
assert(T:sponge_block_table u hdr)by(apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G;reflexivity|exact Dom|intros a _ _;change(memory mid a=memory s a);rewrite Mem;reflexivity]).
destruct(collapse_return_cases start u last h hp live kinds hdr node j ret lower M Base Prior Saved Site (P Pool) In Kind T Low N Id Bound Run Time)as(r & k & R & K & Result & Final & High).
exists r,k;split;[exact R|split;[exact K|split;[eapply(retained_root_prefix s u _ h hp hp live kinds r k);[exact Buf|exact Result]|split;[exact Final|]]]].
intros a Up;change(memory last a=memory s a);rewrite High by exact Up;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qzaa0.

Module Qzaa1.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza8e.
Import Qzaa0 Qza7a.
Theorem returning_branch_call {F}(start s t:state 64 F)h hp live kinds hdr node arg lower:
let call:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[arg] in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start call s ->eval s arg=Some(ValWord node) ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(call,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\(forall key w,key<>strlit "res" ->has_word s key w ->has_word t key w).
Proof.
intros call M Base Prior Saved At N Pool In Kind Table Low E Time;pose proof(path_code _ _(proj1 M)_ _ At)as C.
pose proof(assigned_call_clock _ _ _ _ _ E)as Tick.
destruct(assignment_call _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & Args & L & Run & ->).
pose proof Args as Orig.
change(extra.OPT_MMAP(eval s)[arg]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
rewrite N in Args;injection Args as <-.
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);eexists;split;[exact Orig|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some
([(strlit "node",One)],(function_body guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_branch_scan start entry z h hp live kinds hdr node rv lower M Base Prior Saved Site En Pool In Kind Table Low Run Time)as(r & k & -> & K & Result & T & High).
exists r,k;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact K|split;[exact Result|split;[exact T|split;[exact High|]]]]].
intros key w Ne V;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qzaa1.

Module Qzaa2.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qza92 Qza79 Qza96 Qza7a Qzaa1 Qz78 Qz37c Qz60.
Lemma returning_branch_guard {F}(s:state 64 F)q w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word(n2w 3) ->eval s frame_kind_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros T Cell G;unfold frame_kind_guard in G;set(e:=panLang.Load One(increment top_key(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R)in G;injection G as <-;reflexivity.
Qed.
Theorem saved_branch_unwind_step {F}(start s t:state 64 F)h hp live kinds hdr low q node idx child fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start erase_unwind s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->live_child live child ->w2n idx<16 ->
sponge_block_table s hdr ->w2n hdr<=w2n h ->w2n hp<=low ->scratchStart<=low ->saved_stack_at s low(saved_branch q node idx::fs) ->
has_word s top_key q ->has_word s(strlit "res")child ->evaluate(erase_unwind,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k /\
sponge_block_table t hdr /\has_word t top_key(saved_top fs) /\saved_stack_at t low fs.
Proof.
intros M B Prior Saved At Pool In Kind Valid Id Table Low Bound Scratch Stack Top Res E Time.
pose proof Stack as(_ & _ & _ & Words & _);rewrite unwind_code in At,E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & Site & Body & ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(frame_load_value s q 8 node v Top Cell Read)as ->.
set(en:=set_var(strlit "fnode")(ValWord node)s)in *.
assert(Args:has_word en top_key q /\has_word en(strlit "fnode")node /\has_word en(strlit "res")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te & N & R);destruct(seq_done _ _ _ _ Body)as(mid & Finish & Pop).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en frame_kind_guard)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(returning_branch_guard en q w Te(Words 16(n2w 3)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
change(evaluate(branch_finish,en)=(None,mid))in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Store & Call).
pose proof(reached_child _ _ _ _ _ _ Arm(seq_right_run _ _ _ _ Store))as Hit.
destruct(patch_saved_branch en u h hp live kinds hdr low q node idx child fs Pool In Kind Valid Id Table Low Bound Stack Te N R Store)
as(P & T & St & Buff & Loc & Gl & Slot & Away).
assert(Nu:has_word u(strlit "fnode")node /\has_word u top_key q)by(unfold has_word;rewrite Loc;auto).
destruct Nu as(Fn & Tu);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(returning_branch_call start u mid h hp live kinds hdr node(named "fnode")lower M B Prior Saved Hit Fn P In Kind T Low Call ltac:(lia))
as(r & k & Rm & Path & Root & Tm & High & Stay).
assert(Sm:saved_stack_at mid low(saved_branch q node idx::fs))by(apply(saved_stack_frame u mid _ _ St);intros;apply High;lia).
destruct(pop_saved_trie_frame mid z low(saved_branch q node idx)fs r Sm (Stay top_key q ltac:(discriminate)Tu) Rm Pop)as(Tz & Rz & Sz & Mem & Globals).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom & _ & Be & _).
assert(Result:retained_path_root s z h hp live kinds r k).
{ destruct Root as(nh & more & ks & Pm & Member & K & Old & Buf).
destruct(split_read_frame mid z h nh more ks Mem Globals Dom Be)as(Pz & Bz).
exists nh,more,ks;split;[exact(Pz Pm)|split;[exact Member|split;[exact K|split;[exact Old|intros;apply Bz,Buf,Buff;assumption]]]]. }
assert(Tab:sponge_block_table z hdr)by(apply(sponge_block_table_frame mid z hdr hdr Tm(N.le_refl _));[rewrite Globals;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
exists r,k;split;[apply leave_word;[discriminate|exact Rz]|split;[exact Path|split;[exact Result|split;[exact Tab|split;[apply leave_word;[discriminate|exact Tz]|exact Sz]]]]].
Qed.
End Qzaa2.

Module Qzaa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz887 Qz865 Qz869.
Import Qz37e.
Import Qz8a5.
Import Qz78.
Definition delete_unwind_observer(p:prog 64):bool:=match p with
|While _ (Dec k _ _ _) => bool_decide(k=strlit "fnode")
|_=>false end.


Example delete_unwind_excludes_writers:forallb(excluded_entry delete_unwind_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_unwind_excludes_initializers:forallb(excluded_entry delete_unwind_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_unwind_arenas {F}(s u:state 64 F) lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->saved_pair_words Qz1d.entry_call s lower ->
reached Qz1d.entry_call s (While stack_guard erase_unwind) u ->lower<=clock u ->guest_arenas u.
Proof.
intros M B Early Saved At Bound.
apply(paired_source_arena delete_unwind_observer s u (While stack_guard erase_unwind) lower delete_unwind_excludes_writers delete_unwind_excludes_initializers);try assumption;try reflexivity.
Qed.
End Qzaa3.

Module Qzaa4.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa2 Qzaa3 Qza95 Qz78.
Definition saved_unwind_inputs {F}(s:state 64 F)h hdr low fs:=
exists hp live kinds r,split_path_pool s h hp live kinds /\sponge_block_table s hdr /\
live_child live r /\(r=n2w 0 \/kinds r<>hashed_block) /\has_word s(strlit "res")r /\has_word s top_key(saved_top fs) /\
saved_stack_at s low fs /\List.Forall(saved_frame_data s h hp live kinds)fs.
Theorem unwind_branch_chain {F}(start:state 64 F)h hdr low lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->
forall extra fs s t,List.Forall is_saved_branch extra ->saved_unwind_inputs s h hdr low(extra++fs) ->
reached Qz1d.entry_call start(While stack_guard erase_unwind)s ->evaluate(While stack_guard erase_unwind,s)=(None,t) ->lower<=clock t ->
exists u,saved_unwind_inputs u h hdr low fs /\reached Qz1d.entry_call start(While stack_guard erase_unwind)u /\
evaluate(While stack_guard erase_unwind,u)=(None,t) /\clock u<=clock s.
Proof.
intros M B Prior Saved Low Floor extra;induction extra as[|f rest IH];intros fs s t Branches Inputs At E Time.
- exists s;split;[exact Inputs|split;[exact At|split;[exact E|lia]]].
- inversion Branches as[|? ? Is Tail];subst;destruct f as[q node seg len|q node idx];[contradiction|].
destruct Inputs as(hp & live & kinds & child & Pool & T & Valid & _ & R & Top & Stack & Frames).
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In & Kind & Small).
pose proof Stack as((Lo & Nz & _) & _).
change(has_word s top_key q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s stack_guard=Some(ValWord(n2w 1))).
{ cbn[stack_guard run_guard eval];rewrite Top;cbn[saved_top saved_address ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(delete_unwind_arenas start s lower M B Prior Saved At ltac:(lia))as(base & fp & sp & (Heap & _) & _ & Cap & _).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(erase_unwind,dec_clock s))as[[o|]mid]eqn:Row.
+ pose proof(byte_flow_sound erase_unwind eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
+ assert(Site:reached Qz1d.entry_call start erase_unwind(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached Qz1d.entry_call start(While stack_guard erase_unwind)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
destruct(saved_branch_unwind_step start(dec_clock s)mid h hp live kinds hdr low q node idx child(rest++fs)lower M B Prior Saved Site Pool In Kind Valid Small T Low ltac:(lia)Floor Stack Top R Row ltac:(lia))as(r & k & Out & Tags & Root & T2 & Parent & St).
destruct(retained_stack_data (dec_clock s)mid h hp live kinds r k(rest++fs) Root Rem)as(nh & more & ks & P & L & Tag & Fr).
assert(Ready:saved_unwind_inputs mid h hdr low(rest++fs)).
{ exists nh,more,ks,r;split;[exact P|split;[exact T2|split;[right;exact L|split;[right;rewrite Tag;destruct Tags as[->|[->| ->]];discriminate|exact(conj Out(conj Parent(conj St Fr)))]]]]. }
destruct(IH fs mid t Tail Ready Next E Time)as(u & Final & Reached & End & Cu).
pose proof(evaluate_clock _ _ _ _ Row)as Cr;change(clock mid<=clock s-1)in Cr.
exists u;split;[exact Final|split;[exact Reached|split;[exact End|lia]]].
Qed.
End Qzaa4.

Module Qzaa5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Theorem nested_leaf_delete_row {F}(s t:state 64 F) h hp live kinds node hdr top:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s top_key top ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
(has_word t(strlit "res")node \/has_word t(strlit "res")(n2w 0)) /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
has_word t(strlit "go")(n2w 0) /\has_word t top_key top /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Low Table E.
destruct(normal_delete_row_dispatch s s t node C (reached_root _ _) N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
rewrite Tag in K;pose proof(branch_guard u _ (n2w 1)(n2w 1)K)as Test;let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;rewrite(take_true _ _ _ _ Test)in Run.
pose proof(path_code _ _ C _ _ Site)as Cu.
pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl u z None Cu Run)as Obs.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
pose proof(f_equal fst Obs:memory z=memory u)as Mem;pose proof(f_equal snd Obs:globals z=globals u)as G.
pose proof(Keep(strlit "node")node ltac:(discriminate) ltac:(discriminate) N)as Nu.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
split.
- destruct(leaf_delete_value u z node Cu Nu Run)as[R|R];[left|right];apply leave_word;[discriminate|exact R|discriminate|exact R].
- split;[exact(proj1(split_read_frame u z h hp live kinds Mem G Dom End)Pu)|split].
+ change(sponge_block_table z hdr);apply(sponge_block_table_frame u z hdr hdr Tu(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
+ split;[apply leave_word;[discriminate|unfold has_word;rewrite(framed_sound(strlit "go")delete_leaf_arm eq_refl _ _ _ Run I);exact Off]|split].
* apply leave_word;[discriminate|unfold has_word;rewrite(framed_sound top_key delete_leaf_arm eq_refl _ _ _ Run I);exact(Keep top_key top ltac:(discriminate) ltac:(discriminate) Top)].
* split;[intros k l B;exact(proj2(split_read_frame u z h hp live kinds Mem G Dom End)k l(Buf k l B))|].
intros a High;change(memory z a=memory s a);rewrite Mem.
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
apply Away;intros ->;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzaa5.

Module Qzaa6.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Import Qza7f.
Theorem terminal_empty_branch_row {F}(s t:state 64 F) h hp live kinds node hdr top len:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->theWord(memory s node)=n2w 3 ->
has_word s(strlit "node")node ->has_word s top_key top ->has_word s(strlit "level")len ->has_word s(strlit "klen")len ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
has_word t(strlit "go")(n2w 0) /\has_word t top_key top /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\(forall a,w2n hp<=w2n a ->memory t a=memory s a).
Proof.
intros C Pool In Kind Nz Tag N Top Lev Len Empty Low Table E.
destruct(normal_delete_row_dispatch s s t node C (reached_root _ _) N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(EmptyU:memory u(node+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Away;[exact Empty| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate. }
pose proof(terminal_empty_branch_arm u z node len (Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate) Lev)(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate) N)EmptyU Run)as ->.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|split;[exact Pu|split;[exact Tu|]]].
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off]|split].
- apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Keep top_key top ltac:(discriminate)ltac:(discriminate)Top)].
- split;[exact Buf|intros a High;change(memory u a=memory s a)].
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
apply Away;intros ->;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzaa6.

Module Qzaa7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Import Qza7f.
Import Qz60f Qza91 Qza8d.
Theorem returning_terminal_row {F}(start s t:state 64 F) h hp live kinds node hdr top len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s top_key top ->has_word s(strlit "level")len ->has_word s(strlit "klen")len ->
memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\sponge_block_table t hdr /\
has_word t(strlit "go")(n2w 0) /\has_word t top_key top /\(forall a,scratchStart<=w2n a ->memory t a=memory s a).
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1d.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate) N)as Nu.
destruct(returning_terminal_branch start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r & Res & Own & T & High).
destruct(terminal_value_exit _ start u z h hp live kinds hdr node len Hit Pu In Kind Low Tu Nu Lv Ln NonU Run)as(a & _ & Call & Loc & _).
destruct(assignment_call _ _ _ _ _ Call)as(args & pc & ls & rt & rv & last & _ & _ & _ & Ez).
assert(Stay:forall k v,k<>strlit "res" ->has_word u k v ->has_word z k v).
{ intros k v Ne H;rewrite Ez;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
exists r;split;[apply leave_word;[discriminate|exact Res]|split;[exact Own|split;[exact T|split]]].
- apply leave_word;[discriminate|apply Stay;[discriminate|exact Off]].
- split;[apply leave_word;[discriminate|apply Stay;[discriminate|exact(Keep top_key top ltac:(discriminate)ltac:(discriminate)Top)]]|].
intros addr Up;change(memory z addr=memory s addr);rewrite High by exact Up.
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
apply Away;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzaa7.

Module Qzaa8.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza8b Qza90 Qza7f.
Import Qza9e Qza7a.
Theorem retained_terminal_branch {F}(start s t:state 64 F)h hp live kinds hdr node len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start delete_branch_arm s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->
has_word s(strlit "level")len ->has_word s(strlit "klen")len ->memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->
evaluate(delete_branch_arm,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In K Cap Low Table N Lv Len Non E Time.
destruct(terminal_branch_collapse _ start s t h hp live kinds hdr node len (path_code _ _(proj1 M)_ _ At) At Pool In K Low Table N Lv Len Non E)
as[(R & P & T & Buf & Frame)|(u & last & j & ret & Hit & Run & Small & Id & Node & P & T & Buf & Frame & End)].
- exists node,branch_block;split;[exact R|split;[left;reflexivity|]].
exists hp,live,kinds;split;[exact P|split;[exact In|split;[exact K|split;[auto|exact Buf]]]].
- assert(Tm:lower<=clock last)by(rewrite End in Time;exact Time).
destruct(retained_single_child start u last h hp live kinds hdr node j ret lower M B Prior Saved Hit P In K T Low Node Id Small Run Tm)as(r & k & -> & Path & Result).
exists r,k;rewrite End;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[right;exact Path|]].
eapply(retained_root_prefix s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End Qzaa8.

Module Qzaa9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Import Qza7f.
Import Qz60f Qza91 Qza8d.
Import Qz908 Qzaa8 Qza7a.
Theorem retained_terminal_row {F}(start s t:state 64 F) h hp live kinds node hdr top len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start erase_step s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s top_key top ->has_word s(strlit "level")len ->has_word s(strlit "klen")len ->
memory s(node+n2w 168)%w<>panSem.Word(n2w 0) ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\(k=branch_block \/path_block k) /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B Prior Saved At Pool In Kind Nz N Top Lev Len Non Cap Low Table E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 3)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1d.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(NonU:memory u(node+n2w 168)%w<>panSem.Word(n2w 0))by(rewrite Away;[exact Non| | |];intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate).
pose proof(Keep(strlit "level")len ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
pose proof(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate) N)as Nu.
destruct(retained_terminal_branch start u z h hp live kinds hdr node len lower M B Prior Saved Hit Pu In Kind Cap Low Tu Nu Lv Ln NonU Run Time)as(r & k & R & Kinds & Result).
exists r,k;split;[apply leave_word;[discriminate|exact R]|split;[exact Kinds|]].
eapply(retained_root_prefix s u _ h hp hp live kinds r k);[exact Buf|exact Result].
Qed.
End Qzaa9.

Module Qzaaa.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza95 Qzaa4 Qza7b Qza7c Qza92 Qz92f Qzaa5 Qzaa6 Qzaa7 Qzaa9.
Lemma same_pool_unwind_inputs {F}(s t:state 64 F)h hp live kinds hdr low fs r:
saved_stack_at s low fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
split_path_pool t h hp live kinds ->sponge_block_table t hdr ->live_child live r ->(r=n2w 0 \/kinds r<>hashed_block) ->
has_word t(strlit "res")r ->has_word t top_key(saved_top fs) ->(forall a,low<=w2n a ->memory t a=memory s a) ->
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) ->
saved_unwind_inputs t h hdr low fs.
Proof.
intros St F0 P T V K R Top High Buf;exists hp,live,kinds,r;split;[exact P|split;[exact T|split;[exact V|split;[exact K|split;[exact R|split;[exact Top|split;[exact(saved_stack_frame s t low fs St High)|]]]]]]].
eapply List.Forall_impl;[|exact F0];intros f Data;destruct f;cbn[saved_frame_data]in *;intuition.
Qed.
Theorem nonextension_chain_row {F}(start s t:state 64 F)h hp live kinds hdr key len fs node lev sp lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n hdr<=w2n h ->w2n hp<=w2n sp ->w2n hp<=scratchStart ->scratchStart<=w2n sp ->
reached Qz1d.entry_call start erase_step s ->saved_branch_cursor s h hp live kinds hdr key len fs node lev sp ->
branch_chain_end kinds node lev len ->(node<>n2w 0 ->kinds node<>extension_block) ->
evaluate(erase_step,s)=(None,t) ->lower<=clock t ->has_word t(strlit "go")(n2w 0) /\saved_unwind_inputs t h hdr(w2n sp)fs.
Proof.
intros M B Prior Saved Low Floor Cap Scratch At (Live & N & Lv & Fit & Go & Top & K & Len & Sp & St & P & T & Frames & Buf) End Other E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(node=n2w 0))as[->|Nz].
- pose proof(null_delete_row s t N E)as ->.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
exists hp,live,kinds,(n2w 0);split;[exact P|split;[exact T|split;[left;reflexivity|split;[left;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top|exact(conj St Frames)]]]]]].
- destruct Live as[Z|In];[contradiction|].
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag.
specialize(Other Nz);destruct(kinds node)eqn:Kind;[exfalso;apply(normal_delete_row_tag s t node C N Nz E);exact Tag| |contradiction|].
+ destruct(nested_leaf_delete_row s t h hp live kinds node hdr(saved_top fs) C P In Kind Nz Tag N Top Low T E)
as(Result & Pt & Tt & Off & TopT & Bf & High);split;[exact Off|].
assert(Lift:forall r,live_child live r ->(r=n2w 0 \/kinds r<>hashed_block) ->has_word t(strlit "res")r ->saved_unwind_inputs t h hdr(w2n sp)fs)by(intros r V V0 R;apply(same_pool_unwind_inputs s t h hp live kinds hdr(w2n sp)fs r St Frames Pt Tt V V0 R TopT);[intros;apply High;lia|exact Bf]).
destruct Result as[R|R];[apply(Lift node);[right;exact In|right;rewrite Kind;discriminate|exact R]|apply(Lift(n2w 0));[left;reflexivity|left;reflexivity|exact R]].
+ destruct End as[Z|[Ne|Eq]];[contradiction|congruence|subst lev].
destruct(decide(memory s(node+n2w 168)%w=panSem.Word(n2w 0)))as[Empty|Value].
* destruct(terminal_empty_branch_row s t h hp live kinds node hdr(saved_top fs)len C P In Kind Nz Tag N Top Lv Len Empty Low T E)as(R & Pt & Tt & Off & TopT & Bf & High).
assert(NotHash:kinds node<>hashed_block)by(rewrite Kind;discriminate).
split;[exact Off|apply(same_pool_unwind_inputs s t h hp live kinds hdr(w2n sp)fs node St Frames Pt Tt (or_intror In)(or_intror NotHash) R TopT);[intros;apply High;lia|exact Bf]].
* destruct(returning_terminal_row start s t h hp live kinds node hdr(saved_top fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r & R & _ & Tt & Off & TopT & High).
destruct(retained_terminal_row start s t h hp live kinds node hdr(saved_top fs)len lower M B Prior Saved At P In Kind Nz N Top Lv Len Value Cap Low T E Time)as(r2 & k & R2 & Tags & Root).
unfold has_word in R2;rewrite R in R2;injection R2 as <-.
destruct(retained_stack_data s t h hp live kinds r k fs Root Frames)as(nh & more & ks & Pt & Member & Rt & Fr).
split;[exact Off|exists nh,more,ks,r;split;[exact Pt|split;[exact Tt|split;[right;exact Member|split;[right;rewrite Rt;destruct Tags as[->|[->| ->]];discriminate|split;[exact R|split;[exact TopT|split;[apply(saved_stack_frame s t _ _ St);intros;apply High;lia|exact Fr]]]]]]]].
Qed.
End Qzaaa.

Module Qzaab.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza6c.
Import Qza97 Qza70 Qz37f.
Theorem installed_concat_buffers {F}(start s t:state 64 F) h hp live kinds hdr a b al bl v lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(function_body guestFn_nibbles_concat)s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
split_buffer s h hp live kinds a al ->split_buffer s h hp live kinds b bl ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->
let len:=n2w(w2n al+w2n bl) in let next:=heap_next hp len in
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next live kinds k l.
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time k l Borrow.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(delete_concat_arenas start s _ lower M B Prior Saved (proj2 delete_concat_sites)At ltac:(lia))as(base & fp & sp & Pointers & Order).
pose proof P as(_ & _ & _ & H & _);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as <-.
destruct(separated_nibble_data s h hp live kinds a al A)as(LA & NA);destruct(separated_nibble_data s h hp live kinds b bl D)as(LB & NB).
assert(Fit:w2n al+w2n bl+32<dimword 64)by(destruct Order as(_ & Cap & _);unfold scratchStart in Cap;change(dimword 64)with 18446744073709551616;destruct LA,LB;lia).
assert(Aw:has_word s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact La).
assert(Bw:has_word s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Lb).
destruct(concat_frame s t hp fp sp (w2n al)(w2n bl)v(path_code _ _(proj1 M)_ _ At)Pointers Order Aw Bw Fit Run)as(_ & _ & _ & Room & Around).
destruct Order as(_ & _ & _ & _ & _ & Al & _).
apply(growing_split_buffer s t h hp (heap_next hp(n2w(w2n al+w2n bl))) live kinds k l _ _ Al ltac:(lia) Run);[intros;apply Around;left;assumption|exact Borrow].
Qed.
End Qzaab.

Module Qzaac.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz37f Qz382 Qza73 Qz82e Qz345.
Import Qz172 Qza74 Qza87 Qz8f2 Qz385.
Import Qza9a Qza7a.
Theorem retained_leaf_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->has_word s(strlit "ck")(n2w 1) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp leaf_block.
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 1))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:has_word en(strlit "cat")cat)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:has_word en(strlit "cl")(al+bl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _ [?x;?y;?p;?n],_)=_=>exact(tail_retained_leaf start en last h hp live kinds x y p n cat(al+bl)%w ret M B Called Pool Buf Ptr Ln Choose)end.
Qed.
Theorem retained_extension_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->live child ->kinds child=extension_block ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 2) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\retained_path_root s t h hp live kinds hp extension_block.
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 2))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
assert(Vals:has_word en(strlit "cat")cat /\has_word en(strlit "cl")(al+bl)%w /\has_word en(strlit "nc")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1 & Length & Ch).
unfold ext in Run;destruct(returning_tail_data en u _ _ ret Run)as(vs & pc & ls & rt & z & Args & _).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;change(live_child live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>exact(tail_retained_extension start en u h hp live kinds x y z cat(al+bl)%w grand ret M B Hit Pool Buf Edges Cat1 Length Field Run)end.
Qed.
End Qzaac.

Module Qzaad.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza71 Qza74 Qz37f Qz382 Qz172 Qz345 Qza75.
Import Qza7a Qzaab Qzaac.
Theorem retained_finish_concat {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live child ->path_block(kinds child) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(trie_block_tag(kinds child)) ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\retained_path_root s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")sl /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In Kind Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
pose proof(installed_concat_buffers start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as Keep.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;assert(Room48:w2n child+48<=w2n hp)by(destruct Kind as[E1|E2];[rewrite E1 in Room|rewrite E2 in Room];cbn[trie_block_bytes]in Room;lia).
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz,Keep.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "sl")sl /\has_word en(strlit "nc")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Sc & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(concat_child_length en child bl Nc Domain Cell)as Read.
exists(heap_next hp(sl+bl)%w).
assert(Lift:retained_path_root en last h(heap_next hp(sl+bl)%w)live kinds (heap_next hp(sl+bl)%w)(kinds child) ->
retained_path_root s (leave_local s last(strlit "cat")) h hp live kinds (heap_next hp(sl+bl)%w)(kinds child)).
{ intros Post;apply(retained_root_prefix s en _ h hp(heap_next hp(sl+bl)%w)live kinds _ _);[exact Keep|exact Post]. }
destruct Kind as[Kind|Kind];rewrite Kind in Ck;cbn[trie_block_tag]in Ck.
- destruct(retained_leaf_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(R & Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
- destruct(retained_extension_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(R & Post).
split;[exact R|apply Lift;rewrite Kind;exact Post].
Qed.
End Qzaad.

Module Qzaae.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qzdb Qza76 Qz37f Qz382 Qz380 Qz82e Qz172.
Import Qzaad Qza7a Qza77.
Theorem retained_path_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn__delete_ext_finish)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->live child ->path_block(kinds child) ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\retained_path_root s t h hp live kinds r(kinds child).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold function_body in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(reached_skipped_guard _ _ _ _ _ _ At G)as At1;rewrite(skip_guard _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v & u & Read & _ & Site & Run & ->).
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as Tag.
assert(Cell:gas_cell s child 0=panSem.Word(trie_block_tag(kinds child))).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(list_field_value s(strlit "nc")child 0(trie_block_tag(kinds child))v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(trie_block_tag(kinds child)))s)in *.
assert(Fields:has_word en(strlit "ck")(trie_block_tag(kinds child)) /\has_word en(strlit "nc")child /\has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K & Ch & Sg & Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(rewrite(branch_guard _ _ _ _ K);destruct Kind as[->| ->];reflexivity).
pose proof(reached_skipped_guard _ _ _ _ _ _ Site G3)as Skip3;pose proof(reached_skipped_guard _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(skip_guard _ _ _ _ G3),(skip_guard _ _ _ _ G0)in Run.
exact(retained_finish_concat start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End Qzaae.

Module Qzaaf.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz922 Qz4c Qz40c Qz91f.
Import Qz926 Qz9ed.
Theorem framed_pool_extension_attachment (track:bool) {F}(s t:state 64 F) h hp live kinds hdr node child a rhs:
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->live_child live child ->
(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
eval s a=Some(ValWord(node+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool In Kind Ch Table Low A V E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & Graph & _).
destruct(store_keeps_bindings _ _ _ _ E)as(_ & G).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
pose proof(Above node In)as Lo;pose proof(store_extension_child_graph s t(w2n hp)kinds live node child a rhs ltac:(lia) Blocks Graph In Kind Ch A V E)as Post.
destruct(stored_word s t a rhs _ _ A V E)as(_ & _ & Away).
assert(W:writes_within(node_changed node [48])(memory s)(memory t)).
{ intros addr Outside;apply Away;intros ->;apply Outside;exists 48;cbn;auto. }
assert(Off:forall i,List.In i [48] ->i+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->i<>32 /\i<>40)).
{ intros i [<-|[]];rewrite Kind;cbn;intuition discriminate. }
destruct(pool_node_change s t h hp live kinds node [48] _ Pool In Off E G Post W)as(P & Buf).
split;[exact P|split].
- apply((transport_index_table_frame track) s t hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros addr _ Bound;apply Away;intros ->;rewrite frame_slot_offset in Bound by lia;lia.
- split;[exact Buf|intros addr High;apply Away;intros ->;rewrite frame_slot_offset in High by lia;lia].
Qed.
Definition pool_extension_attachment {F} := @framed_pool_extension_attachment true F.
End Qzaaf.

Module Qzab0.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz8c Qz131 Qz49 Qz37b Qza1 Qz199 Qz4c Qzaaf Qz380 Qz37f Qz60.
Import Qza7a.
Theorem retained_branch_finish_body {F}(s t:state 64 F) h hp live kinds hdr node child v:
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->live child ->kinds child=branch_block ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "node")node ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->
v=ValWord node /\retained_path_root s t h hp live kinds node extension_block /\sponge_block_table t hdr /\(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros Pool Parent Kind In Branch NZ Low Table Node Child E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as T;rewrite Branch in T.
assert(Tag:memory s child=panSem.Word(n2w 3))by(destruct(memory s child)as[w];change(w=n2w 3)in T;subst;reflexivity).
assert(G:eval s(Cmp asm.Equal (Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _) eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold function_body in E;cbn [guestFn__delete_ext_finish body] in E;rewrite(skip_guard _ _ _ s G) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (vck & u & Read & Body & ->).
change(eval s (panLang.Load One (increment (strlit "nc") (n2w 0)))=Some vck) in Read.
cbn [eval] in Read;rewrite(increment_eval s (strlit "nc") child (n2w 0) Child) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as <-.
set(entry:=set_var (strlit "ck") (ValWord(n2w 3)) s) in *.
assert(K:has_word entry (strlit "ck") (n2w 3) /\ has_word entry (strlit "node") node /\ has_word entry (strlit "nc") child)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as (Ck & Nd & Nc).
assert(G3:eval entry(Cmp asm.Equal (Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1))) by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _) _,_)=_=>pose proof(guarded_return _ p _ entry u v G3 eq_refl Body) as R end.
lazymatch type of R with evaluate(Seq ?p _ ,_)=_=>assert(NR:forall (a b:state 64 F) w,evaluate(p,a)<>(Some(panSem.Return w),b)) by
(intros a b w S;exact(falls_through_sound p eq_refl _ _ _ S)) end.
destruct(seq_return_after _ _ _ _ _ NR R) as (z & Write & Ret).
destruct(pool_extension_attachment entry z h hp live kinds hdr node child (increment(strlit "node")(n2w 48)) (Var Local(strlit "nc")) Pool Parent Kind (or_intror In) Table Low (increment_eval _ _ _ _ Nd) Nc Write)as(P & Tz & Keep & High).
destruct(store_keeps_bindings _ _ _ _ Write)as(Loc & _).
assert(Nz:has_word z(strlit "node")node)by(unfold has_word;rewrite Loc;exact Nd).
destruct(returned_cached_local z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|split;[exists hp,live,kinds;split;[exact P|split;[exact Parent|split;[exact Kind|split;[auto|exact Keep]]]]|exact(conj Tz High)]].
Qed.
End Qzab0.

Module Qzab1.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz37f Qz380 Qz38a Qz389.
Lemma null_extension_finish {F}(s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "fnode")node ->has_word s(strlit "res")(n2w 0) ->evaluate(ext_finish,s)=(None,t) ->
has_word t(strlit "res")(n2w 0) /\memory t=memory s /\globals t=globals s.
Proof.
intros C N R E.
destruct(assignment_call _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)ext_args=Some args) in Args;unfold ext_args in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(named "fnode")=Some(ValWord node)) in N;change(eval s(named "res")=Some(ValWord(n2w 0))) in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _)) as [seg|] eqn:Seg;try discriminate Args;destruct(eval s saved_slot) as [sl|] eqn:Len;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Ids:has_word entry(strlit "node")node /\ has_word entry(strlit "nc")(n2w 0) /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)
by (unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as (Nd & Ch & Vl).
destruct(delete_empty_child entry z rv Ch Run)as(-> & Mem & G).
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Mem G)].
Qed.
End Qzab1.

Module Qzab2.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz60 Qz78 Qzab1 Qz37c Qz38a Qz86a.
Lemma returning_extension_guard {F}(s:state 64 F) q w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word(n2w 2) ->
eval s frame_kind_guard=Some(ValWord w) ->w=n2w 1.
Proof.
intros T Cell G;unfold frame_kind_guard in G.
set(e:=panLang.Load One(increment top_key(n2w 16)))in G.
cbn[eval]in G;fold e in G;destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R)in G;injection G as <-;reflexivity.
Qed.
Lemma null_extension_pop {F}(s t:state 64 F) q parent node seg sl:
code s=guest_table ->has_word s top_key q ->has_word s(strlit "res")(n2w 0) ->
holds(extension_record_words q parent node seg sl)(memory s) ->evaluate(erase_unwind,s)=(None,t) ->
has_word t top_key parent /\has_word t(strlit "res")(n2w 0) /\memory t=memory s /\globals t=globals s.
Proof.
intros C Top Res Words E;rewrite unwind_code in E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E)as(v & z & Read & _ & Tail & ->).
assert(R:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(frame_load_value s q 8 node v Top R Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in *.
destruct(seq_done _ _ _ _ Tail)as(mid & Finish & Pop).
assert(Et:has_word entry top_key q)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Er:has_word entry(strlit "res")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Res).
assert(En:has_word entry(strlit "fnode")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tm:has_word mid top_key q)by(unfold has_word;rewrite(framed_sound top_key unwind_finish eq_refl _ _ _ Finish I);exact Et).
rewrite unwind_branches,evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval entry frame_kind_guard)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(returning_extension_guard entry q w Et (Words 16(n2w 2)ltac:(cbn;tauto)) G)as ->.
change(evaluate(ext_finish,entry)=(None,mid))in Finish.
destruct(null_extension_finish entry mid node C En Er Finish)as(Rm & Mem & Globals).
destruct(assignment_state _ _ _ _ Pop)as(v & ReadPop & ->).
assert(Parent:memory mid(q+n2w 0)%w=panSem.Word parent)by(rewrite Mem;apply(Words 0 parent);cbn;tauto).
pose proof(frame_load_value mid q 0 parent v Tm Parent ReadPop)as ->.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rm]|exact(conj Mem Globals)].
Qed.
End Qzab2.

Module Qzab3.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz37f Qz382 Qza73 Qz82e Qz345.
Import Qz172 Qza74 Qza87 Qz8f2 Qz385.
Theorem extension_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->live child ->kinds child=extension_block ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 2) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat In Kind Nc Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 2))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq(If ?g ?p _)_,_)=_=>set(ext:=p)in * end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in Choose.
destruct(evaluate(ext,en))as[[r|]u]eqn:Run;[injection Choose as -> <-|exfalso;exact(tail_never_normal _ _ _ _ Run)].
assert(Vals:has_word en(strlit "cat")cat /\has_word en(strlit "cl")(al+bl)%w /\has_word en(strlit "nc")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Vals as(Cat1 & Length & Ch).
unfold ext in Run;destruct(returning_tail_data en u _ _ ret Run)as(vs & pc & ls & rt & z & Args & _).
change(extra.OPT_MMAP(eval en)[named "cat";named "cl";panLang.Load One(increment(strlit "nc")(n2w 48))]=Some vs)in Args.
change(eval en(named "cat")=Some(ValWord cat))in Cat1;change(eval en(named "cl")=Some(ValWord(al+bl)%w))in Length;cbn[extra.OPT_MMAP]in Args;rewrite Cat1,Length in Args.
destruct(eval en(panLang.Load One _))as[val|]eqn:Field;try discriminate Args.
destruct(memory en(child+n2w 48)%w)as[grand]eqn:Cell.
pose proof(list_field_value en(strlit "nc")child 48 grand val Ch Cell Field)as ->.
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct(Graph child In)as(_ & Edges);rewrite Kind in Edges;change(live_child live(theWord(memory en(child+n2w 48)%w)))in Edges;rewrite Cell in Edges.
lazymatch type of Run with evaluate(panLang.Call None _ [?x;?y;?z],_)=_=>exact(tail_returning_extension start en u h hp live kinds hdr x y z cat(al+bl)%w grand ret M B Hit Pool Buf Low Table Edges Cat1 Length Field Run)end.
Qed.
End Qzab3.

Module Qzab4.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza71 Qza74 Qz345 Qza75.
Import Qzdb Qza76 Qz382 Qz380 Qz82e Qz172.
Import Qz389 Qz6d3 Qz37f.
Import Qz60 Qz78 Qzab1 Qz37c Qz38a Qz86a.
Import Qzab2.

Import Qzab3 Qza77.
Theorem extension_concat_arm {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live child ->kinds child=extension_block ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 2) ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")sl /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In (or_intror Kind) Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(n2w 2) /\has_word en(strlit "sl")sl /\has_word en(strlit "nc")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Sc & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(concat_child_length en child bl Nc Domain Cell)as Read.
destruct(extension_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl child ret M B Next Pz New Low Tz Out In Kind Nc Ck Sc Read Tail)as(V & Own & T & Final).
exists(heap_next hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.

Theorem surviving_extension_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn__delete_ext_finish)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->live child ->kinds child=extension_block ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold function_body in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(reached_skipped_guard _ _ _ _ _ _ At G)as At1;rewrite(skip_guard _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v & u & Read & _ & Site & Run & ->).
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:gas_cell s child 0=panSem.Word(n2w 2)).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(list_field_value s(strlit "nc")child 0(n2w 2)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 2))s)in *.
assert(Fields:has_word en(strlit "ck")(n2w 2) /\has_word en(strlit "nc")child /\has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K & Ch & Sg & Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(reached_skipped_guard _ _ _ _ _ _ Site G3)as Skip3;pose proof(reached_skipped_guard _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(skip_guard _ _ _ _ G3),(skip_guard _ _ _ _ G0)in Run.
exact(extension_concat_arm start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End Qzab4.

Module Qzab5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.
Import Qzaae Qzab0 Qza7a Qzab4.
Theorem retained_extension_finish_call {F}(start s t:state 64 F) h hp live kinds hdr q parent node seg sl child lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start ext_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live node ->kinds node=extension_block ->live child ->kinds child<>hashed_block ->child<>n2w 0 ->w2n hp<=scratchStart ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "fnode")node ->has_word s(strlit "res")child ->has_word s top_key q ->holds(extension_record_words q parent node seg sl)(memory s) ->
evaluate(ext_finish,s)=(None,t) ->lower<=clock t ->
exists r k,has_word t(strlit "res")r /\path_block k /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf Parent PK In NotHash Nz Cap Low Table N R Top Words E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C;pose proof(assigned_call_clock _ _ _ _ _ E)as Tick.
destruct(assignment_call _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & Args & L & Run & ->).
pose proof Args as Args0.
change(extra.OPT_MMAP(eval s)ext_args=Some args) in Args;unfold ext_args in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(named "fnode")=Some(ValWord node)) in N;change(eval s(named "res")=Some(ValWord child)) in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _)) as [path|] eqn:Seg;try discriminate Args;destruct(eval s saved_slot) as [vallen|] eqn:Len;try discriminate Args;injection Args as <-.
pose proof(frame_load_value s q 24 seg path Top (Words 24 seg ltac:(cbn;tauto)) Seg)as ->.
pose proof(frame_load_value s q 32 sl vallen Top (Words 32 sl ltac:(cbn;tauto)) Len)as ->.
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);do 1 eexists;split;[exact Args0|split;[exact L|exact Tick]]]. }
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "nc")child /\has_word entry(strlit "seg")seg /\has_word entry(strlit "sl")sl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(Ch & S & Sl).
assert(Nd:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Out:exists r k,rv=ValWord r /\path_block k /\retained_path_root entry z h hp live kinds r k /\sponge_block_table z hdr /\(forall a,scratchStart<=w2n a ->memory z a=memory s a)).
{ destruct(decide(kinds child=branch_block))as[Branch|Other].
- destruct(retained_branch_finish_body entry z h hp live kinds hdr node child rv Pool Parent PK In Branch Nz Low Table Nd Ch Run)as(V & P & T & H).
exists node,extension_block;split;[exact V|split;[right;reflexivity|split;[exact P|split;[exact T|intros;apply H;lia]]]].
- assert(Path:path_block(kinds child))by(destruct(kinds child);unfold path_block;intuition congruence).
destruct(retained_path_finish_body start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In Path Nz Low Table S Sl Ch Run Time)as(r & V & P).
assert(O:exists r0,rv=ValWord r0 /\path_returned_root z h r0 /\sponge_block_table z hdr /\(forall a,scratchStart<=w2n a ->memory z a=memory entry a)).
{ destruct Path as[K|K];[exact(surviving_leaf_finish_body start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)|exact(surviving_extension_finish_body start entry z h hp live kinds hdr seg sl child rv lower M B Prior Saved Site Pool Buf In K Nz Low Table S Sl Ch Run Time)]. }
destruct O as(r0 & _ & _ & T & High);exists r,(kinds child);exact(conj V(conj Path(conj P(conj T High)))). }
destruct Out as(r & k & -> & Kind & P & T & Mem).
exists r,k;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Kind(conj P(conj T Mem)))].
Qed.
End Qzab5.

Module Qzab6.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qza92 Qzaa4 Qza7a Qzab5 Qzab2 Qz78 Qz37c Qz60.
Theorem saved_extension_unwind_step {F}(start s t:state 64 F)h hdr low q node seg sl fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->reached Qz1d.entry_call start erase_unwind s ->
(forall hp, FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart) ->
saved_unwind_inputs s h hdr low(saved_extension q node seg sl::fs) ->evaluate(erase_unwind,s)=(None,t) ->lower<=clock t ->
saved_unwind_inputs t h hdr low fs.
Proof.
intros M B Prior Saved Low Floor At Limit (hp & live & kinds & child & Pool & T & Valid & Good & R & Top & Stack & Frames) E Time.
inversion Frames as[|? ? Data Rem];subst;destruct Data as(In & Kind & Buf).
pose proof Stack as(_ & _ & _ & Words & _);pose proof(path_code _ _(proj1 M)_ _ At)as C;change(has_word s top_key q)in Top.
destruct(decide(child=n2w 0))as[->|Nz].
- destruct(null_extension_pop s t q(saved_top fs)node seg sl C Top R Words E)as(TopT & Res & Mem & G).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Be & _);destruct(split_read_frame s t h hp live kinds Mem G Dom Be)as(Pt & Bt).
exists hp,live,kinds,(n2w 0);split;[exact(Pt Pool)|split;[apply(sponge_block_table_frame s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|split;[left;reflexivity|split;[left;reflexivity|split;[exact Res|split;[exact TopT|split]]]]]].
+ apply(saved_stack_frame s t _ _ (saved_stack_tail s low _ fs Stack));intros;rewrite Mem;reflexivity.
+ eapply List.Forall_impl;[|exact Rem];intros f D;destruct f;cbn[saved_frame_data]in *;intuition.
- destruct Valid as[Bad|Ch];[contradiction|];destruct Good as[Bad|NotHash];[contradiction|].
rewrite unwind_code in At,E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & Site & Body & ->).
assert(Cell:memory s(q+n2w 8)%w=panSem.Word node)by(apply(Words 8 node);cbn;tauto).
pose proof(frame_load_value s q 8 node v Top Cell Read)as ->;set(en:=set_var(strlit "fnode")(ValWord node)s)in *.
assert(Args:has_word en top_key q /\has_word en(strlit "fnode")node /\has_word en(strlit "res")child)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(Te & N & Re);destruct(seq_done _ _ _ _ Body)as(mid & Finish & Pop).
assert(Tm:has_word mid top_key q)by(unfold has_word;rewrite(framed_sound top_key unwind_finish eq_refl _ _ _ Finish I);exact Te).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Test.
rewrite unwind_branches in Test,Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
destruct(eval en frame_kind_guard)as[[[w]| |]|]eqn:G;try discriminate Finish.
pose proof(returning_extension_guard en q w Te(Words 16(n2w 2)ltac:(cbn;tauto))G)as ->.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Hit.
pose proof Pool as(_ & _ & _ & Hp & _);pose proof(evaluate_clock _ _ _ _ Pop)as End;change(lower<=clock z)in Time.
destruct(retained_extension_finish_call start en mid h hp live kinds hdr q(saved_top fs)node seg sl child lower M B Prior Saved Hit Pool Buf In Kind Ch NotHash Nz (Limit hp Hp) Low T N Re Te Words Finish ltac:(lia))as(r & k & Rm & Path & Root & Tab & High).
assert(Sm:saved_stack_at mid low(saved_extension q node seg sl::fs))by(apply(saved_stack_frame s mid _ _ Stack);intros;apply High;lia).
destruct(pop_saved_trie_frame mid z low(saved_extension q node seg sl)fs r Sm Tm Rm Pop)as(Tz & Rz & Sz & Mem & Globals).
destruct(retained_stack_data en mid h hp live kinds r k fs Root Rem)as(nh & more & ks & Pm & Member & K & Fr).
pose proof(evaluate_invariants _ _ _ _ Pop)as(Dom & _ & Be & _);destruct(split_read_frame mid z h nh more ks Mem Globals Dom Be)as(Pz & Bz).
exists nh,more,ks,r;split;[exact(Pz Pm)|split;[apply(sponge_block_table_frame mid _ hdr hdr Tab(N.le_refl _));[rewrite <-Globals;reflexivity|exact Dom|intros;rewrite <-Mem;reflexivity]|split;[right;exact Member|split;[right;rewrite K;destruct Path as[->| ->];discriminate|split;[apply leave_word;[discriminate|exact Rz]|split;[apply leave_word;[discriminate|exact Tz]|split;[exact Sz|]]]]]]].
eapply List.Forall_impl;[|exact Fr];intros f D;destruct f;cbn[saved_frame_data]in *;intuition.
apply Bz;assumption.
Qed.
End Qzab6.

Module Qzab7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz309 Qz54c.
Import Qz92d Qza2b Qz9ed.
Import Qz903 Qz881 Qz30a Qz4d Qz51.
Import Qza2c.
Theorem extension_prefix_saved_view {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start delete_prefix_binding s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(delete_prefix_binding,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->has_word s k w ->has_word t k w) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
push_cursor u parent key level len /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\memory u=memory s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\evaluate(allocating_push true,u)=(None,z) /\t=leave_local s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Enter & Run & _ & Site & Arm & ->).
pose proof(path_code _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(normal_bind_clock _ _ _ _ _ _ _ E)as Tick.
assert(Call:Qz7e.entry_call s(strlit "common_prefix_length")insertion_prefix_args pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(insertion_matched_prefix s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl & -> & Bsl & Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(split_read_frame s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE)as(P & _).
assert(T:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u delete_match_guard=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,delete_match_guard;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then (n2w 1:word 64) else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold extension_choice in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(take_true _ _ _ _ Guard)in Arm.
assert(Nu:has_word u(strlit "node")node)by exact N.
rewrite(assign_from_word _ _ _ _ _ Nu Arm);left.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply leave_word;[congruence|];unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(take_false _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|split;[exact S|split;[exact L|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact D|split;[exact BE|auto]]]]]]]]]].
Qed.
End Qzab7.

Module Qzab8.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Definition ext_delete_arm:=match kind_dispatch with If _ _ (If _ arm _) =>arm|_=>panLang.Skip end.
Import Qzab7 Qza6b.
Theorem extension_arm_saved_view {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start ext_delete_arm s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(memory t=memory s /\globals t=globals s /\has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k w,List.In k [strlit "go";strlit "top"] ->has_word s k w ->has_word t k w)) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u parent key level len /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\memory u=memory s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\evaluate(allocating_push true,u)=(None,z) /\after_extension_push z t).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & At1 & R1 & ->).
pose proof(node_field_value s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:has_word a(strlit "node")node)by exact Nd.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 R1)as(v & mid & Read2 & Site & Run & ->).
pose proof(node_field_value a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
change(reached origin start delete_prefix_binding en)in Site.
assert(S:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "node")node /\has_word en(strlit "key")key /\has_word en(strlit "level")level /\has_word en(strlit "klen")len).
{ unfold en,a,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S & L & N & X & Y & Z).
destruct(extension_prefix_saved_view start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R & Mem & Gl & P & T & Keep)|(Fit & u & last & A & P & T & N' & Cursor & Su & Lu & Mem & Gl & D & BE & Call & ->)].
- left;split;[exact Mem|split;[exact Gl|]];split;[repeat(apply leave_word;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w [<-|[<-|[]]] W;repeat(apply leave_word;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last].
assert(Post:after_extension_push last (leave_local s (leave_local a (leave_local en last(strlit "pl"))(strlit "sl"))(strlit "seg")))by(repeat(apply after_push_leave;[cbn;tauto|]);apply after_push_self).
exact(conj A(conj P(conj T(conj N'(conj Cursor(conj Su(conj Lu(conj Mem(conj Gl(conj D(conj BE(conj Call Post)))))))))))).
Qed.
End Qzab8.

Module Qzab9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qza95 Qza7d Qz8a2.
Theorem saved_extension_descent {F}(start s t:state 64 F)h hp live kinds hdr key len node level seg sl sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(allocating_push true)s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live node ->kinds node=extension_block ->split_buffer s h hp live kinds seg sl ->split_buffer s h hp live kinds key len ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->push_cursor s(saved_top fs)key level len ->
w2n level+w2n sl<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->evaluate(allocating_push true,s)=(None,t) ->lower<=clock t ->
exists q,saved_branch_cursor t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool Table Low In Kind Buf Key N S L (Top & K & Lv & Len) Bound Sp Stack Frames E Time.
destruct(reached_saved_trie_push start s t(push_extension_data node seg sl)h hp live kinds hdr sp fs lower M B Prior Saved At Pool Table Low Sp Top Stack Frames(conj N(conj S L))(conj In(conj Kind Buf))E Time)as(q & T & Go & G & Floor & Room & St & P & Tab & Data & Keep).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(delete_push_arena_observer start s (allocating_push true) lower M B Prior Saved eq_refl At ltac:(lia))as(base & fp & sp0 & (Heap & Fp & Sp0) & O).
rewrite Hp in Heap;injection Heap as <-;rewrite Sp in Sp0;injection Sp0 as <-.
destruct O as(_ & Hcap & Fcap & Space & _);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
pose proof(allocated_ext_selects_child s t node seg sl(saved_top fs)sp fp(path_code _ _(proj1 M)_ _ At)Sp Fp Space Top N S L ltac:(lia) E)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
pose proof(ext_push_level s t level sl Lv L E)as Level.
assert(Sum:w2n(level+sl)%w=w2n level+w2n sl)by(rewrite <-(n2w_w2n sl)at 1;apply frame_slot_offset;pose proof(w2n_lt len);lia).
assert(Stay:forall k w,framed k(allocating_push true)=true ->has_word s k w ->has_word t k w)by(intros k w Frame V;unfold has_word;rewrite(framed_sound k _ Frame _ _ _ E I);exact V).
exists q;split;[exact Edge|split;[exact Child|split;[exact Level|split;[lia|split;[exact Go|split;[exact T|split;[exact(Stay (strlit "key") key eq_refl K)|split;[exact(Stay (strlit "klen") len eq_refl Len)|]]]]]]]].
split;[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj St(conj P(conj Tab(conj Data(Keep _ _ Key)))))].
Qed.
End Qzab9.

Module Qzaba.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qza95 Qza6b.
Lemma after_push_cursor {F}(s t:state 64 F)h hp live kinds hdr key len fs node level sp:
after_extension_push s t ->saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
saved_branch_cursor t h hp live kinds hdr key len fs node level sp.
Proof.
intros (State & Loc)(In & Nd & Lv & Le & Go & Top & K & Len & Sp & Stack & Pool & Tab & Frames & Buf).
assert(W:forall k w,~List.In k extension_temporaries ->has_word s k w ->has_word t k w)by(intros k w Ne H;unfold has_word;rewrite Loc by exact Ne;exact H).
split;[exact In|split;[apply W;[cbn;intuition discriminate|exact Nd]|split;[apply W;[cbn;intuition discriminate|exact Lv]|split;[exact Le|split;[apply W;[cbn;intuition discriminate|exact Go]|split;[apply W;[cbn;intuition discriminate|exact Top]|split;[apply W;[cbn;intuition discriminate|exact K]|split;[apply W;[cbn;intuition discriminate|exact Len]|]]]]]]]].
rewrite State at 1;split;[exact Sp|]. rewrite State;exact(conj Stack(conj Pool(conj Tab(conj Frames Buf)))).
Qed.
End Qzaba.

Module Qzabb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qza95 Qzab8 Qzab9 Qzaba Qza75 Qza92 Qza7d.
Theorem saved_extension_arm {F}(start s t:state 64 F)h hp live kinds hdr key len node level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start ext_delete_arm s ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->has_word s(strlit "node")node ->has_word s(strlit "go")(n2w 0) ->
push_cursor s(saved_top fs)key level len ->w2n level<=w2n len ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->evaluate(ext_delete_arm,s)=(None,t) ->lower<=clock t ->
(has_word t(strlit "go")(n2w 0) /\saved_unwind_inputs t h hdr(w2n sp)fs) \/
exists q seg sl,saved_branch_cursor t h hp live kinds hdr key len(saved_extension q node seg sl::fs)(theWord(memory s(node+n2w 48)%w))(level+sl)%w q.
Proof.
intros M B Prior Saved At Pool T Low In Kind Key Nd Off (Top & K & Lv & Len) Bound Sp Stack Frames E Time.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
destruct(extension_arm_saved_view start s t h hp live kinds hdr node seg sl key level len(saved_top fs)(proj1 M)At Pool T Nd Seg Sl K Lv Len Top E)as[(Mem & Gl & R & P & Tab & Loc)|(Fit & u & z & Hit & P & Tab & N & Cursor & S & L & Mem & Gl & D & BE & Run & Post)].
- pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(_ & Buf).
left;split;[apply Loc;[cbn;tauto|exact Off]|exists hp,live,kinds,node].
split;[exact P|split;[exact Tab|split;[right;exact In|split;[right;rewrite Kind;discriminate|split;[exact R|split;[apply Loc;[cbn;tauto|exact Top]|split]]]]]].
+ apply(saved_stack_frame s t _ _ Stack);intros;rewrite Mem;reflexivity.
+ eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[saved_frame_data]in *;intuition.
- destruct(split_read_frame s u h hp live kinds Mem Gl D BE)as(_ & Buf).
assert(StackU:saved_stack_at u(w2n sp)fs)by(apply(saved_stack_frame s u _ _ Stack);intros;rewrite Mem;reflexivity).
assert(FramesU:List.Forall(saved_frame_data u h hp live kinds)fs)by(eapply List.Forall_impl;[|exact Frames];intros f H;destruct f;cbn[saved_frame_data]in *;intuition).
assert(Old:split_buffer s h hp live kinds seg sl)by(apply(pool_stored_buffer s h hp live kinds node seg sl Pool In);[right;exact Kind|exact Seg|exact Sl]).
rewrite word_sub_w2n in Fit by(apply WORD_LS;lia).
pose proof(proj1 Post)as St;assert(TimeZ:lower<=clock z)by(rewrite St in Time;exact Time).
destruct(saved_extension_descent start u z h hp live kinds hdr key len node level seg sl sp fs lower M B Prior Saved Hit P Tab Low In Kind(Buf _ _ Old)(Buf _ _ Key)N S L Cursor ltac:(lia) ltac:(rewrite Gl;exact Sp) StackU FramesU Run TimeZ)as(q & Cur).
right;exists q,seg,sl;apply(after_push_cursor z t _ _ _ _ _ _ _ _ _ _ _ Post);rewrite Mem in Cur;exact Cur.
Qed.
End Qzabb.

Module Qzabc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Import Qz9ed Qz7 Qz46 Qz8d4.
Import Qz92d Qz935 Qza54 Qza55.
Import Qza7f.
Import Qz60f Qza91 Qza8d.
Import Qza7b Qza7c Qza7e Qza92 Qz427 Qz908.
Import Qzabb Qzaba Qza95 Qzaa4 Qza6b.
Theorem saved_extension_row {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start erase_step s ->live node ->kinds node=extension_block ->node<>n2w 0 ->
w2n hdr<=w2n h ->w2n hp<=w2n sp ->saved_branch_cursor s h hp live kinds hdr key len fs node level sp ->
evaluate(erase_step,s)=(None,t) ->lower<=clock t ->
(has_word t(strlit "go")(n2w 0) /\saved_unwind_inputs t h hdr(w2n sp)fs) \/
exists q seg sl child,saved_branch_cursor t h hp live kinds hdr key len(saved_extension q node seg sl::fs)child(level+sl)%w q.
Proof.
intros M B Prior Saved At In Kind Nz Low HeapBelow (_ & N & Lev & Bound & Go & Top & Key & Len & Sp & Stack & Pool & Table & Frames & KeyBuf) E Time.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(normal_delete_row_dispatch start s t node (proj1 M) At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(delete_dispatch_pool_table s u h hp live kinds hdr node C N Pool In Low Table Path)as(K & Off & Pu & Tu & Buf & Keep).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
rewrite Tag in K;pose proof(branch_guard u _ (n2w 2)(n2w 1)K)as T1;pose proof(branch_guard u _ (n2w 2)(n2w 2)K)as T2.
let p:=eval hnf in kind_dispatch in change(evaluate(p,u)=(None,z))in Run;change(reached Qz1d.entry_call start p u)in Site.
lazymatch type of Run with evaluate(If ?g ?l (If ?f ?m ?n),_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g l (If f m n) u _ T1))as Other;pose proof(reached_child _ _ _ _ _ _ Other(branch_run f m n u _ T2))as Hit end.
rewrite(take_false _ _ _ _ T1),(take_true _ _ _ _ T2)in Run.
destruct(dispatch_trace s u node C N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node)))u node C (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
pose proof(Keep(strlit "level")level ltac:(discriminate)ltac:(discriminate) Lev)as Lv.
pose proof(Keep(strlit "klen")len ltac:(discriminate)ltac:(discriminate) Len)as Ln.
assert(SpU:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
{ pose proof(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 6) invalidate_site eq_refl (dispatch_locals s(theWord(memory s node))) u None C W)as G;rewrite G;exact Sp. }
pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
assert(Su:saved_stack_at u(w2n sp)fs).
{ apply(saved_stack_frame s u _ _ Stack);intros a Up;apply Away;intros ->;rewrite frame_slot_offset in Up by(pose proof(w2n_lt hp);lia);lia. }
assert(Fu:List.Forall(saved_frame_data u h hp live kinds)fs).
{ eapply List.Forall_impl;[|exact Frames];intros f D;destruct f;cbn[saved_frame_data]in *;intuition. }
destruct(saved_extension_arm start u z h hp live kinds hdr key len node level sp fs lower M B Prior Saved Hit Pu Tu Low In Kind(Buf _ _ KeyBuf)
(Keep(strlit "node")node ltac:(discriminate)ltac:(discriminate)N) Off
(conj(Keep top_key _ ltac:(discriminate) ltac:(discriminate)Top)(conj(Keep(strlit "key")key ltac:(discriminate) ltac:(discriminate) Key)(conj Lv Ln))) Bound SpU Su Fu Run Time)as[(Stop & hp1 & more & ks & r & P & T & V & Good & R & TopZ & Sz & Data)|(q & seg & sl & Cur)].
- left;split;[apply leave_word;[discriminate|exact Stop]|exists hp1,more,ks,r].
split;[exact P|split;[exact T|split;[exact V|split;[exact Good|split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact TopZ]|exact(conj Sz Data)]]]]]].
- right;exists q,seg,sl,(theWord(memory u(node+n2w 48)%w));eapply after_push_cursor;[apply after_push_leave;[cbn;tauto|apply after_push_self]|exact Cur].
Qed.
End Qzabc.

Module Qzabd.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza95 Qzaaa Qzaa4 Qza7b Qza7c Qza6c Qz78.
Import Qzabc.
Theorem descend_saved_stack {F}(start:state 64 F)h hp live kinds hdr key len lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->w2n hdr<=w2n h ->
forall initial mid initial_fs n l ptr,reached Qz1d.entry_call start erase_loop initial ->evaluate(erase_loop,initial)=(None,mid) ->lower<=clock mid ->
saved_branch_cursor initial h hp live kinds hdr key len initial_fs n l ptr ->
exists low fs,scratchStart<=low /\saved_unwind_inputs mid h hdr low fs.
Proof.
intros M B Prior Saved Low initial;remember(clock initial)as fuel eqn:Clock;revert initial Clock.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros initial -> mid initial_fs n l ptr Begin E Time C0.
destruct(follow_branch_chain start h hp live kinds hdr key len lower M B Prior Saved Low initial mid initial_fs n l ptr Begin E Time C0)as(s & extra & node & lev & sp & At & Loop & Cur & End & _ & Down & _).
set(fs:=extra++initial_fs)in *.
pose proof(evaluate_clock _ _ _ _ Loop)as Cs.
pose proof Cur as(_ & _ & _ & _ & Go & _ & _ & _ & Sp & _ & Pool & _).
destruct(delete_concat_arenas start s erase_loop lower M B Prior Saved(proj1 delete_concat_sites) At ltac:(lia))as(base & fp & scratch & (Heap & _ & S) & _ & Cap & Fp & SpLo & _).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-;rewrite Sp in S;injection S as <-.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
unfold erase_loop in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord bool_decide]in Loop;destruct(clock s=?0)eqn:Tick;[discriminate Loop|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Loop.
assert(Site:reached Qz1d.entry_call start erase_step(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
destruct(evaluate(erase_step,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate Loop.
- pose proof(evaluate_clock _ _ _ _ Loop)as Cu.
assert(Done:has_word u(strlit "go")(n2w 0) ->saved_unwind_inputs u h hdr(w2n sp)fs ->exists low frames,scratchStart<=low /\saved_unwind_inputs mid h hdr low frames).
{ intros Off Ready;assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite Stop in Loop;injection Loop as ->;exists(w2n sp),fs;split;[lia|exact Ready]. }
destruct(classic(node<>n2w 0 /\kinds node=extension_block))as[(Nz & Kind)|Other].
+ pose proof(proj1 Cur)as Live;destruct Live as[Z|In];[contradiction|].
destruct(saved_extension_row start(dec_clock s)u h hp live kinds hdr node key len lev sp fs lower M B Prior Saved Site In Kind Nz Low ltac:(lia) Cur Row ltac:(lia))as[(Off & Ready)|(q & seg & sl & child & Next)].
* exact(Done Off Ready).
* pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH (clock u) ltac:(lia) u eq_refl mid (saved_extension q node seg sl::fs)child(lev+sl)%w q);[eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]|exact Loop|exact Time|exact Next].
+ destruct(nonextension_chain_row start(dec_clock s)u h hp live kinds hdr key len fs node lev sp lower M B Prior Saved Low ltac:(lia) Cap ltac:(lia)Site Cur End ltac:(tauto) Row ltac:(lia))as(Off & Ready);exact(Done Off Ready).
Qed.
End Qzabd.

Module Qzabe.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Theorem unwind_saved_stack {F}(start:state 64 F)h hdr low lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n hdr<=w2n h ->scratchStart<=low ->
forall fs s t,saved_unwind_inputs s h hdr low fs ->reached Qz1d.entry_call start(While stack_guard erase_unwind)s ->
evaluate(While stack_guard erase_unwind,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved Low Floor fs;induction fs as[|f fs IH];intros s t Cur At E Time.
- destruct Cur as(hp & live & kinds & r & P & T & V & _ & R & Top & _).
change(has_word s top_key(n2w 0))in Top.
assert(G:eval s stack_guard=Some(ValWord(n2w 0)))by(cbn[stack_guard run_guard eval];rewrite Top;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;injection E as <-.
exists r;split;[exact R|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj P V)|exact T]].
- destruct f as[q node seg len|q node idx].
+ pose proof Cur as(hp & live & kinds & r & P & T & V & _ & R & Top & ((Lo & Nz & _) & _ ) & _).
change(has_word s top_key q)in Top;change(q<>n2w 0)in Nz.
assert(G:eval s stack_guard=Some(ValWord(n2w 1)))by(cbn[stack_guard run_guard eval];rewrite Top;cbn[ValWord asm.word_cmp];destruct(bool_decide(q=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]).
pose proof(evaluate_clock _ _ _ _ E)as Cs.
destruct(delete_unwind_arenas start s lower M B Prior Saved At ltac:(lia))as(base & fp & sp & (Heap & _) & _ & Cap & _).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord bool_decide]in E;destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(erase_unwind,dec_clock s))as[[o|]mid]eqn:Row.
* pose proof(byte_flow_sound erase_unwind eq_refl _ _ _ Row)as Flow;destruct o;try contradiction;discriminate E.
* assert(Site:reached Qz1d.entry_call start erase_unwind(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact Tick]]).
assert(Next:reached Qz1d.entry_call start(While stack_guard erase_unwind)mid)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact Tick|exact Row|auto]]).
pose proof(evaluate_clock _ _ _ _ E)as Cm.
apply(IH mid t);[apply(saved_extension_unwind_step start(dec_clock s)mid h hdr low q node seg len fs lower M B Prior Saved Low Floor Site);[intros hp2 H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp2))in H;rewrite Heap in H;injection H as <-;exact Cap|exact Cur|exact Row|lia]|exact Next|exact E|exact Time].
+ destruct(unwind_branch_chain start h hdr low lower M B Prior Saved Low Floor [saved_branch q node idx]fs s t ltac:(constructor;[exact I|constructor]) Cur At E Time)as(mid & Ready & Next & Tail & _).
exact(IH mid t Ready Next Tail Time).
Qed.
End Qzabe.

Module Qzabf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qza57.
Import Qz82e Qza58.
Import Qz8d4 Qz8a5 Qz1a3.
Import Qz60f Qza5d.
Import Qzabd Qzabe Qza7b Qza95 Qza7c Qza6c.
Theorem saved_delete_body {F}(start s t:state 64 F) h hp live kinds node hdr key len ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn__mpt_delete_node_body)s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live_child live node ->
has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")(n2w 0) ->has_word s(strlit "klen")len ->split_buffer s h hp live kinds key len ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Nd K Lv Len Buffer E Time.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- pose proof(evaluate_clock _ _ _ _ E)as TailBound;cbn [leave_local set_locals clock]in Time.
pose proof(evaluate_clock _ _ _ _ D)as DescentTime.
destruct(delete_concat_arenas start(delete_start s) erase_loop lower M B Prior Saved(proj1 delete_concat_sites) Visit ltac:(lia))as(base & fp & sp & (_ & _ & Sp) & _).
assert(Stack:saved_stack_at(delete_start s)(w2n sp)[])by(split;[exact I|split;[constructor|exact I]]).
assert(Cur:saved_branch_cursor(delete_start s) h hp live kinds hdr key len [] node(n2w 0)sp).
{ split;[exact In|];unfold delete_start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat first[assumption|reflexivity|apply N.le_0_l|split;[assumption|]|split;[reflexivity|]|split;[apply N.le_0_l|]|split;[constructor|]]. }
destruct(descend_saved_stack start h hp live kinds hdr key len lower M B Prior Saved Low(delete_start s)u [] node(n2w 0)sp Visit D ltac:(lia) Cur)as(low & frames & Floor & Ready).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ D))as TailSite.
pose proof(reached_child _ _ _ _ _ _ TailSite(seq_left_run _ _ _))as UnwindSite.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While stack_guard erase_unwind,u))as[[o|]finish]eqn:U.
* injection E as -> _;exact(False_rect _ (byte_flow_sound(While stack_guard erase_unwind)eq_refl _ _ _ U)).
* pose proof(evaluate_clock _ _ _ _ E)as ReturnBound.
destruct(unwind_saved_stack start h hdr low lower M B Prior Saved Low Floor frames u finish Ready UnwindSite U ltac:(lia))as(r & R & Own & T).
destruct(encoding_return finish _ (Var Local(strlit "res"))r ret R E)as(-> & ->).
exists r;auto.
Qed.
End Qzabf.

Module Qzac0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qz778 Qz82e Qza59 Qza58.
Import Qza5a Qz60f Qz8d4.
Import Qzabf.
Theorem saved_delete_wrapper {F}(start s t:state 64 F) h hp live kinds node hdr key len ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start delete_wrapper s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live_child live node ->
has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")(n2w 0) ->has_word s(strlit "klen")len ->split_buffer s h hp live kinds key len ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved At Low Table Pool In Node K Lv Len Buffer E Time;pose proof(proj1 M)as Cstart;pose proof(path_code _ _ Cstart _ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & _ & Mark & _ & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v & fin & Read & _ & Next & Body & ->);injection Read as <-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Visit:reached Qz1d.entry_call start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(handled_call_clock _ _ _ caller _ Try)]]]. }
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:has_word caller(strlit "key")key /\has_word caller(strlit "klen")len /\has_word caller(strlit "level")(n2w 0)).
{ unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc & Lc & Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky & Lvl & Ln).

lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseClock;pose proof(evaluate_clock _ _ _ _ Return)as ReturnClock.
change(clock u<=clock finish)in ReleaseClock;cbn[leave_local set_locals clock]in Time.
destruct(saved_delete_body start entry finish h hp live kinds node hdr key len rv lower M B Prior Saved Visit Low Table Pool In N Ky Lvl Ln Buffer Inner ltac:(lia))as(r & -> & Own & Ready).
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|split].
- change(path_returned_root u h r);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom & _ & Endian & _).
change(path_returned_root done_ h r)in Own.
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Own.
- change(sponge_block_table u hdr).
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End Qzac0.

Module Qzac1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qz8d4 Qza5a Qza58 Qz92e.
Import Qz1a3 Qz60f.
Import Qzac0.
Theorem saved_delete_setter {F}(start s t:state 64 F) h node hdr lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->path_replacement t h /\sponge_block_table t hdr.
Proof.
intros M B Prior Saved At H Old Forest Cell Low Table E Time;
destruct(encoded_index_buffer s h Forest)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & Buffer).
rewrite Cell in R;injection R as <-.
assert(Pool:split_path_pool s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached setter_delete s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
cbn [OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky & Lv & Ln).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
destruct(saved_delete_wrapper start entry z h hp live kinds node hdr key len v lower M B Prior Saved Site Low Table Pool Valid N Ky Lv Ln Buffer Run Time)as(r & -> & Ready & T).
split;[|exact T];eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qzac1.

Module Qzac2.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qz8f8 Qza8c.
Theorem framed_stored_branch_insert_terminal (track:bool) {F}(s t:state 64 F)h hp live kinds hdr node ptr len:
split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(insert_terminal,s)=(None,t) ->has_word t(strlit "r")node /\split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
Proof.
intros Pool Tab Low In Kind N P L E;destruct(seq_done _ _ _ _ E)as(u & A & Tail);destruct(seq_done _ _ _ _ Tail)as(z & B & Save).
destruct((framed_branch_value_store track) s u h hp live kinds hdr node 160 (Var Local(strlit "vptr"))ptr Pool In Kind(or_introl eq_refl)Tab Low N P A)as(Pu & Tu & Lu & Bu & _ & Mu).
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u(strlit "vlen")len)by(unfold has_word;rewrite Lu;exact L).
destruct((framed_branch_value_store track) u z h hp live kinds hdr node 168 (Var Local(strlit "vlen"))len Pu In Kind(or_intror eq_refl)Tu Low Nu Vu B)as(Pz & Tz & Lz & Bz & _ & Mz).
assert(Nz:has_word z(strlit "node")node)by(unfold has_word;rewrite Lz;exact Nu).
rewrite(assign_from_word _ _ _ _ _ Nz Save);split;[reflexivity|split;[exact Pz|split;[exact Tz|split]]].
- intros k l H;exact(Bz k l(Bu k l H)).
- intros a X Y;change(memory z a=memory s a);rewrite Mz,Mu by assumption;reflexivity.
Qed.
End Qzac2.

Module Qzac3.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qzac2 Qz8f9 Qz8f7 Qz8f8 Qz40c Qz30b Qz30c Qz935 Qz51 Qz52.
Theorem framed_stored_insert_branch (track:bool) {F}(s t:state 64 F)h hp live kinds hdr node key len level ptr size:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->live node ->kinds node=branch_block ->
split_buffer s h hp live kinds key len ->has_word s(strlit "node")node ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
has_word s(strlit "go")(n2w 0) ->evaluate(insert_branch,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\has_word t(strlit "r")node /\
((has_word t(strlit "go")(n2w 0) /\forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a) \/
exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory s slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\memory t=memory s).
Proof.
intros C Pool Tab Low In Kind Buf N Keys Le Go E.
destruct Keys as(K & Len & Lv & P & V).
let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t))in E.
pose proof(compare_locals s _ _ level len Lv Len)as G;destruct(bool_decide(level=len))eqn:Side.
- rewrite(take_true _ _ _ _ G)in E.
destruct((framed_stored_branch_insert_terminal track) s t h hp live kinds hdr node ptr size Pool Tab Low In Kind N P V E)as(R & Pt & T & Keep & Writes).
split;[exact Pt|split;[exact T|split;[exact Keep|split;[exact R|left;split;[unfold has_word;rewrite(framed_sound(strlit "go")insert_terminal eq_refl _ _ _ E I);exact Go|exact Writes]]]]].
- rewrite(take_false _ _ _ _ G)in E;change(evaluate(branch_index_arm,s)=(None,t))in E.
assert(Lt:w2n level<w2n len)by(destruct(N.eq_dec(w2n level)(w2n len))as[Eq|Ne];[assert(level=len)by(rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity);subst;assert(T:bool_decide(len=len)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
destruct Buf as(([Empty|Slice] & _) & _);[subst len;change(w2n level<0)in Lt;lia|].
destruct(indexed_branch_selection s t kinds live node key len level(w2n hp) Graph In Kind N K Lv Slice Lt E)as(i & Small & R & Slot & Child & Valid & Mem).
pose proof(read_only_sound no_reads (@no_reads_sound F) branch_index_arm eq_refl s t None C E)as Obs.
pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);pose proof(f_equal snd Obs:globals t=globals s)as Gl.
destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(Pt & Keep).
split;[exact(Pt Pool)|split;[apply((transport_index_table_frame track) s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Keep|split;[exact R|right;exists i;exact(conj Small(conj(branch_setup_running s t E)(conj Slot(conj Child(conj Valid Mem)))))]]]].
Qed.
End Qzac3.

Module Qzac4.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9.
Import Qz934 Qz923 Qz6d3 Qzca Qz307 Qz8ac Qz30c Qz922.
Import Qza60 Qza4e Qz9ed Qz935.
Import Qzac3 Qz40c Qz30b Qz625.
Theorem framed_stored_branch_dispatch (track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->reached Qz1d.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_choice,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\has_word t(strlit "r")node /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child).
Proof.
intros M At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 3) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 3)) by reflexivity.
destruct(reject_hash_normal en x (n2w 3) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((framed_invalidate_reachable_block_table track) en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 3)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 3)(n2w 1) Ku)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2) Ku)as T2.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Choice.
assert(Args:leaf_row_keys u key len level ptr size)by(unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:has_word u(strlit "go")(n2w 0))by(unfold has_word;rewrite Loc;exact Go).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct((framed_stored_insert_branch track) u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf) Nu Args Bound Off Choice)as(Pz & Tz & Bz & R & Arm).
split;[exact Pz|split;[exact Tz|split;[intros k l H;exact(Bz k l(KeepBuf k l H))|split;[apply leave_word;[discriminate|exact R]|]]]].
destruct Arm as[(Done & _)|(i & Small & On & S & Ch & Valid & Mem)].
- left;apply leave_word;[discriminate|exact Done].
- right;exists i;split;[exact Small|];cbv zeta;change(memory(leave_local s z(strlit "k")))with(memory z);rewrite Mem.
split;[apply leave_word;[discriminate|exact On]|split;[apply leave_word;[discriminate|exact S]|split;[apply leave_word;[discriminate|exact Ch]|exact Valid]]].
Qed.
End Qzac4.

Module Qzac5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz91f Qz8d4 Qz4c Qz4d.
Import Qz729.
Theorem root_insert_tail_frame {F}(s t:state 64 F)root:
code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")root ->evaluate(insert_tail,s)=(None,t) ->
has_word t(strlit "result")root /\memory t=memory s /\globals t=globals s /\
forall slot child,has_word s(strlit "next_slot")slot ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")slot /\has_word t(strlit "node")child.
Proof.
intros C Zero R E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E)as(u & Put & Rotate).
unfold write_parent_link in Put;pose proof(branch_guard s _ (n2w 0)(n2w 0)Zero)as G;rewrite(take_true _ _ _ _ G)in Put.
rewrite(assign_from_word _ _ _ _ _ R Put)in Rotate.
lazymatch type of Rotate with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate)as Obs.
split;[unfold has_word;rewrite(framed_sound(strlit "result")rotate_cursor eq_refl _ _ _ Rotate I);reflexivity|split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]]].
intros slot child S N;apply(rotate_child en t slot child);[exact S|exact N|exact Rotate].
Qed.
End Qzac5.

Module Qzac6.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz6d3.
Import Qz8fa Qz8f9.
Import Qzac4 Qzac5 Qz935 Qz9ed Qz92d Qz921 Qz8d4 Qz40c.
Theorem framed_stored_root_branch_row (track:bool) {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->reached Qz1d.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_row,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "result")node /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")slot /\has_word t(strlit "node")child /\live_child live child).
Proof.
intros M At Pool In Kind Nz Node Slot Buf Keys Bound Low Table E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_stored_branch_dispatch track) start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz & Tz & Bz & R & Action).
assert(Zero:has_word z(strlit "slot")(n2w 0)).
{ unfold has_word;rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I);unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Slot. }
assert(C:code z=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _ (proj1 M) _ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(root_insert_tail_frame z fin node C Zero R Tail)as(Res & Mem & Gl & Select).
pose proof(evaluate_invariants _ _ _ _ Tail)as(D & _ & BE & _);destruct(split_read_frame z fin h hp live kinds Mem Gl D BE)as(Pf & Bf).
split;[exact(Pf Pz)|split;[apply((transport_index_table_frame track) z fin hdr hdr Tz(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply leave_word;[discriminate|]);exact Res|]]]].
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i & Small & On & S & Ch & Valid)].
- left;repeat(apply leave_word;[discriminate|]);exact(Go _ Done).
- destruct(Select _ _ S Ch)as(Sf & Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[repeat(apply leave_word;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition stored_root_branch_row {F} := @framed_stored_root_branch_row true F.
End Qzac6.

Module Qzac7.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qz40c Qzaaf Qz926 Qz727.
Definition indexed_child_slot (live:word 64->Prop)(kinds:word 64->trie_block_kind)(slot:word 64):=
exists parent,live parent /\((kinds parent=extension_block /\slot=(parent+n2w 48)%w) \/
(kinds parent=branch_block /\exists i,i<16 /\slot=slot_address parent i)).
Theorem framed_stored_parent_link (track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:
split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->indexed_child_slot live kinds slot ->
live_child live r ->has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->evaluate(write_parent_link,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
locals t=locals s /\globals t=globals s /\memory t slot=panSem.Word r /\(forall a,a<>slot ->memory t a=memory s a).
Proof.
intros P T Low (node & In & Slot) V S R E.
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks node In)as Fit;pose proof(Above node In)as Lo.
assert(Range:w2n node<w2n slot /\w2n slot<w2n hp).
{ destruct Slot as[(K & ->)|(K & i & Small & ->)];rewrite K in Fit;cbn[trie_block_bytes]in Fit;unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold write_parent_link in E;pose proof(branch_guard s _ slot(n2w 0) S)as G;destruct(bool_decide(slot=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst slot;change(w2n node<0 /\0<w2n hp)in Range;lia|].
rewrite(take_false _ _ _ _ G)in E.
destruct(stored_word s t (Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_ & Cell & Away);destruct(store_keeps_bindings _ _ _ _ E)as(L & Gl).
assert(Kept:split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l).
{ destruct Slot as[(Kind & ->)|(Kind & i & Small & ->)].
- destruct((framed_pool_extension_attachment track) s t h hp live kinds hdr node r (Var Local(strlit "slot"))(Var Local(strlit "r")) P In Kind V T Low S R E)as(Pt & _ & Buf & _);auto.
- exact(pool_branch_attachment s t h hp live kinds node i r (Var Local(strlit "slot"))(Var Local(strlit "r")) P In Kind Small V S R E). }
destruct Kept as(Pt & Buf);split;[exact Pt|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ H;apply Away;intros ->;lia]|exact(conj Buf(conj L(conj Gl(conj Cell Away))))]].
Qed.
End Qzac7.

Module Qzac8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz886 Qz8d3.
Definition insert_arm_path:=[binding_tail;declaration_tail;seq_first;conditional_no].
Example insert_arm_origin:unique_route insert_arm_path (calls_named(strlit "_mpt_insert_node")) setter_body insert_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem insertion_arm_encoded_key {F}(start s:state 64 F):
code start=guest_table ->(forall st,reached Qz1d.entry_call start setter_body st ->conversion_start st) ->
reached Qz1d.entry_call start insert_set_call s ->setter_encoded_key s.
Proof.
intros C Input At.
destruct(recover_route _ _ _ _ _ _ insert_arm_origin C At) as(st & Site & Path).
destruct(Input st Site) as(hp & n & Hp & Lim & K & Fit).
pose proof(path_code _ _ C _ _ Site) as Cs.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & Decl & p3 & st3 & [= <-] & SeqEdge & p4 & st4 & [= <-] & Cond & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ insert_arm_origin Cs Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m")) as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val Cs Hp Lim En Fit Exec) as(mode & _ & Eq & _).
destruct Eq as(-> & _ & Cap & Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all: try match goal with H: (if ?b then _ else _)=_ |- _=>destruct b in H;[discriminate H|] end.
all: eexists;eexists;eexists;split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End Qzac8.

Module Qzac9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Import Qz8d3 Qz8d6.
Import Qz8f4.
Import Qzac8 Qz887 Qz88b Qz888.
Definition insert_body_marker(p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq(While _ _) _)))=>
bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Example insert_body_single_call:called_once insert_body_marker(strlit "_mpt_insert_node")insert_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition insert_args:=match insert_set_call with panLang.Call _ _ es=>es|_=>[] end.
Theorem reached_insert_entry_operands {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__mpt_insert_node)s ->
delete_entry_key s /\exists ptr len,has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")len.
Proof.
intros M B At;pose proof(proj1 M) as C.
destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_insert_node) start s insert_body_single_call eq_refl C At) as(st & args & ls & rt & Site & (_ & A) & (vs & Args & Look & Tick) & ->).
change(insert_args=args) in A;subst args.
destruct(insertion_arm_encoded_key start st C (fun u=>reached_setter_conversion start u M B) Site) as(key & len & floor & Pair & Slice & Cap).
change(OPT_MMAP(eval st)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args;cbn [OPT_MMAP eval] in Args.
rewrite Pair in Args;destruct(FLOOKUP(locals st)(strlit "root")) as[root|],(FLOOKUP(locals st)(strlit "vptr")) as[v|],(FLOOKUP(locals st)(strlit "vlen")) as[n|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn [List.map] in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H|H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _ |- _=>cbn [snd] in H end.
assert(V:exists w,v=ValWord w) by(apply shaped_one;congruence).
assert(N:exists w,n=ValWord w) by(apply shaped_one;congruence).
destruct V as(p & ->);destruct N as(l & ->);split.
- exists key,len,floor;unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
- exists p,l;unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto.
Qed.
End Qzac9.

Module Qzaca.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.
Import Qz8cb.
Import Qz95 Qz3e Qz314 Qzac9 Qz304 Qz72e Qz72d Qz729 Qz8a3 Qz8fa.
Definition insert_loop_mark(p:prog 64):=match p with While _ (Dec r _ _ (Dec n _ _ (Dec k _ _ _)))=>
bool_decide(r=strlit "r") &&bool_decide(n=strlit "next_node") &&bool_decide(k=strlit "next_slot")|_=>false end.
Definition insert_spine_mark(p:prog 64):=match p with Seq a _=>insert_loop_mark a|_=>false end.
Example insert_loop_sites:origins_checked insert_loop_mark(immediate_mark insert_loop_mark)no_origin /\
guest_sites(immediate_mark insert_loop_mark)Qz1d.entry_call=[insertion_tail;While descent_guard insert_row] /\
unique_route[declaration_tail;declaration_tail;declaration_tail]insert_spine_mark(function_body guestFn__mpt_insert_node)insertion_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition live_insert_inputs {F}(s:state 64 F):=exists key len floor ptr size,
cursor_or_empty s /\has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "vptr")ptr /\
has_word s(strlit "vlen")size /\nibble_slice s key len floor /\floor<=w2n heap_limit.
Lemma row_passes_insert_inputs {F}(s t:state 64 F):code s=guest_table ->live_insert_inputs s ->
evaluate(insert_row,s)=(None,t) ->inactive(strlit "go")t \/live_insert_inputs t.
Proof.
intros C(key & len & floor & ptr & size & Cur & K & L & P & V & Slice & Cap) E.
destruct(insert_row_cache s t C Cur E) as[Off|(Next & n & slot & N & S & Change)];[left;exact Off|].
right;exists key,len,floor,ptr,size;split;[exact Next|].
assert(Keep:forall k w,framed k insert_row=true ->has_word s k w ->has_word t k w).
{ intros k w Fm Old;unfold has_word;rewrite(framed_sound k insert_row Fm s t None E I);exact Old. }
split;[exact(Keep (strlit "key") _ eq_refl K)|split;[exact(Keep (strlit "klen") _ eq_refl L)|split;[exact(Keep (strlit "vptr") _ eq_refl P)|split;[exact(Keep (strlit "vlen") _ eq_refl V)|split;[|exact Cap]]]]].
apply(cleared_key_slice s t _ _ key len floor E);[intro a;rewrite Change;destruct(bool_decide _);auto|exact Slice].
Qed.
End Qzaca.

Module Qzacb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Import Qz8d3 Qz8d6.
Import Qz8f4.
Import Qzac8 Qz887 Qz88b Qz888.
Import Qzac9.
Lemma reached_insert_node_word {F}(start s:state 64 F):mapped start ->
reached Qz1d.entry_call start(function_body guestFn__mpt_insert_node)s ->exists node,has_word s(strlit "node")node.
Proof.
intros M At;pose proof(proj1 M) as C;destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_insert_node) start s insert_body_single_call eq_refl C At)
as(st & args & ls & rt & Site & _ & (vs & Args & Look & _) & ->).
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some(List.map(fun k=>(strlit k,One))["node";"key";"klen";"level";"vptr";"vlen"],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;cbn [List.map] in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H|H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with H:One=shape_of ?v |- _=>let w:=fresh "word" in destruct(shaped_one v(eq_sym H)) as(w & ->);clear H end.
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity.
Qed.
End Qzacb.

Module Qzacc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.
Import Qz8cb.
Import Qz95 Qz3e Qz314 Qz304 Qz72e Qz72d Qz729 Qz8a3 Qz8fa.
Import Qzaca Qzacb Qzac9 Qz88b Qz465 Qz2a5.
Lemma initial_insert_inputs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start insertion_tail s ->live_insert_inputs s.
Proof.
intros M B At;destruct insert_loop_sites as(_ & _ & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(entry & Site & p1 & x & [= <-] & D1 & p2 & y & [= <-] & D2 & p3 & z & [= <-] & D3 & _ & <-).
destruct(reached_insert_entry_operands start entry M B Site) as((key & len & floor & K & L & Lv & Slice & Cap) & ptr & size & P & V).
destruct(reached_insert_node_word start entry M Site) as(node & Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _ (panLang.Const _)=Some _ |- _=>injection H as <- end.
exists key,len,floor,ptr,size;split.
- left;exists(n2w 0),node;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nd|contradiction]].
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj K(conj L(conj P(conj V(conj Slice Cap))))).
Qed.
Theorem reached_insert_loop_inputs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(While descent_guard insert_row)s ->inactive(strlit "go")s \/live_insert_inputs s.
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s;right;exact(initial_insert_inputs start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(insert_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked insert_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Clock.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as[Off|Input].
+ exfalso;assert(Z:eval before descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as <-;contradiction end.
+ exact(row_passes_insert_inputs (dec_clock before) s (path_code _ _ (proj1 M) _ _ At) Input Run).
Qed.
End Qzacc.

Module Qzacd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import list.
Import Qz309 Qz7f Qz307.
Import Qz30a Qz308 Qz1b Qz61 Qz46.
Local Opaque evaluate guest_table.
Import Qz30b Qz4d Qz9a Qzf.
Import Qz159 Qz30d Qz30c.
Import Qz30e.
Import Qz17 Qz310 Qz311 Qz19d Qz78 Qz1d9 Qzc Qz10.
Definition pending_remaining_weak {F} (s:state 64 F):=
inactive(strlit "go")s \/ remaining_at s "next_level"<=remaining_at s "level".
Lemma preserve_pending_remaining_weak {F} (s t:state 64 F):same_slots cursor_keys s t ->pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros Keep [Off|Less];[left;unfold inactive,has_word in *;rewrite Keep;[exact Off|cbn;tauto]|right].
rewrite(remaining_frame s t "next_level"),(remaining_frame s t "level");try exact Less;apply Keep;cbn;tauto.
Qed.
Lemma modular_advance_weak (length level step:word 64):w2n step<=w2n(length-level)%w ->
w2n(length-(level+step) )%w<=w2n(length-level)%w.
Proof. intros Bound;rewrite WORD_SUB_PLUS,word_sub_w2n by(rewrite WORD_LS;exact Bound);lia. Qed.
Lemma remaining_advance_weak {F} d (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->
eval s d=Some(ValWord step) ->w2n step<=w2n(length-level)%w ->
evaluate(advance_by d,s)=(None,t) ->pending_remaining_weak t.
Proof.
intros L K D B E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
assert(V:eval s(Op Add[Var Local(strlit "level");d])=Some(ValWord(level+step)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite L,D;change(Some(ValWord(level+(step+n2w 0))%w)=Some(ValWord(level+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite evaluate_eqn in A;cbn [evaluate_body] in A;rewrite V in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail;destruct(is_valid_value _ _ _ _) in Tail;[injection Tail as <-|discriminate].
right;unfold remaining_at,local_index,ordered_index;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,K;change(w2n(n2w(w2n length)-(level+step) )%w<=w2n(n2w(w2n length)-level)%w);rewrite n2w_w2n;apply modular_advance_weak;exact B.
Qed.
Lemma preserved_remaining_weak {F} p (s t:state 64 F):
forallb(fun k=>framed k p) cursor_keys=true ->evaluate(p,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros C E;apply preserve_pending_remaining_weak;intros k H;apply forallb_forall with(x:=k) in C;[exact(framed_sound k p C s t None E I)|exact H].
Qed.
Lemma unbind_remaining_weak {F} k (s t:state 64 F):unbound_key cursor_keys k=true ->pending_remaining_weak t ->pending_remaining_weak(leave_local s t k).
Proof.
intros Good;apply preserve_pending_remaining_weak;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

Lemma child_remaining_weak {F} a b c d (s t:state 64 F) level length step:
framed(strlit "level")(Seq a(Seq b c))=true ->framed(strlit "klen")(Seq a(Seq b c))=true ->
(forall u:state 64 F,(forall k,framed k(Seq a(Seq b c))=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->eval u d=Some(ValWord step)) ->
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->w2n step<=w2n(length-level)%w ->
evaluate(Seq a(Seq b(Seq c(advance_by d))),s)=(None,t) ->pending_remaining_weak t.
Proof.
intros Fr Fk Delta Lv Kl B E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B1 & Rest);destruct(sequence_normal _ _ _ _ Rest) as (z & C & Run).
assert(Keep:forall k,framed k (Seq a(Seq b c))=true -> FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k H;cbn [framed] in H;apply Bool.andb_true_iff in H as [Fa H];apply Bool.andb_true_iff in H as [Fb Fc].
rewrite(framed_sound k c Fc v z None C I),(framed_sound k b Fb u v None B1 I);exact(framed_sound k a Fa s u None A I). }
apply(remaining_advance_weak d z t level length step);[unfold has_word;rewrite(Keep _ Fr);exact Lv|unfold has_word;rewrite(Keep _ Fk);exact Kl|exact(Delta z Keep)|exact B|exact Run].
Qed.
Lemma extension_match_remaining_weak {F} (s t:state 64 F) level length step:
has_word s(strlit "level")level ->has_word s(strlit "klen")length ->has_word s(strlit "pl")step ->
w2n step<=w2n(length-level)%w ->evaluate(extension_matched,s)=(None,t) ->pending_remaining_weak t.
Proof.
intros L K P B E;eapply child_remaining_weak in E;[exact E|reflexivity|reflexivity| |exact L|exact K|exact B].
intros u Keep;cbn [eval];rewrite(Keep(strlit "pl")eq_refl);exact P.
Qed.
Theorem branch_remaining_weak {F} (s t:state 64 F):evaluate(insert_branch,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros E Old;let p:=eval hnf in insert_branch in change(evaluate(p,s)=(None,t)) in E.
pose proof E as Test;rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
destruct(FLOOKUP(locals s)(strlit "level")) as [[[level]| | ]|] eqn:L;try discriminate Test;
destruct(FLOOKUP(locals s)(strlit "klen")) as [[[len]| | ]|] eqn:K;try discriminate Test.
pose proof(compare_locals s _ _ level len L K) as Guard;destruct(bool_decide(level=len)) eqn:Eq.
- rewrite(take_true _ _ _ _ Guard) in E;eapply preserved_remaining_weak;[|exact E|exact Old];reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (idx & done0 & Read & Body & ->).
apply unbind_remaining_weak;[reflexivity|].
eapply child_remaining_weak in Body;[exact Body|reflexivity|reflexivity|intros;reflexivity|apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact K]|].
change(1<=w2n(len-level)%w);apply words_differ_remaining;intro Same;apply Bool.not_true_iff_false in Eq;apply Eq,bool_decide_spec;exact Same.
Qed.
Theorem extension_remaining_weak {F} (s t:state 64 F):
code s=guest_table ->evaluate(insert_extension,s)=(None,t) ->
pending_remaining_weak s ->pending_remaining_weak t.
Proof.
intros Code E Pending.
destruct(normal_decl _ _ _ _ _ _ E) as (x & u & Read & B & ->).
destruct(successful_node_read s 32 x Read) as (node & seg & Node & Seg & ->).
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_decl _ _ _ _ _ _ B) as (y & v & Read2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as [sl] eqn:Len;rewrite(node_field_value a node 40 sl y Na Len Read2) in Call.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as (vs & pc & ls & rt & val & z & done0 & Args & Look & Run & Tail & ->).
assert(S:has_word b(strlit "seg")seg) by(unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word b(strlit "sl")sl) by apply bind_same.
destruct(cursor_arguments b vs seg sl S L Args) as (key & level & klen & K & Lv & Kl).
assert(Site:Qz7e.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level klen Code S L K Lv Kl Site Run) as (w & -> & _ & Bound).
set(after:=set_var(strlit "pl")(ValWord w)(set_locals(locals b)z)) in *.
assert(Has:has_word after(strlit "pl")w /\ has_word after(strlit "sl")sl /\ has_word after(strlit "level")level).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Has as (Pl & Sl & Current).
assert(Length:has_word after(strlit "klen")klen) by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kl).
apply unbind_remaining_weak;[reflexivity|apply unbind_remaining_weak;[reflexivity|apply unbind_remaining_weak;[reflexivity|]]].
pose proof(compare_locals after _ _ w sl Pl Sl) as Guard;destruct(bool_decide(w=sl)) eqn:Eq.
- apply bool_decide_spec in Eq;subst w;rewrite(take_true _ _ _ _ Guard) in Tail.
exact(extension_match_remaining_weak after done0 level klen sl Current Length Pl Bound Tail).
- rewrite(take_false _ _ _ _ Guard) in Tail;eapply preserved_remaining_weak;[|exact Tail|];[reflexivity|].
apply(preserve_pending_remaining_weak s);[|exact Pending]. intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];unfold after,b,a;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Section Remaining.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition remaining_post_weak p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t.
Lemma local_post_weak p : forallb(fun k=>framed k p)cursor_keys=true -> remaining_post_weak p.
Proof. intros C s t _;exact(preserved_remaining_weak p s t C). Qed.
Lemma seq_post_weak a b:remaining_post_weak a ->remaining_post_weak b ->remaining_post_weak(Seq a b).
Proof.
intros Left Right s t Site E Pre;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
eapply(Right u t);[eapply reached_child;[exact Site|eapply seq_right_run;exact A]|exact B|].
eapply(Left s u);[eapply reached_child;[exact Site|constructor]|exact A|exact Pre].
Qed.
Lemma if_post_weak g a b:remaining_post_weak a ->remaining_post_weak b ->remaining_post_weak(If g a b).
Proof.
intros Left Right s t Site E Pre;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Site (branch_run g a b s w G)) as Child.
destruct(negb _) in *;[exact(Left s t Child E Pre)|exact(Right s t Child E Pre)].
Qed.
Lemma dec_post_weak k sh e p:unbound_key cursor_keys k=true ->remaining_post_weak p ->remaining_post_weak(Dec k sh e p).
Proof.
intros Good Body s t Site E Pre;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:Val;[|discriminate];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply( unbind_remaining_weak k s z Good);eapply Body;[eapply reached_child;[exact Site|apply(dec_run k sh e p s v Val Sh)]|exact Run|].
apply(preserve_pending_remaining_weak s);[exact(unshadowed cursor_keys k s s v (proj1(Bool.negb_true_iff _) Good))|exact Pre].
Qed.
Theorem positive_extension_choice_weak:code start=guest_table ->remaining_post_weak insert_choice.
Proof.
intros C;assert(X:remaining_post_weak insert_extension) by(intros s t Here;exact(extension_remaining_weak s t (path_code _ _ C _ _ Here))).
assert(Y:remaining_post_weak insert_branch) by(intros s t _;exact(branch_remaining_weak s t)).
apply if_post_weak;[apply local_post_weak;reflexivity|apply dec_post_weak;[reflexivity|]].
apply seq_post_weak;[apply local_post_weak;reflexivity|apply seq_post_weak;[apply local_post_weak;reflexivity|]].
apply if_post_weak;[apply local_post_weak;reflexivity|apply if_post_weak;assumption].
Qed.
End Remaining.
Lemma copied_remaining_weak {F} (s t:state 64 F):pending_remaining_weak s ->
evaluate(final_level_copy,s)=(None,t) ->inactive(strlit "go")t \/remaining_at t "level"<=remaining_at s "level".
Proof.
intros P E;rewrite evaluate_eqn in E;cbn [final_level_copy evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "next_level")) as [v|] eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate].
destruct P as [H|H];[left;unfold inactive,has_word in *|right;unfold remaining_at,local_index,ordered_index in *;rewrite V in H];
cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
Lemma tail_remaining_weak {F} (s t:state 64 F):pending_remaining_weak s ->evaluate(insert_tail,s)=(None,t) ->
inactive(strlit "go")t \/remaining_at t "level"<=remaining_at s "level".
Proof.
intros P E;destruct(sequence_normal _ _ _ _ E) as (u & A & T).
destruct(sequence_normal _ _ _ _ T) as (v & B & T');destruct(sequence_normal _ _ _ _ T') as (z & C & End).
assert(Keep:same_slots cursor_keys s z).
{ intros k H;change(List.In k [strlit "go";strlit "level";strlit "next_level";strlit "klen"]) in H.
destruct H as [<-|[<-|[<-|[<-|[]]]]];repeat match goal with
|Run:evaluate(?q,?st)=(None,?u)|- FLOOKUP(locals ?u)?key=_=>rewrite(framed_sound key q ltac:(reflexivity) st u None Run I)
end;reflexivity. }
destruct(copied_remaining_weak z t (preserve_pending_remaining_weak _ _ Keep P) End) as [H|H];[left;exact H|right].
rewrite(remaining_frame s z "level") in H;try exact H;apply Keep;cbn;tauto.
Qed.
Definition cursor_row_weak {F} root (start:state 64 F) p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/remaining_at t "level"<=remaining_at s "level".
Lemma cursor_row_decl_weak {F} root (start:state 64 F) key sh e p:
key<>strlit "go" ->key<>strlit "level" ->key<>strlit "klen" ->cursor_row_weak root start p ->cursor_row_weak root start(Dec key sh e p).
Proof.
intros G L K Body s t Site E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:Val;[|discriminate];destruct(bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Site (dec_run key sh e p s v Val Shape)) as R.
destruct(Body _ _ R T) as [H|H];[left;exact(leave_inactive _ _ s z G H)|right].
change(remaining_at(leave_local s z key)"level"<=remaining_at s "level").
rewrite(remaining_frame z (leave_local s z key) "level") by(apply leave_other_local;assumption).
rewrite(remaining_frame s (set_var key v s) "level") in H;try exact H;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem modular_row_progress_weak {F} root (start:state 64 F):
(forall s t,reached root start insert_choice s ->evaluate(insert_choice,s)=(None,t) ->pending_remaining_weak s ->pending_remaining_weak t) ->
cursor_row_weak root start insert_row.
Proof.
intro Choice;repeat(apply cursor_row_decl_weak;[discriminate|discriminate|discriminate|]).
intros s t Site E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & T).
destruct(sequence_normal _ _ _ _ T) as (v & Select & End).
pose proof(reached_child _ _ _ _ _ _ Site (seq_right_run _ _ _ _ Reset)) as R.
assert(Here:reached root start insert_choice u) by(eapply reached_child;[exact R|apply seq_left_run]).
assert(Old:inactive(strlit "go")u).
{ rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct(is_valid_value _ _ _ _) in Reset;[injection Reset as <-|discriminate].
unfold inactive,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(tail_remaining_weak v t (Choice _ _ Here Select (or_introl Old)) End) as [H|H];[left;exact H|right].
rewrite(remaining_frame u v "level"),(remaining_frame s u "level") in H;try exact H;
match goal with |- FLOOKUP(locals ?b)?name=FLOOKUP(locals ?a)?name=>match goal with Run:evaluate(?p,a)=(None,b)|-_=>exact(framed_sound name p eq_refl a b None Run I) end end.
Qed.
End Qzacd.

Module Qzace.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.
Import Qz8cb.
Import Qz95 Qz3e Qz314 Qz304 Qz72e Qz72d Qz729 Qz8a3 Qz8fa.
Import Qzaca Qzacb Qzac9 Qz88b Qz465 Qz2a5.
Import Qzacd Qz30d Qz303 Qz2.
Import lemmas.
Lemma initial_insert_remaining {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start insertion_tail s ->remaining_at s "level"<=local_index s "klen".
Proof.
intros M B At;destruct insert_loop_sites as(_ & _ & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(entry & Site & p1 & x & [= <-] & D1 & p2 & y & [= <-] & D2 & p3 & z & [= <-] & D3 & _ & <-).
destruct(reached_insert_entry_operands start entry M B Site) as((key & len & floor & K & L & Lv & Slice & Cap) & ptr & size & P & V).
destruct(reached_insert_node_word start entry M Site) as(node & Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _ (panLang.Const _)=Some _ |- _=>injection H as <- end.
unfold remaining_at,local_index,ordered_index;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Lv.
change(w2n((n2w(w2n len):word 64)-n2w 0)%w<=w2n len);rewrite n2w_w2n,WORD_SUB_RZERO;lia.
Qed.
Theorem reached_insert_remaining {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(While descent_guard insert_row)s ->inactive(strlit "go")s \/remaining_at s "level"<=local_index s "klen".
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s;right;exact(initial_insert_remaining start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(insert_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked insert_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Clock.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as[Off|Input].
+ exfalso;assert(Z:eval before descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
match goal with G:eval before _=Some(ValWord _) |- _=>rewrite Z in G;injection G as <-;contradiction end.
+ assert(SiteRow:reached Qz1d.entry_call start insert_row(dec_clock before)).
{ eapply reached_child;[exact At|eapply while_body_run;eassumption]. }
destruct(modular_row_progress_weak Qz1d.entry_call start (positive_extension_choice_weak _ _ (proj1 M)) _ _ SiteRow Run) as[Off|Bound];[left;exact Off|right].
change(remaining_at s "level"<=remaining_at before "level") in Bound.
assert(K:local_index s "klen"=local_index before "klen").
{ unfold local_index,ordered_index;rewrite(framed_sound (strlit "klen") insert_row eq_refl _ _ _ Run I);reflexivity. }
lia.
Qed.
Theorem reached_insert_level_bound {F}(start s:state 64 F) level len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->w2n level<=w2n len.
Proof.
intros M B Site Go L K;destruct(reached_insert_remaining start s M B Site) as[Off|Bound].
- unfold inactive,has_word in Off,Go;rewrite Go in Off;discriminate.
- unfold remaining_at,local_index,ordered_index in Bound;rewrite L,K in Bound;cbn [ValWord] in Bound;rewrite ?K in Bound;change(w2n((n2w(w2n len):word 64)-level)%w<=w2n len) in Bound;rewrite n2w_w2n in Bound.
pose proof(WORD_SUB_SUB2 len level) as E;apply(f_equal w2n) in E;rewrite word_sub_w2n in E by(apply WORD_LS;exact Bound);lia.
Qed.
End Qzace.

Module Qzacf.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.
Import Qz8cb.
Import Qz95 Qz3e Qz314 Qz304 Qz72e Qz72d Qz729 Qz8a3.
Import Qzaca Qzacb Qzac9 Qz88b Qz465 Qz2a5.
Import Qzacc Qz3c3 Qz8fa Qzace.
Lemma initial_level_shape {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start insertion_tail s ->slot_shape s(strlit "level")=Some One.
Proof.
intros M B At;destruct insert_loop_sites as(_ & _ & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(entry & Site & p1 & x & [= <-] & D1 & p2 & y & [= <-] & D2 & p3 & z & [= <-] & D3 & _ & <-).
destruct(reached_insert_entry_operands start entry M B Site) as((key & len & floor & K & L & Lv & Slice & Cap) & ptr & size & P & V).
destruct(reached_insert_node_word start entry M Site) as(node & Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _ (panLang.Const _)=Some _ |- _=>injection H as <- end.
unfold slot_shape;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv;reflexivity.
Qed.
Theorem reached_insert_level_shape {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(While descent_guard insert_row)s ->slot_shape s(strlit "level")=Some One.
Proof.
intros M B Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1d.entry_call start s (While descent_guard insert_row) (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s;exact(initial_level_shape start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(insert_row,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked insert_row eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Clock.
rewrite(shape_checked_sound (strlit "level") insert_row eq_refl _ _ None Run I).
exact(IH (clock start-clock before) ltac:(lia) before At eq_refl).
Qed.
Theorem reached_active_insert_operands {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "go")(n2w 1) ->insertion_key_operands s.
Proof.
intros M B At Go;destruct(reached_insert_loop_inputs start s M B At) as[Off|(key & len & floor & ptr & size & Cur & K & Kl & P & V & Slice & Cap)].
- unfold inactive,has_word in Off,Go;rewrite Go in Off;discriminate.
- pose proof(reached_insert_level_shape start s M B At) as Shape;unfold slot_shape in Shape.
destruct(FLOOKUP(locals s)(strlit "level")) as[v|] eqn:L;[|discriminate];injection Shape as Sh.
destruct(shaped_one v Sh) as[level ->]. exists key,len,level,floor,ptr,size.
exact(conj K(conj L(conj Kl(conj P(conj V(conj Slice(reached_insert_level_bound start s level len M B At Go L Kl))))))).
Qed.
End Qzacf.

Module Qzad0.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qz934 Qz923 Qz6d3 Qzca Qz8ac Qz30c Qz922.
Import Qz935 Qz91a.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz314 Qz465 Qz3af Qz49 Qz3ac.
Import Qz8d6.
Import Qz8f4.
Import Qz936.
Import Qz9ed Qz60f.
Definition internal_insertion_loop {F}(start:state 64 F) h hdr lower:=forall s t hp live kinds node key len ptr size,
reached Qz1d.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "node")node ->
has_word s(strlit "result")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->split_path_pool s h hp live kinds ->
live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Theorem internal_insertion_body {F}(start s t:state 64 F) h hp live kinds node key len ptr size ret hdr lower:
internal_insertion_loop start h hdr lower ->reached Qz1d.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->split_buffer s h hp live kinds key len ->leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros Body At Nd Pool In Nz Kind Buf Keys Table Run Time;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:leaf_row_keys entry key len(n2w 0)ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;cbn[leave_local set_locals clock]in Time.
destruct(Body entry u hp live kinds node key len ptr size Site N eq_refl eq_refl eq_refl Pool In Nz Kind Buf Args Table Loop ltac:(lia))as(r & R & Ready & Tab).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qzad0.

Module Qzad1.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qzac7 Qzac5 Qz308 Qz727 Qz729 Qz51 Qz52.
Theorem framed_stored_interior_tail (track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->indexed_child_slot live kinds slot ->
live_child live r ->has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->evaluate(insert_tail,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(forall root,has_word s(strlit "result")root ->has_word t(strlit "result")root) /\
memory t slot=panSem.Word r /\(forall a,a<>slot ->memory t a=memory s a) /\
forall next child,has_word s(strlit "next_slot")next ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")next /\has_word t(strlit "node")child.
Proof.
intros C P T Low Slot V S R E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E)as(u & Put & Rotate).
destruct((framed_stored_parent_link track) s u h hp live kinds hdr slot r P T Low Slot V S R Put)as(Pu & Tu & Bu & Loc & _ & Cell & Away).
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl u t None ltac:(rewrite(evaluate_code_invariant _ _ _ _ Put);exact C) Rotate)as Obs.
pose proof(f_equal fst Obs:memory t=memory u)as Mem;pose proof(f_equal snd Obs:globals t=globals u)as Gl.
pose proof(evaluate_invariants _ _ _ _ Rotate)as(D & _ & BE & _);destruct(split_read_frame u t h hp live kinds Mem Gl D BE)as(Pt & Bt).
split;[exact(Pt Pu)|split;[apply((transport_index_table_frame track) u t hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[intros k l Buf;exact(Bt _ _(Bu _ _ Buf))|split]]].
- intros root Old;unfold has_word;rewrite(framed_sound(strlit "result")rotate_cursor eq_refl _ _ _ Rotate I),Loc;exact Old.
- rewrite Mem;split;[exact Cell|split;[exact Away|]];intros next child Ns Nc;apply(rotate_child u t next child);[unfold has_word;rewrite Loc;exact Ns|unfold has_word;rewrite Loc;exact Nc|exact Rotate].
Qed.
Definition stored_interior_tail {F} := @framed_stored_interior_tail true F.
End Qzad1.

Module Qzad2.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9.
Import Qz934 Qz923 Qz6d3 Qzca Qz307 Qz8ac Qz30c Qz922.
Import Qza60 Qza4e Qz9ed Qz935.
Import Qzac3 Qz40c Qz30b Qz625.
Import Qzac7 Qz8fb Qz72b.
Lemma indexed_slot_structural live kinds a:indexed_child_slot live kinds a ->structural_cell kinds live a.
Proof. intros(n & In & [(K & ->)|(K & i & Small & ->)]);exists n;split;[exact In|right;rewrite K;reflexivity|exact In|right;rewrite K;exists i;auto]. Qed.
Theorem framed_running_branch_slot_frame (track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->reached Qz1d.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_choice,s)=(None,t) ->
has_word t(strlit "go")(n2w 1) ->forall a,indexed_child_slot live kinds a ->memory t a=memory s a.
Proof.
intros M At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 3) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 3)) by reflexivity.
destruct(reject_hash_normal en x (n2w 3) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((framed_invalidate_reachable_block_table track) en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 3)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 3)(n2w 1) Ku)as T1;pose proof(branch_guard u _ (n2w 3)(n2w 2) Ku)as T2.
rewrite(take_false _ _ _ _ T1),(take_false _ _ _ _ T2)in Choice.
assert(Args:leaf_row_keys u key len level ptr size)by(unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:has_word u(strlit "go")(n2w 0))by(unfold has_word;rewrite Loc;exact Go).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct((framed_stored_insert_branch track) u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf) Nu Args Bound Off Choice)as(Pz & Tz & Bz & R & Arm).
intros On a Slot;destruct Arm as[(Done & _)|(i & Small & Active & NextS & NextN & Valid & Mem)].
- assert(ExitOff:has_word(leave_local s z(strlit "k"))(strlit "go")(n2w 0))by(apply leave_word;[discriminate|exact Done]);unfold has_word in ExitOff,On;pose proof(eq_trans (eq_sym ExitOff) On)as Bad;discriminate Bad.
- change(memory z a=memory s a);rewrite Mem.
destruct(invalidate_footprint en u node C Ne W)as(_ & Away).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(live_cache_disjoint (w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia) Blocks In(indexed_slot_structural _ _ _ Slot))as Out.
apply Away;unfold cache_cell in Out;tauto.
Qed.
End Qzad2.

Module Qzad3.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz6d3.
Import Qz8fa Qz8f9.
Import Qzac4 Qzac5 Qz935 Qz9ed Qz92d Qz921 Qz8d4 Qz40c.
Import Qzad1 Qzac7 Qzad2.
Theorem framed_indexed_interior_branch_row (track:bool) {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->reached Qz1d.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")oldslot ->has_word s(strlit "result")root ->indexed_child_slot live kinds oldslot ->memory s oldslot=Word node ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_row,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "result")root /\
(has_word t(strlit "go")(n2w 0) \/exists i,i<16 /\let slot:=slot_address node i in let child:=theWord(memory t slot)in
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")slot /\has_word t(strlit "node")child /\live_child live child).
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((framed_stored_branch_dispatch track) start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz & Tz & Bz & R & Action).
assert(Sz:has_word z(strlit "slot")oldslot /\has_word z(strlit "result")root).
{ split;unfold has_word;[rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I)|rewrite(framed_sound(strlit "result")insert_choice eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct((framed_stored_interior_tail track) z fin h hp live kinds hdr oldslot node C Pz Tz Low Parent(or_intror In)(proj1 Sz)R Tail)as(Pf & Tf & Bf & Result & Cell & Away & Select).
split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ (proj2 Sz))|]]]].
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i & Small & On & S & Ch & Valid)].
- left;repeat(apply leave_word;[discriminate|]);exact(Go _ Done).
- assert(Before:memory z oldslot=Word node).
{ rewrite((framed_running_branch_slot_frame track) start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice On oldslot Parent);exact Old. }
assert(Mem:forall a,memory fin a=memory z a)by(intros a;destruct(decide(a=oldslot))as[->|Other];[rewrite Cell,Before;reflexivity|exact(Away _ Other)]).
destruct(Select _ _ S Ch)as(Sf & Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[repeat(apply leave_word;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition indexed_interior_branch_row {F} := @framed_indexed_interior_branch_row true F.
End Qzad3.

Module Qzad4.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz314 Qz465 Qz3af Qz49 Qz3ac.
Import Qz8d6.
Import Qz8f4.

Import Qz8fa.
Import Qzac6 Qzac7 Qz935 Qz921 Qz9ed Qzacf Qzad0 Qz40c Qz911 Qz8d4.
Definition indexed_interior_insert_loop {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds root slot child key len level ptr size,
reached Qz1d.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "go")(n2w 1) ->
has_word s(strlit "result")root ->has_word s(strlit "slot")slot ->has_word s(strlit "node")child ->memory s slot=Word child ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->live root ->live_child live child ->indexed_child_slot live kinds slot ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Theorem indexed_branch_root_loop {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_interior_insert_loop start h hdr lower ->
reached Qz1d.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "go")(n2w 1) ->has_word s(strlit "slot")(n2w 0) ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->live node ->kinds node=branch_block ->node<>n2w 0 ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->
evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
Proof.
intros M B Low Later At Go Slot N Pool Table In Kind Nz Buf Keys Bound E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1d.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_root_branch_row start(dec_clock s)u h hp live kinds hdr node key len level ptr size M Site Pool In Kind Nz N Slot Buf Keys Bound Low Table Row)as(P & T & KeyB & Result & Act).
destruct Act as[Off|(i & Small & On & Sl & Nd & Ch)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists node;split;[exact Result|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj P(or_intror In))|exact T]].
+ assert(Next:reached Qz1d.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
set(slot:=slot_address node i)in *;set(child:=theWord(memory u slot))in *.
apply(Later u t hp live kinds node slot child k l lev v n Next On Result Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact In|exact Ch|exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End Qzad4.

Module Qzad5.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.
Import Qz916 Qz911 Qz918 Qz87c.
Import asm.
Import Qz919 Qz8d4 Qza72 Qza7a Qz92b Qz925 Qz921 Qz9ed.
Theorem assigning_retained_index_leaf {F}(start s t:state 64 F) h hp live kinds hdr key len level dst:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
has_word t dst hp /\retained_path_root s t h hp live kinds hp leaf_block /\sponge_block_table t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
unfold null_leaf_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[ptr|],(FLOOKUP(locals s)(strlit "vlen")) as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:has_word entry(strlit "nib")(key+level)%w /\has_word entry(strlit "nlen")(len-level)%w)
by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr") ltac:(cbn;tauto)) as(p & Pt);destruct(Sc(strlit "vlen") ltac:(cbn;tauto)) as(l & Vl).
pose proof(split_buffer_suffix s h hp live kinds key len level Buffer Bound)as Suffix.
destruct(returning_leaf_constructor start entry z h hp live kinds hdr (key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R & _ & Tab & _).
destruct(split_allocated_leaf start entry z h hp live kinds (key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_ & Pz & Bz).
subst v;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply retained_fresh_root;[exact Pool|exact Pz|exact Bz]|exact Tab]].
Qed.
End Qzad5.

Module Qzad6.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz6d3.
Import Qz8fa Qz8f9.
Import Qzac4 Qzac5 Qz935 Qz9ed Qz92d Qz921 Qz8d4 Qz40c.
Import Qzad1 Qzac7 Qzad2.
Import Qzad5 Qza7a Qz919 Qz911.
Lemma indexed_child_slot_inherited (live more:word 64->Prop)(kinds ks:word 64->trie_block_kind) slot:
(forall n,live n ->more n /\ks n=kinds n) ->indexed_child_slot live kinds slot ->indexed_child_slot more ks slot.
Proof. intros Grow(n & In & Cases);destruct(Grow n In)as(M & K);exists n;rewrite K;auto. Qed.
Theorem indexed_interior_null_row {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")root /\path_returned_root t h root /\sponge_block_table t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _ (n2w 0)(n2w 0)Nd)as Test;rewrite(take_true _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K & Len & Lv & _).
destruct(assigning_retained_index_leaf start en z h hp live kinds hdr key len level(strlit "r") M Base Leaf Pool Buf Low Table K Len Lv Bound Choice)as(R & (nh & more & ks & Pz & Fresh & _ & Grow & _) & Tz).
assert(Kept:forall k w,framed k (panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")null_leaf_args)=true ->has_word en k w ->has_word z k w).
{ intros k w Fr H;unfold has_word;rewrite(framed_sound k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:has_word z(strlit "slot")slot /\has_word z(strlit "result")root /\has_word z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(stored_interior_tail z fin h nh more ks hdr slot hp C Pz Tz Low(indexed_child_slot_inherited _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf & Tf & _ & Result & _).
assert(Done:has_word fin(strlit "go")(n2w 0))by(unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply leave_word;[discriminate|]);exact Done|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ Rs)|split;[apply pool_returned_root;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End Qzad6.

Module Qzad7.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz8f3 Qz36c Qz8f2 Qz383 Qz3ac.
Import Qz92a Qza9a Qza7a.
Theorem retained_leaf_split_end {F}(start s t:state 64 F) h hp live kinds nib pl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
destruct(tail_retained_extension start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R & P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qzad7.

Module Qzad8.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz92a Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qzad7 Qza7a.
Theorem retained_leaf_split_binding {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:split_local_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:split_local_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & ChildKind & Grow & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
destruct(retained_leaf_split_end start after u h next more ks ek pl hp ret M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) Live X Y Z End)as(r & k & R & nh & final & tags & Pf & Member & Kr & Grow2 & Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1 & K1);destruct(Grow2 n V1)as(V2 & K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End Qzad8.

Module Qzad9.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qzad8 Qza7a.
Theorem retained_leaf_prefix {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Qz30a.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
assert(Params:has_word after(strlit "ek")ek /\has_word after(strlit "el")el /\has_word after(strlit "rk")rk /\has_word after(strlit "rl")rl /\has_word after(strlit "pl")pl /\has_word after(strlit "vptr")ptr /\has_word after(strlit "vlen")size)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X & Y & U & V0 & Z & P0 & L0).
destruct(retained_leaf_split_binding start after u h hp live kinds ek el rk rl pl ptr size ret M B Site (P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r & kind & R & nh & more & ks & Pf & In & Kind & Grow & Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End Qzad9.

Module Qzada.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz922 Qz4c Qz40c Qz91f.
Theorem pool_node_change_with_result {F}(s t:state 64 F) h hp live kinds node offsets p outcome:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)) ->
evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(trie_graph_assertion kinds live)(memory t) ->
writes_within(node_changed node offsets)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros(out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & Graph & Paths & Keys) In Off Run G Post W.
pose proof(w2n_lt hp) as Lim.
assert(InNode:forall a,node_changed node offsets a ->live_node_cell live kinds a).
{ intros a(i & I & ->);destruct(Off i I) as(Size & Safe);exact(proj1(node_offset_frame live kinds (w2n hp) node i ltac:(lia) Blocks In Size Safe)). }
split.
- destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia) Blocks In Off Paths Keys Run W) as(New & High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch) as(x & Ix & Le & _);specialize(Above x Ix);rewrite frame_slot_offset in Le by lia;lia].
- intros k l ((Slice & Disj) & Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(frame_key_slice s t p outcome k l(w2n hp)(node_changed node offsets) Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End Qzada.

Module Qzadb.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz911 Qz922.
Import Qzada Qza7a Qz921.
Theorem retained_matched_leaf {F}(s t:state 64 F) h hp live kinds n ptr len ret:
code s=guest_table ->split_path_pool s h hp live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\retained_path_root s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(Qz908.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:Qz39b.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(pool_node_change_with_result s t h hp live kinds n [48;56] leaf_probe _ Pool In Offs E G Post W)as(Pt & Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End Qzadb.

Module Qzadc.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qzad9 Qzadb Qza7a.
Theorem insert_retained_leaf {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r /\retained_path_root s t h hp live kinds r k.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w) as[ek] eqn:K;destruct(memory s(node+n2w 40)%w) as[el] eqn:L.
assert(Path:path_block(kinds node)) by(left;exact Kind).
assert(Old:split_buffer s h hp live kinds ek el) by(split;[eapply stored_graph_key;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na L A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached Qz1d.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;exact(retained_matched_leaf en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Args:has_word mid(strlit "ek")ek /\has_word mid(strlit "el")el /\has_word mid(strlit "rk")rk /\has_word mid(strlit "rl")rl /\has_word mid(strlit "vptr")ptr /\has_word mid(strlit "vlen")size)by(unfold has_word;rewrite Loc;auto 7).
destruct Args as(X1 & Y1 & X2 & Y2 & V1 & V2).
destruct(retained_leaf_prefix start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r & tag & R & nh & more & ks & Pf & Member & Kr & Grow & Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
Qed.
End Qzadc.

Module Qzadd.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qz934 Qz923 Qz6d3 Qzca Qz307 Qz8ac Qz30c Qz922.
Import Qzadc Qza7a Qz935.
Lemma assign_retained_leaf {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,has_word t dst r /\retained_path_root s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply assigned_call_clock;exact E]]]. }
unfold args in Args;cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "node"))) with(FLOOKUP(locals s)(strlit "node")) in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(function_body guestFn__insert_into_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd & K & Ln & P & Sz).
destruct(insert_retained_leaf start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run) as(r & tag & -> & Post).
exists r,tag;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem retained_leaf_dispatch {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_choice,s)=(None,t) ->exists r tag,has_word t(strlit "r")r /\retained_path_root s t h hp live kinds r tag /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 1) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test)) as Call.
assert(Args:leaf_row_keys u key len level ptr size).
{ unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk & Ul & Ue & Uv & Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(assign_retained_leaf start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Choice) as(r & tag & R & nh & more & ks & Pf & Member & KindR & Grow & Bf).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply leave_word;[congruence|].
destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qzadd.

Module Qzade.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz6d3.
Import Qz8fa Qz8f9.
Import Qzac4 Qzac5 Qz935 Qz9ed Qz92d Qz921 Qz8d4 Qz40c.
Import Qzad1 Qzac7 Qzad2.
Import Qzad5 Qza7a Qz919 Qz911.
Import Qzad6 Qzadd Qza61 Qz92b.
Theorem indexed_interior_leaf_row {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")root /\path_returned_root t h root /\sponge_block_table t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(split_buffer_suffix s h hp live kinds key len level Buf Bound)as Suffix.
destruct(retained_leaf_dispatch start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r & tag & R & (nh & more & ks & Pz & Fresh & _ & Grow & _) & Loc).
pose proof(stored_leaf_dispatch_table start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:has_word z(strlit "slot")slot /\has_word z(strlit "result")root /\has_word z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl & Rs & Off).
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
destruct(stored_interior_tail z fin h nh more ks hdr slot r C Pz Tz Low(indexed_child_slot_inherited _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf & Tf & _ & Result & _).
assert(Done:has_word fin(strlit "go")(n2w 0))by(unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply leave_word;[discriminate|]);exact Done|split;[repeat(apply leave_word;[discriminate|]);exact(Result _ Rs)|split;[apply pool_returned_root;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End Qzade.

Module Qzadf.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qzad1 Qzac7 Qzac5 Qz308 Qz727 Qzad6.
Definition insertion_parent (live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=
slot=n2w 0 \/(live root /\indexed_child_slot live kinds slot).
Lemma insertion_parent_inherited live kinds more ks root slot:
(forall n,live n ->more n /\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow [Z|(In & S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply indexed_child_slot_inherited;eassumption]]. Qed.
Theorem framed_stored_insert_tail (track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->
live r ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->has_word s(strlit "r")r ->evaluate(insert_tail,s)=(None,t) ->
exists pub,live pub /\has_word t(strlit "result")pub /\split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
(memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\
forall next child,has_word s(strlit "next_slot")next ->has_word s(strlit "next_node")child ->has_word t(strlit "slot")next /\has_word t(strlit "node")child.
Proof.
intros C Pool T Low [->|(In & Par)] Live Sl R0 R E.
- destruct(root_insert_tail_frame s t r C Sl R E)as(Res & Mem & Gl & Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _).
destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(Pt & Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((framed_stored_interior_tail track) s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live) Sl R E)as(Pt & Tt & Buf & Root & Cell & Away & Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros [Before|Zero] a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold write_parent_link in *;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(seq_done _ _ _ _ Run)as(u & Put & Rot).
unfold write_parent_link in Put;pose proof(branch_guard s _ (n2w 0)(n2w 0) Sl)as G;rewrite(take_true _ _ _ _ G)in Put;rewrite(assign_from_word _ _ _ _ _ R Put)in Rot;rewrite(rotate_memory _ _ Rot);reflexivity.
Qed.
Definition stored_insert_tail {F} := @framed_stored_insert_tail true F.
End Qzadf.

Module Qzae0.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qzaa4 Qzab6 Qzaa3 Qz78.
Import Qz728 Qz8f6 Qz8fe Qz8fc Qz51 Qz52 Qz30b Qzac7.
Theorem framed_stored_matched_extension (track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:
code s=guest_table ->split_path_pool s h hp live kinds ->(index_table_frame track) s hdr ->live node ->kinds node=extension_block ->
has_word s(strlit "node")node ->evaluate(extension_matched,s)=(None,t) ->
let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\
has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\
live_child live child /\indexed_child_slot live kinds slot /\memory t=memory s /\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(setup_selected_slot false _ s t node slot N(increment_eval s _ node(n2w 48) N)Setup)as(S & V).
destruct(child_setup_link false _ s t node N Setup)as(Mem & R & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(read_only_sound no_reads (@no_reads_sound F) extension_matched eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D & _ & BE & _);destruct(split_read_frame s t h hp live kinds Mem Gl D BE)as(P & Buf).
split;[exact(P Pool)|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(matched_sets_go s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition stored_matched_extension {F} := @framed_stored_matched_extension true F.
End Qzae0.

Module Qzae1.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.

Import Qz8fc.
Import Qz8fd Qz8fe Qz87c Qz7f.
Import asm.
Import Qz8ff Qz778 Qz82e Qz899 Qz6be Qz6bc.
Import Qz900 Qza75 Qz925 Qza7a Qz9ed Qza8 Qz921 Qz8d4.
Definition retained_suffix_update {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,
reached Qz1d.entry_call start split_suffix_body s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->
split_buffer s h hp live kinds seg sl ->split_buffer s h hp live kinds rk rl ->sponge_block_table s hdr ->
has_word s(strlit "br")br ->has_word s(strlit "child")child ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(split_suffix_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord br /\retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Theorem retained_extension_split_body {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->
reached Qz1d.entry_call start split_extension_body s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
split_buffer s h hp live kinds rk rl ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->has_word s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->
evaluate(split_extension_body,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\retained_path_root s t h hp live kinds hp branch_block /\sponge_block_table t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(x & last & Read & _ & At1 & Run1 & ->).
pose proof(node_field_value s node 32 seg x N Seg Read) as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1) as(y & end2 & Read2 & _ & At2 & Run2 & ->).
pose proof(node_field_value a node 40 sl y Na Size Read2) as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
assert(Nb:has_word b(strlit "node")node) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2) as(z & end3 & Read3 & _ & At3 & Run3 & ->).
destruct(memory s(node+n2w 48)%w) as[child] eqn:Cell;pose proof(node_field_value b node 48 child z Nb Cell Read3) as ->.
set(c:=set_var(strlit "child")(ValWord child)b) in *.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At3 Run3) as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & Shape & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
pose proof(path_code _ _ (proj1 M) _ _ At3) as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
pose proof Pool as(_ & _ & _ & H0 & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(branch_fresh en u hp val Code H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tu:sponge_block_table u hdr)by(apply(sponge_block_table_frame en u hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(split_allocated_branch start en u h hp live kinds val M B Enter Pool Alloc)as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "br")hp /\has_word after(strlit "child")child /\has_word after(strlit "seg")seg /\has_word after(strlit "sl")sl /\has_word after(strlit "rk")rk /\has_word after(strlit "rl")rl /\has_word after(strlit "pl")pl /\has_word after(strlit "vptr")ptr /\has_word after(strlit "vlen")size).
{ unfold after,c,b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br & Ch & Se & Sl & K & L & Pf & Pt & Sz).
pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind) Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(live_child live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(live_child live child)in Edge.
destruct(retained_fresh_root en u h hp live kinds _ branch_block Pool New Keep)as(nh & more & ks & Pu & BrLive & BrKind & Grow & Preserve).
assert(NewChild:live_child more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R & (endhp & finlive & finks & Pfin & Mem & Rkind & Grow2 & Last) & Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2 & K2);destruct(Grow2 n V2)as(V3 & K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End Qzae1.

Module Qzae2.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.

Import Qz8fc.
Import Qz8fd Qza7a Qza99 Qza2a Qz8d4 Qz921 Qz9ed.
Theorem retained_split_wrap {F}(start s t:state 64 F) h hp live kinds hdr seg pl br:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start extension_wrap s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg pl ->live br ->sponge_block_table s hdr ->w2n hdr<=w2n h ->has_word s(strlit "seg")seg ->has_word s(strlit "pl")pl ->has_word s(strlit "br")br ->
evaluate(extension_wrap,s)=(None,t) ->exists r k,has_word t(strlit "r")r /\retained_path_root s t h hp live kinds r k /\sponge_block_table t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in extension_wrap in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no) end.
change(evaluate(If test alloc direct,s)=(None,t)) in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice.
destruct(eval s test) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G)) as Side.
destruct(negb _) eqn:T in Choice,Side.
- destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Enter:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Se,Pl,Br in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")seg /\has_word en(strlit "nlen")pl /\has_word en(strlit "child")br).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N & L & C).
pose proof(split_extension_table start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(split_allocated_extension start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> & Pz & Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(retained_fresh_root s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t)) in Choice.
rewrite(assign_from_word _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End Qzae2.

Module Qzae3.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.

Import Qz8fc.
Import Qz8fd Qz8fe Qz87c Qz7f.
Import asm.
Import Qz8ff Qzae1 Qzae2 Qza7a Qz92b Qza75 Qz921 Qz9ed Qz8d4.
Theorem retained_extension_mismatch {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->reached Qz1d.entry_call start extension_mismatch s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "pl")pl ->
memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->
evaluate(extension_mismatch,s)=(None,t) ->exists r tag,has_word t(strlit "r")r /\retained_path_root s t h hp live kinds r tag /\sponge_block_table t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in extension_mismatch in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es extension_wrap,s)=(None,t)) in E.
pose proof(normal_bind_clock _ _ _ _ _ s t E) as Tick.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & fin & Args & Look & Run & Wrap & ->).
assert(Call:Qz7e.entry_call s(strlit "_split_extension")es pc ls rt) by(exists vs;auto).
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))) by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(split_extension_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "node")node /\has_word en(strlit "rk")(key+level)%w /\has_word en(strlit "rl")(len-level)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size /\has_word en(strlit "pl")pl).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd & Rk & Rl & Pt & Sz & Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(retained_extension_split_body start en z h hp live kinds hdr node (key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(split_buffer_suffix s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh & more & ks & Pz & BrIn & BrK & Grow & Keep) & Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(End:reached Qz1d.entry_call start extension_wrap after) by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW & PlW & BrW);pose proof(pool_stored_buffer s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(retained_split_wrap start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(split_buffer_prefix s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r & tag & R & (endhp & final & tags & Pfin & Mem & Kr & G2 & K2) & Tfin).
exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1 & Eq);destruct(G2 n A1)as(A2 & Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End Qzae3.

Module Qzae4.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz995 Qz68b Qz68d.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
End Qzae4.

Module Qzae5.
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

Import Qz67a Qz5c4.
Theorem live_mark_keeps_later_row {F}(s t:state 64 F) owner hp src frontier dst stop size stride later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n heap_limit ->record_offset later+8<=72 ->
leaf_table_slot s owner 8 src ->live_heap_table s frontier src size stride ->table_key_width size ->w2n src+88<=w2n frontier ->stored_record_table s owner dst stop later ->
has_word s(strlit name)key ->evaluate(mark_read_call 8 name,s)=(None,t) ->
stored_record_table t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh (Field & Dh & Later) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(live_heap_table(state_frame s)frontier src size stride)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as ((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord pos size stride cap next hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) (proj2 Bound) ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold gas_cell;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(empty_header_transport s t stop stop dst _ _ _ Later (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply(Frame dst 88);try lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzae5.

Module Qzae6.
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

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz186 Qz64b Qz649 Qz5c4.
Local Lemma confined_first_mark {F}(s t:state 64 F) owner hp src frontier row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n heap_limit ->
record_offset row+8<=72 ->stored_record_table s owner src frontier row ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
globals t=globals s /\leaf_table_slot t owner(record_offset row)src /\
live_heap_table t frontier src (record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off (Slot & Bound & Initial) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size row)(record_stride row) no_segments)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size row)(record_stride row) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & Ready).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D & Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold gas_cell in *;rewrite <-Field.
change(memory(state_frame t)(owner+n2w(record_offset row))%w=memory(state_frame s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size row)(record_stride row) cap (n2w 1) hp key
(n2w 1) rv owner 72 Me Hp ltac:(lia) (proj2 Lim) ltac:(unfold cap;lia) T K V _ Floor ltac:(lia) ltac:(lia) _ Call _ _).
+ left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+ unfold table_outside_segment,segment_apart;pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _);repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+ change(ready_routed_table(state_frame t)src ks ns ord (record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(singleton_ready_routed fin src ks ns ord (record_key_size row)(record_stride row)cap ltac:(unfold cap;lia) Ready).
+ change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
Qed.
Local Lemma confined_first_rows {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz996.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
exists owner hp src frontier, mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\heap_ptr_at after hp /\
leaf_table_slot after owner 8 src /\live_heap_table after frontier src 20 24 /\
forall later,List.In later (List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,stored_record_table after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached Qz1d.entry_call start Qz996.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(mapped_preserved _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(ordered_row_member _ _ _ _ _ later Member More)as(tab & stop & Gap & Dst & Bound).
destruct(first_mark_keeps_later_row mark after owner hp src frontier tab stop (Build_record_table 8 20 24 32) later "addr" target
Map G H Low ltac:(lia) Gap (conj Bound(proj2 Limit)) Off Src Dst Key Mark)as(_ & Later).
exists tab,stop;auto.
Qed.
End Qzae6.

Module Qzae7.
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

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz183 Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qzdb.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz993 Qz2a0.
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz995 Qz68b Qz68d.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
End Qzae7.

Module Qzae8.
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
Import Qz51 Qz680 Qz69e Qz17e Qza4.
Definition observed_code_row {F}(s:state 64 F) owner tab stop:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\leaf_table_slot s owner 40 tab /\
live_heap_table s stop tab 52 56.
Lemma code_row_frame_cells {F}(s t:state 64 F) owner tab stop:
code_row_at s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->gas_cell t owner 40=gas_cell s owner 40 ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->code_row_at t owner tab stop.
Proof.
intros(Ts & (Dom & Field) & Fit & Table) Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(empty_header_transport s t stop stop tab _ _ _ Table (N.le_refl _) Addr Header)].
Qed.
Lemma code_row_same_data {F}(s t:state 64 F) owner tab stop:
code_row_at s owner tab stop ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->code_row_at t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(code_row_frame_cells s t _ _ _ R);unfold gas_cell;intros;congruence.
Qed.
Lemma observed_code_same_data {F}(s t:state 64 F) owner tab stop:
observed_code_row s owner tab stop ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
observed_code_row t owner tab stop.
Proof.
intros(Ts & (D & Sl) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End) Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 52 56 7 (2*half) pos next Ready (proj2 Bound) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma code_row_through_storage_key {F}(s t:state 64 F) owner tab stop buf val:
mapped s ->code_row_at s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return val),t) ->code_row_at t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(storage_key_range s t buf val (proj1 M) Buf ltac:(pose proof(w2n_lt owner);lia) E)as(G & Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(code_row_frame_cells s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qzae8.

Module Qzae9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz63 Qz4b Qz162 Qz17 Qz1 Qz159 Qz79b Qz5d2 Qz3ac Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz356 Qz40a.
Definition empty_sender_call:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition empty_sender_test:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma get_account_shape:function_body guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If empty_sender_test empty_sender_call panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma empty_sender_call_frame {F}(s t:state 64 F) hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(empty_sender_call,s)=(None,t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold empty_sender_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One))) by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
cbn [list.LENGTH list.MAP list.ZIP] in Run;destruct(clock s=?0) in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en)) as[[r|] z] eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _) in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _) in Run;[injection Run as <-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(empty_account_preserves_older st z hp _ Map Hp Lim E) end.
Qed.
Theorem sender_account_from_optional {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\
lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One))) by(vm_compute;reflexivity).
rewrite(proj1 Map) in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(tx_heap_env_sound(w2n hp)(strlit "get_account_optional") eq_refl args _ ls _ L (dec_clock s) z _ Map
ltac:(exists hp;split;[exact Hp|lia]) Get) as(cur & H & Lo & Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
destruct(returning_sequence (If empty_sender_test empty_sender_call panLang.Skip) _ _ _ _ eq_refl Tail) as(u & Test & End).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval u _) in End;[|discriminate End];destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test) as[(flag & _ & _ & Call)| ->];[|intros;reflexivity].
intros a Old;apply(empty_sender_call_frame b u cur (mapped_preserved _ _ _ _ Get Map) H Hi Call);lia.
Qed.
End Qzae9.

Module Qzaea.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz9e3 Qz630 Qz3a5 Qz634 Qz5d9 Qz5db Qz19d.
Example nibble_key_checked:
List.forallb(entry_ok nibble_key after_mpt_calls)(functions guestAst)=true /\
keeps_key nibble_key after_mpt_calls after_mpt_startup=true /\
keeps_key nibble_key after_mpt_calls message_wrapper=true /\
List.forallb(excluded_entry message_entry_observer before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry message_entry_observer Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma before_wrapper_site {F} a b(s u:state 64 F):code s=guest_table ->
message_entry_observer(Seq a b)=false ->excludes_site message_entry_observer before_database_calls a=true ->
reached(Seq a b)s message_wrapper u ->exists t,evaluate(a,s)=(None,t) /\reached b t message_wrapper u.
Proof.
intros C Off Clean Path;assert(Mark:message_entry_observer message_wrapper=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1(proj2(proj2(proj2 nibble_key_checked)))) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qzaea.

Module Qzaeb.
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
Import Qz4d2 Qz4be Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz4b3 Qz52 Qz464 Qz9c3 Qz6cc Qz2b7 Qz466 Qz461 Qz31f Qz19d Qz51 Qz2b8 Qz2f5 Qz4c1.
Import Qzae9 Qz191 Qz890 Qzaea Qz995 Qz9b6 Qz1a3 Qz7e.
Import extra.
Definition account_read_names:=Eval vm_compute in grow_preparation 18 [strlit "get_account"].
Definition account_read_member f:=existsb(fun g=>bool_decide(f=g))account_read_names.
Example account_ts_frame:
forallb(Qz2f5.entry_ok(strlit "ts")account_read_member)(functions guestAst)=true /\
keeps_key(strlit "ts")account_read_member(function_body guestFn_get_account)=true /\
keeps_key(strlit "ts")account_read_member(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma code_row_from_account_return {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls val z, extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args /\
lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at z owner tab stop ->code_row_at t owner tab stop.
Proof.
intros M H Hi Run;destruct(sender_account_from_optional s t hp ret M H Hi Run)as(args & ls & val & z & A & L & Get & Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T (Ts & Slot & Fit & Table).
destruct account_ts_frame as(Closed & Full & Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(run_keeps_key _ _ Closed (function_body guestFn_get_account,s) (proj1 M) Full _ _ Run).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M) Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(empty_header_transport z t stop stop tab _ _ _ Table (N.le_refl _) Dom).
intros off Small;unfold gas_cell;rewrite Frame;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzaeb.

Module Qzaec.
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
Import Qz4d5 Qz199 Qzd7.
Import Qz4d Qz162 Qz4d3 Qz4d4 Qz49 Qz4c Qza8 Qz4b.
Local Opaque evaluate guest_table.
Import Qzae8 Qz9c3 Qz9c4 Qz67a Qz680 Qz5c5 Qz655 Qz525 Qz183 Qz681 Qz73d Qz6b0 Qz5c7 Qz186 Qz2f5 Qz46 Qz5c4 Qz69e Qz1.
Theorem new_environment_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 200 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import Qzaeb.
Local Definition ctor (env:bool):=(if env then function_body guestFn_te_new else function_body guestFn_msg_new).


Lemma code_row_older_memory {F}(s t:state 64 F) (hp owner tab stop:word 64):
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp ->
(code_row_at s owner tab stop \/observed_code_row s owner tab stop) ->
code_row_at t owner tab stop \/observed_code_row t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:gas_cell t owner 40=gas_cell s owner 40)by(unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts & (D & Field) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End)].
- left;apply(code_row_frame_cells s t owner tab stop Empty G Dom Slot);intros off Small.
unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 52 56 7 (2*half) pos next Ready (proj2 Bound) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 52 56 (2*half) stop Lay End seg len Member);apply Same;lia.
Qed.
End Qzaec.

Module Qzaed.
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
Import Qz3 Qz5 Qz1 Qz42 Qz44.
Open Scope N_scope.
Import Qz6a Qz69 Qz10c Qz2 Qz107.
Local Opaque evaluate.
Import Qz134.
Lemma nonzero_prefix_loop {F} bs (s:state 64 F) p i n :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s (strlit "n") n ->
w2n i+N.of_nat(List.length bs)<=w2n n -> length_bytes s p i bs ->zero_flag bs=n2w 0 ->
checks s (While (fst zero_parts) (snd zero_parts))
(fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as [|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;
change (fst zero_parts) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")))=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change (w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n) in Bound;rewrite Nat2N.inj_succ in Bound.
assert (D:(w2n i <? w2n n)=true) by (apply N.ltb_lt;lia).
rewrite D in E;cbn [ValWord] in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as [Byte Rest];rewrite (zero_step_result (dec_clock s) p i b P I Byte) in E.
destruct (decide (b=n2w 0)) as [Z|NZ].
+ set (u:=set_var idx_key (ValWord(next_acc i)) (dec_clock s)) in *.
eapply (IH u (next_acc i));[| | | | | |exact E].
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
* unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
* unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;rewrite N.mod_small by (pose proof(w2n_lt n);lia);lia.
* eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Rest].
* subst b;exact Nonzero.
+ injection E as <- <-;reflexivity.
Qed.
Theorem is_zero_bytes_nonzero_prefix {F} (s t:state 64 F) p n bs v :
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
N.of_nat(List.length bs)<=w2n n -> length_bytes s p (n2w 0) bs ->zero_flag bs=n2w 0 ->
evaluate(zero_bytes,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert (H:checks s zero_bytes (fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply checks_dec;intros i [= <-];apply checks_seq.
set (st:=set_var idx_key (ValWord(n2w 0)) s).
assert (V:has_word st (strlit "p") p /\ has_word st idx_key (n2w 0) /\ has_word st (strlit "n") n).
{ unfold st,has_word,idx_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as (P' & I & L');intros r u R;pose proof (nonzero_prefix_loop bs st p (n2w 0) n P' I L' Width (length_bytes_data s st _ _ _ eq_refl eq_refl eq_refl Bytes) Nonzero r u R) as Post.
destruct r as [res|];[destruct res;exact Post|];contradiction. }
exact (H _ _ E).
Qed.
End Qzaed.

Module Qzaee.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Lemma no_code_dispatch_memory {F} (s t:state 64 F) msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word(n2w 0) ->
evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Zero Run.
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in Run;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in Run;injection Run as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Zero) as Read;unfold Qz1.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in Run;rewrite(evaluate_eqn(Seq x y)) in Run end.
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body eval] in Run.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord(n2w 0:word 64))) in Run.
cbn in Run.
repeat first [rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run
|rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run].
destruct(_<=?_) in Run;injection Run as _ <-;reflexivity.
Qed.
End Qzaee.

Module Qzaef.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Definition lookup_branch:prog 64:=match prologue_dispatch with Dec _ _ _ (Seq (If _ b _) _)=>b|_=>panLang.Skip end.
Definition index_misses {F} (s:state 64 F) addr:=forall (entry last:state 64 F) rv,
memory_globals entry=memory_globals s ->has_word entry(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma missed_lookup_memory {F} (s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->index_misses s addr ->
evaluate(lookup_branch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0) in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
pose proof(index_read_only entry last out (proj1 M) Run) as Safe.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run) in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
lazymatch type of E with context[FLOOKUP (locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi")) with (Some(ValWord(n2w 0:word 64))) in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;injection E as _ <-;exact Safe.
Qed.
Import Qzaee Qz52.
Definition lookup_suffix:prog 64:=match prologue_dispatch with Dec _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Lemma lookup_suffix_memory {F}:@preserves_data F lookup_suffix.
Proof. apply(read_only_sound no_reads no_reads_sound);reflexivity. Qed.
Lemma missed_dispatch_memory {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
index_misses s addr ->evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ exact(no_code_dispatch_memory s t msg r Msg Ca E). }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qz1.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
pose proof(missed_lookup_memory entry u addr o M eq_refl Miss P) as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(lookup_suffix,u)) as [q v] eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(lookup_suffix_memory u v q (eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M)) Q) Keep).
Qed.
End Qzaef.

Module Qzaf0.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Import Qzaef Qz384 Qz29e Qz55b.
Definition disable_test:=Cmp Equal (header_load(strlit "msg")168)(Const(n2w 0)).
Definition disabled_arm:=match lookup_branch with DecCall _ _ _ _ (If _ (Seq a _) _)=>a|_=>Skip end.
Lemma disabled_arm_memory {F}(s t:state 64 F)msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 168=panSem.Word(n2w 1) ->
evaluate(disabled_arm,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Flag E.
change(evaluate(If disable_test (Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")]) Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s disable_test)as[[[w]| |]|]eqn:T;try solve[injection E as _ <-;reflexivity].
assert(w=n2w 0).
{ unfold disable_test in T;cbn[eval]in T.
destruct(eval s(header_load(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(local_field_pointer s _ _ v R)as(p & P & Read);unfold has_word in P,Msg;rewrite Msg in P;injection P as <-.
rewrite Flag in Read;injection Read as <-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _ <-;reflexivity.
Qed.

Definition selected_index:=match lookup_branch with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma disabled_selected_memory {F}(s t:state 64 F)msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 168=panSem.Word(n2w 1) ->
evaluate(selected_index,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Flag E;change(evaluate(If (Cmp NotEqual (Var Local(strlit "pi"))(Const(n2w 0))) (Seq disabled_arm (Return(Const(n2w 1)))) Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _ <-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(disabled_arm,s))as[[exit|] u]eqn:A in E;pose proof(disabled_arm_memory s u msg _ Msg Flag A)as Kept.
+ injection E as _ <-;exact Kept.
+ rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _ <-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _ <-;reflexivity.
Qed.

Import Qzaee Qz52.
Definition installed_index_miss {F}(s:state 64 F) addr:=forall(entry last:state 64 F) rv,
state_frame entry=state_frame s ->has_word entry(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma guarded_lookup_memory {F} (s t:state 64 F) addr msg r:
mapped s ->has_word s(strlit "ca")addr ->has_word s(strlit "msg")msg ->(installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)) ->
evaluate(lookup_branch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0) in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
pose proof(index_read_only entry last out (proj1 M) Run) as Safe.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with selected_index in E;set(next:=st)in E end.
destruct(evaluate(selected_index,next))as[q u]eqn:End in E;injection E as _ <-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[selected_index lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _ <-;exact Safe. }
refine(eq_trans (disabled_selected_memory next u msg q _ _ End) Safe).
- unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold gas_cell;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma guarded_dispatch_memory {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
(installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)) ->evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ exact(no_code_dispatch_memory s t msg r Msg Ca E). }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qz1.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qz1.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
assert(Bind:has_word entry(strlit "msg")msg)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(guarded_lookup_memory entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(lookup_suffix,u)) as [q v] eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(lookup_suffix_memory u v q (eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M)) Q) Keep).
Qed.
End Qzaf0.

Module Qzaf1.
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
Import Qz3 Qz5 Qz1 Qz42 Qz44.
Open Scope N_scope.
Import Qz6a Qz69 Qz10c Qz2 Qz107.
Import Qz103 Qz134 Qz3d Qze4 Qz51 Qz52.
Local Opaque evaluate guest_table.
Import Qzaed Qzaf0 Qz135 Qz50 Qz134 Qz6a Qz17.
Theorem nonzero_index_prefix {F}(s:state 64 F) addr bs:
code s=guest_table ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->
zero_flag bs=n2w 0 ->installed_index_miss s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=guest_table)by(change(code(state_frame entry)=guest_table);rewrite Eq;exact C).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ rv eq_refl)) Run)
as(args & pc & ls & sh & ret & u & fin & Args & Lookup & Call & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Ce,zero_lookup_args in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(length_bytes_data s b);[exact(f_equal (@memory _ _) Eq)|exact(f_equal (@memaddrs _ _) Eq)|exact(f_equal (@be _ _) Eq)|exact Bytes]. }
assert(P:has_word b(strlit "p")addr /\has_word b(strlit "n")(n2w 18)).
{ split;unfold b,has_word;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(is_zero_bytes_nonzero_prefix b u addr(n2w 18) bs ret (proj1 P)(proj2 P) W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as <- _;reflexivity.
Qed.
End Qzaf1.

Module Qzaf2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz9bc Qz134 Qz6a Qzaf1 Qzaf0 Qz5.
Open Scope N_scope.

Definition high_address_bytes (hi:word 64):list(word 64):=
List.map(fun shift=>n2w ((N.shiftr(w2n hi)shift) mod 256))[24;16;8;0].
End Qzaf2.

Module Qzaf3.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a4 Qz6bc Qz384 Qz54c Qz50.
Definition byte_result {F}(s t:state 64 F) (dst value:word 64):=forall a,
loaded_byte t a=if decide(a=dst)then Some(w2w value)else loaded_byte s a.
Lemma encode_byte_step {F}(s t:state 64 F) p v off rhs value tail ret:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->eval s rhs=Some(ValWord value) ->
evaluate(Seq(StoreByte (local_offset_expr(strlit "p") off)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,has_word u(strlit "p")p /\has_word u(strlit "v")v /\byte_result s u (p+n2w off)%w value /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(seq_return_after _ _ _ _ _ (fun a b v R=>byte_assign_exit (StoreByte (local_offset_expr(strlit "p")off)rhs) eq_refl a b _ R) E)as(u & W & End).
pose proof(store_byte_locals _ _ _ _ W)as L.
destruct(scalar_byte_store s u _ _ _ value (local_offset_value s _ off p P) Val W)as[At Other].
exists u;split;[unfold has_word;rewrite L;exact P|split;[unfold has_word;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem encoded_word32 {F}(s t:state 64 F) p v ret:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
forall a,loaded_byte t a=
if decide(a=(p+n2w 3)%w)then Some(w2w v)else
if decide(a=(p+n2w 2)%w)then Some(w2w (word_lsr v 8))else
if decide(a=(p+n2w 1)%w)then Some(w2w (word_lsr v 16))else
if decide(a=(p+n2w 0)%w)then Some(w2w (word_lsr v 24))else
loaded_byte s a.
Proof.
intros P0 V0 Run;set(s0:=s)in *.
destruct(encode_byte_step s0 t p v 0 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24) _ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity) Run)as(s1 & P1 & V1 & B1 & Tail1).
destruct(encode_byte_step s1 t p v 1 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16) _ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity) Tail1)as(s2 & P2 & V2 & B2 & Tail2).
destruct(encode_byte_step s2 t p v 2 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8) _ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity) Tail2)as(s3 & P3 & V3 & B3 & Tail3).
destruct(encode_byte_step s3 t p v 3 (Var Local(strlit "v")) v _ ret P3 V3 V3 Tail3)as(s4 & P4 & V4 & B4 & Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _ <-;intro a.
change(loaded_byte (empty_locals s4) a)with(loaded_byte s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.

Import Qzaf2 Qz6a Qz69.
Lemma shifted_prefix_byte (v:word 64) n:
n2w ((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem word32_prefix {F}(s t:state 64 F) p v ret:
w2n p+4<=dimword 64 ->has_word s(strlit "p")p ->has_word s(strlit "v")v ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(high_address_bytes v).
Proof.
intros Fit P V Run;pose proof(encoded_word32 s t p v ret P V Run)as Bytes.
cbn[high_address_bytes List.map length_bytes next_acc].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
repeat split.
- exists(w2w (word_lsr v 24):word 8);split.
+ change(loaded_byte t (p+n2w 0)%w=Some(w2w (word_lsr v 24)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w (word_lsr v 16):word 8);split.
+ change(loaded_byte t (p+n2w 1)%w=Some(w2w (word_lsr v 16)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w (word_lsr v 8):word 8);split.
+ change(loaded_byte t (p+n2w 2)%w=Some(w2w (word_lsr v 8)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w v:word 8);split.
+ change(loaded_byte t (p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End Qzaf3.

Module Qzaf4.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzaf3 Qz1a4 Qz54c.
Lemma word_store_call {F} f body(s t:state 64 F) dst rhs tail ret p v:
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=guest_table ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->
evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->
exists en z rv,code en=guest_table /\has_word en(strlit "p")p /\ has_word en(strlit "v")v /\
(forall a,loaded_byte en a=loaded_byte s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\
evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma store32_earlier_bytes {F}(s t:state 64 F)p v rv:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->w2n p+4<=dimword 64 ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a<w2n p ->loaded_byte t a=loaded_byte s a.
Proof.
intros P V Fit Run a Earlier;rewrite(encoded_word32 s t p v rv P V Run a).
repeat match goal with |- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite frame_slot_offset in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition aligned_store_guard:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma unaligned_store_guard {F}(s:state 64 F)p:has_word s(strlit "p")p ->w2n p mod 8=4 ->
eval s aligned_store_guard=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[aligned_store_guard eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p (n2w 7)=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem store64_earlier_unaligned {F}(s t:state 64 F)p v ret:
code s=guest_table ->has_word s(strlit "p")p ->has_word s(strlit "v")v ->
w2n p mod 8=4 ->w2n p+8<=dimword 64 ->
evaluate(function_body guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n p ->loaded_byte t a=loaded_byte s a.
Proof.
intros C P V Off Fit Run a Early;cbv [function_body guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with aligned_store_guard in Run end.
rewrite(unaligned_store_guard s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(word_store_call _ _ s t (Var Local(strlit "p")) (panLang.Shift ast.Lsr (Var Local(strlit "v"))(Const(n2w 32))) _ ret p (word_lsr v 32) store32_lookup C P ltac:(cbn[eval];rewrite V;reflexivity) ltac:(exact Run))
as(en & z & rv & Ce & Pe & Ve & Data & B & Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(word_store_call _ _ u t _ (Var Local(strlit "v")) _ ret (p+n2w 4)%w v store32_lookup Cu (local_offset_value u _ 4 p P) V Tail)
as(en2 & last & rv2 & _ & P2 & V2 & Data2 & B2 & End).
rewrite evaluate_eqn in End;injection End as _ <-.
change(loaded_byte last a=loaded_byte s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite frame_slot_offset by lia;reflexivity).
rewrite(store32_earlier_bytes _ _ _ _ _ P2 V2 ltac:(lia) B2 a ltac:(lia)),Data2.
change(loaded_byte z a=loaded_byte s a);rewrite(store32_earlier_bytes _ _ p (word_lsr v 32) rv Pe Ve ltac:(lia) B a Early);apply Data.
Qed.
End Qzaf4.

Module Qzaf5.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzaf4 Qzaf3 Qz1a4 Qz54c Qzaf2 Qz6a Qz69.
Lemma high_prefix_frame {F}(s t:state 64 F)p hi:
(forall i,i<4 ->loaded_byte t(p+n2w i)%w=loaded_byte s(p+n2w i)%w) ->
length_bytes s p(n2w 0)(high_address_bytes hi) ->length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s (p+n2w i)%w b ->prefix_byte t (p+n2w i)%w b).
{ intros i b Small (w & R & ->);exists w;split;[change(loaded_byte t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[high_address_bytes List.map length_bytes next_acc];repeat rewrite word_add_n2w.
intros(B0 & B1 & B2 & B3 & _);repeat split.
- exact(One 0 _ ltac:(lia) B0).
- exact(One 1 _ ltac:(lia) B1).
- exact(One 2 _ ltac:(lia) B2).
- exact(One 3 _ ltac:(lia) B3).
Qed.
Theorem address_write_high_bytes {F}(s t:state 64 F)p hi mid lo ret:
code s=guest_table ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
has_word s(strlit "out")p ->has_word s(strlit "hi4")hi ->has_word s(strlit "mid8")mid ->has_word s(strlit "lo8")lo ->
evaluate(function_body guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(word_store_call _ _ s t (Var Local(strlit "out"))(Var Local(strlit "hi4")) _ ret p hi store32_lookup C P H Run)as(e1 & z1 & r1 & C1 & P1 & V1 & _ & R1 & T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(word_store_call _ _ u1 t _ (Var Local(strlit "mid8")) _ ret (p+n2w 4)%w mid Fn Cu1 (local_offset_value u1 _ 4 p P) M T1)
as(e2 & z2 & r2 & C2 & P2 & V2 & D2 & R2 & T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(word_store_call _ _ u2 t _ (Var Local(strlit "lo8")) _ ret (p+n2w 12)%w lo Fn Cu2 (local_offset_value u2 _ 12 p P) L T2)
as(e3 & z3 & r3 & C3 & P3 & V3 & D3 & R3 & T3).
rewrite evaluate_eqn in T3;injection T3 as _ <-.
apply(high_prefix_frame z1);[|exact(word32_prefix e1 z1 p hi r1 ltac:(clear -Fit;lia) P1 V1 R1)].
intros i Small;change(loaded_byte z3(p+n2w i)%w=loaded_byte z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply frame_slot_offset;clear -Fit J;lia).
rewrite(store64_earlier_unaligned e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) R3 (p+n2w i)%w ltac:(rewrite !A by (clear -Small;lia);clear -Small;lia)),D3.
change(loaded_byte z2(p+n2w i)%w=loaded_byte z1(p+n2w i)%w).
rewrite(store64_earlier_unaligned e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) R2 (p+n2w i)%w ltac:(rewrite !A by (clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End Qzaf5.

Module Qzaf6.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzaf4 Qzaf3 Qz1a4 Qz54c Qzaf2 Qz6a Qz69.
Import Qzaf5.
Definition fill_system_address key (hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma fill_lookup {F}(s:state 64 F) f ps body rt (vs:list(panSem.v 64)) pc ls sh:
FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
pc=body /\ls=FEMPTY |++ list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;auto|discriminate].
Qed.
Theorem fill_address_call_prefix {F} (s t:state 64 F) key p hi mid lo:
code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
evaluate(fill_system_address key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros C Ptr Align Fit Write;unfold fill_system_address in Write.
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(function_body guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(fill_lookup s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(address_write_high_bytes en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End Qzaf6.

Module Qzaf7.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a4 Qz131 Qzaf6.
Lemma address_body_range {F}(s t:state 64 F)p ret:
code s=guest_table ->has_word s(strlit "out")p ->w2n p+20<=dimword 64 ->
evaluate(function_body guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n p) 20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(call_store_range _ _ s t (Var Local(strlit "out")) _ _ ret p (w2n p) 20 store32_lookup C P
(fun u z rv _ Pu B=>st_be32_writes u z p rv (w2n p) 20 Pu ltac:(lia) ltac:(lia) ltac:(lia) B) Run)as(u & Lu & Cu & Wu & Tail).
assert(Pu:has_word u(strlit "out")p)by(unfold has_word;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ u t _ _ _ ret (p+n2w 4)%w (w2n p) 20 Fn Cu (local_offset_value u _ 4 p Pu)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv (w2n p) 20 Code Pb ltac:(lia) ltac:(lia) ltac:(lia) B) Tail)as(v & Lv & Cv & Wv & More).
assert(Pv:has_word v(strlit "out")p)by(unfold has_word;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ v t _ _ _ ret (p+n2w 12)%w (w2n p) 20 Fn Cv (local_offset_value v _ 12 p Pv)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv (w2n p) 20 Code Pb ltac:(lia) ltac:(lia) ltac:(lia) B) More)as(last & _ & _ & Wlast & End).
exact(writes_in_trans _ _ _ _ _ Wu (writes_in_trans _ _ _ _ _ Wv(writes_in_trans _ _ _ _ _ Wlast(return_writes_in _ _ _ _ _ _ End)))).
Qed.

Theorem address_call_range {F}(s t:state 64 F)key p hi mid lo:
code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->
evaluate(fill_system_address key hi mid lo,s)=(None,t) ->writes_in s t (w2n p) 20.
Proof.
intros C Ptr Fit W;unfold fill_system_address in W.
destruct(ordinary_call_exit _ _ _ _ _ W Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(function_body guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(fill_lookup s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(address_body_range en z p val C eq_refl Fit Call)end.
Qed.
End Qzaf7.

Module Qzaf8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qz3 Qz1 Qz5 Qz4b Qz63 Qz191 Qz93.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz400 Qz9bc Qzaf6.
Lemma allocation_memory {F}(s t:state 64 F)key size:
code s=guest_table ->evaluate(allocate_global_bytes key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold allocate_global_bytes in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in E.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Bytes:has_word entry(strlit "n")(n2w size)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B) as (base & At & Room & Lim & -> & Mem & G).
exact Mem.
Qed.
Definition signature_word key off (v:word 64):prog 64:=
Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization (key:mlstring):prog 64->Prop:=
| signature_done:signature_initialization key (panLang.Return(Const(n2w 0)))
| signature_store off value tail:off<=24 ->signature_initialization key tail ->
signature_initialization key (Seq(signature_word key off value)tail).
Inductive address_initializations:prog 64->Prop:=
| final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->
address_initializations(Seq(allocate_global_bytes key 32)tail)
| next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->
address_initializations(Seq(allocate_global_bytes key 24)(Seq(fill_system_address key hi mid lo)tail)).
Definition after_address key:prog 64:=match target_suffix key with Seq _ tail=>tail|_=>Skip end.
Lemma installed_address_initializations key:List.In key system_target_globals ->address_initializations(after_address key).
Proof.
intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|
apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End Qzaf8.

Module Qzaf9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qz3 Qz1 Qz5 Qz4b Qz63 Qz191 Qz93.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz400.
Import Qz162 Qzaf6 Qz1a4 Qzaf7 Qzaf8 Qz7f Qz46 Qz3e Qz8c.
Lemma signature_range {F} key p plan:signature_initialization key plan ->
forall(s t:state 64 F) ret,code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->
w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(return_writes_in s t _ ret _ _ Run).
- assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ s t _ _ _ ret (p+n2w off)%w (w2n p)32 Fn C (gas_address_eval s key p off Ptr)
(fun en last rv Ce D E=>st_be64_writes en last _ rv (w2n p)32 Ce D ltac:(lia) ltac:(lia) ltac:(lia) E) Run)as(u & _ & Cu & B & E).
apply(writes_in_trans _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.

Theorem suffix_earlier_word {F}plan:address_initializations plan ->
forall(s t:state 64 F)ret cursor cell,code s=guest_table ->heap_ptr_at s cursor ->
w2n cursor<=w2n heap_limit ->w2n cell+8<=w2n cursor ->
evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(returning_sequence (allocate_global_bytes key 32) _ _ _ _ eq_refl Run)as(u & Alloc & End).
destruct(allocate_global_layout s u key 32 hp C Heap Limit eq_refl Alloc)as(Room & _ & _ & G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(signature_range key hp tail Signature u t ret (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C) Ptr ltac:(pose proof(w2n_lt(heap_next hp(n2w 32)));lia) End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(allocation_memory _ _ _ _ C Alloc);reflexivity.
- destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Run)as(u & Alloc & T).
destruct(returning_sequence (fill_system_address key hi mid lo) _ _ _ _ eq_refl T)as(z & Fill & End).
destruct(allocate_global_layout s u key 24 hp C Heap Limit eq_refl Alloc)as(Room & Upper & _ & G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(address_call_range u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Fill)as B.
assert(Next:heap_ptr_at z(heap_next hp(n2w 24))).
{ unfold heap_ptr_at;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell (eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu) Next Upper ltac:(lia) End),
(proj2 B cell(or_introl Earlier)),(allocation_memory _ _ _ _ C Alloc);reflexivity.
Qed.
End Qzaf9.

Module Qzafa.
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
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz40a Qz357 ProtectedGlobal Qz356 Qz523.
Import Qz2ff Qz1a3 Qz9bb Qz5d7 Qz5e3 Qz5da Qz43c Qz400 Qz88e Qz437 Qz43b Qz321.
Import Qzaf6 Qz8c Qz50 Qz9bc Qzaf2 Qzaf5 Qzaf0 Qzaf1 Qz134 Qz6a.
Definition address_fill_call key (hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma installed_address_fill key:List.In key system_target_globals ->
exists hi mid lo tail,target_suffix key=Seq(address_fill_call key hi mid lo)tail /\zero_flag(high_address_bytes hi)=n2w 0.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem fork_target_fill_region {F}(start s t:state 64 F)key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists p hi mid lo tail before after final,
target_suffix key=Seq(address_fill_call key hi mid lo)tail /\zero_flag(high_address_bytes hi)=n2w 0 /\
reached Qz1d.entry_call start(target_suffix key)before /\FLOOKUP(globals before)key=Some(ValWord p) /\
evaluate(address_fill_call key hi mid lo,before)=(None,after) /\
reached Qz1d.entry_call start tail after /\evaluate(tail,after)=(Some(panSem.Return ret),final) /\memory_globals t=memory_globals final /\(exists cursor,heap_ptr_at before cursor /\ w2n p+24<=w2n cursor<=w2n heap_limit /\aligned 3 p) /\length_bytes after p(n2w 0)(high_address_bytes hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(installed_address_fill key Member)as(hi & mid & lo & tail & Shape & Z).
assert(Before:reached Qz1d.entry_call start(target_suffix key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(returning_sequence (address_fill_call key hi mid lo) tail v last _ eq_refl Tail)as(after & Write & Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+ exists(heap_next hp(n2w 24));split;[|split;[lia|exact Al]].
unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence.
+ apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(fill_address_call_prefix v after key hp hi mid lo (proj1 Mv) Ptr Al ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Write).
Qed.
End Qzafa.

Module Qzafb.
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
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz40a Qz357 ProtectedGlobal Qz356 Qz523.
Import Qz2ff Qz1a3 Qz9bb Qz5d7 Qz5e3 Qz5da Qz43c Qz400 Qz88e Qz437 Qz43b Qz321.
Import Qzaf6 Qz8c Qz50 Qz9bc Qzaf2 Qzaf5 Qzaf0 Qzaf1 Qz134 Qz6a.
Import Qzaf7 Qzaf8 Qzaf9 Qzafa Qz54c Qz797 Qz162.
Import byte alignment.
Theorem returned_target_prefix {F}(start s t:state 64 F)key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p /\w2n p+4<=dimword 64 /\length_bytes t p(n2w 0)(high_address_bytes hi) /\zero_flag(high_address_bytes hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(fork_target_fill_region start s t key ret K M Base Enter Run)
as(p & hi & mid & lo & tail & before & after & fin & Shape & Nonzero & Before & Ptr & Fill & At & End & Frame & (hp & H & (Floor & Limit) & Align) & Bytes).
pose proof(path_code _ _ (proj1 M) _ _ Before)as C.
pose proof(address_call_range before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia) Fill)as Write.
assert(Cursor:heap_ptr_at after hp)by(unfold heap_ptr_at;rewrite(proj1 Write);exact H).
pose proof(installed_address_initializations key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(target_suffix key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & Stable) & _) & _) & _).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(run_keeps_key _ _ Closed (_,before) C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(high_prefix_frame after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(suffix_earlier_word tail ShapeTail after fin ret hp (byte_align a) (path_code _ _ (proj1 M) _ _ At) Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(reached_domain _ _ _ _ Enter),(reached_domain _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(Qz797.reached_byte_order _ _ _ _ Enter),(Qz797.reached_byte_order _ _ _ _ At);reflexivity).
unfold loaded_byte,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.

Theorem prefix_lookup_from_word {F}(s t:state 64 F)p hi:
aligned 3 p ->w2n p+4<=dimword 64 ->code t=guest_table ->
memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->
length_bytes s p(n2w 0)(high_address_bytes hi) ->zero_flag(high_address_bytes hi)=n2w 0 ->
installed_index_miss t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(nonzero_index_prefix t p (high_address_bytes hi) C ltac:(change(4<=18);lia));[|exact Flag].
apply(high_prefix_frame s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite frame_slot_offset by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold loaded_byte,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End Qzafb.

Module Qzafc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz431 Qz4 Qz7e Qz19d Qz3 Qz5 Qz1a3 Qz5d7 Qz5d6 Qz5d8 Qz2f4 Qz1d Qz437 Qz17 Qz1a2 Qz684 Qz50 Qz2a3 Qz1ce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1 Qz1c8 Qz9be Qz2f5 ProtectedGlobal Qz9c0 Qz9bf Qz9bc Qzafb Qzaf0 Qz797.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_fork_return {F}(start last:state 64 F):Prop :=
exists before,
evaluate(fst(split_sequence 13 main_body),set_locals FEMPTY(dec_clock start))=(None,before) /\
evaluate(fork_call,before)=(None,last).




Lemma system_fork_frame_with_prefix {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start sys s ->
exists u v ret last,reached Qz1d.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table /\
system_fork_return start last.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1d.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
* exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge)).
* exists x;split;[exact Prefix|assumption].
Qed.

Lemma system_fork_frame {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start sys s ->
exists u v ret last,reached Qz1d.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros Code At.
destruct(system_fork_frame_with_prefix start s Code At)as(u & v & ret & last & Visit & Run & Frame & Path & C & _).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End Qzafc.

Module Qzafd.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31c Qz4dc Qz5d6 Qz9b9 Qzafc Qzaf0 Qz9bf Qz9be Qz9c0 Qz9bc Qz9b6 Qz4bf Qz9c1 Qz60f Qz5f2 Qz743 Qz1a3 Qz2ff Qz516.
Theorem constructed_system_code_address {F}(start last:state 64 F) msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_route last ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->has_word last(strlit "target")ptr ->
gas_cell last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qz9b9.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_code_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End Qzafd.

Module Qzafe.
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
Import Qz9c3 Qz9d3.
Import Qzae8.

Import Qz9c6 Qz4bf Qz4da Qz1a2.

Import Qz79c Qz19f Qzafd Qz4d5 Qz4c Qz4d Qz3e.
Fixpoint record_store_prefix (key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=
match steps with
| O=>Some p
| S n=>match p with Seq(Store addr _) b=>
match b,fixed_offset key addr with
|Store _ _,_=>None
|_,Some off=>if off <? size then record_store_prefix key size n b else None
|_,_=>None end
| _=>None end end.
Lemma record_store_prefix_sound {F} key size n p q:
record_store_prefix key size n p=Some q ->forall (s last:state 64 F) base rest target,
mapped s ->has_word s key base ->w2n base+size<=dimword 64 ->
follows_route(List.repeat seq_second n++rest)p s target last ->
exists u,reached p s q u /\follows_route rest q u target last /\locals u=locals s /\globals u=globals s /\be u=be s /\
forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as <-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[fixed_offset _ ?addr]=>idtac end || cbn[record_store_prefix]in Check.
lazymatch type of Check with context[fixed_offset _ ?addr]=>destruct(fixed_offset key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off <? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check || discriminate).
destruct(off <? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b & z & [= <-] & Edge & Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);pose proof(evaluate_invariants _ _ _ _ E)as(_ & _ & Byte & _);
pose proof(record_store key size a e off Off Sm F s z None base)as Keep;
destruct(IH _ Red z last base rest target (mapped_preserved _ _ _ _ E M)
ltac:(unfold has_word;rewrite L;exact K) Fit Tail)as(u & Here & End & Loc & Glob & Endian & Mem);
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];
split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]] end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 system_environment_setup=Some system_constructor.
Proof. reflexivity. Qed.
Definition system_address_table_binding:=match record_store_prefix(strlit "m")176 12 Qzafd.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 Qzafd.system_fields=Some system_address_table_binding.
Proof. reflexivity. Qed.

Import Qzaec.
End Qzafe.

Module Qzaff.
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
Import Qz9c3 Qz9d3.
Import Qzae8.

Import Qzaec Qz9c7 Qz9c6 Qz4bf Qz4da Qz1a2.
Definition after_environment_route:=List.tl path_after_ext.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::after_environment_route)system_route_mark system_environment_bind system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzaff.
