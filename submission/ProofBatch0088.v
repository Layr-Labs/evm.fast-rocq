From Candidate Require Import ProofBatch0039 ProofBatch0003 ProofBatch0002 ProofBatch0035 ProofBatch0012 ProofBatch0000 ProofBatch0057 ProofBatch0006 ProofBatch0054 ProofBatch0070 ProofBatch0046 ProofBatch0019 ProofBatch0055 ProofBatch0040 ProofBatch0011 ProofBatch0028 ProofBatch0023 ProofBatch0051 ProofBatch0071 ProofBatch0053 ProofBatch0018 ProofBatch0004 ProofBatch0021 ProofBatch0013 ProofBatch0044 ProofBatch0014 ProofBatch0074 ProofBatch0049 ProofBatch0032 ProofBatch0063 ProofBatch0087 ProofBatch0024 ProofBatch0038 ProofBatch0059 ProofBatch0064 ProofBatch0010 ProofBatch0037 ProofBatch0042 ProofBatch0069 ProofBatch0065 ProofBatch0056 ProofBatch0060 ProofBatch0043 ProofBatch0007 ProofBatch0005 ProofBatch0079 ProofBatch0073 ProofBatch0061 ProofBatch0001 ProofBatch0025 ProofBatch0022 ProofBatch0036 ProofBatch0045 ProofBatch0034 ProofBatch0026 ProofBatch0066 ProofBatch0031 ProofBatch0033 ProofBatch0075 ProofBatch0086 ProofBatch0058 ProofBatch0078 ProofBatch0084 ProofBatch0076 ProofBatch0072 ProofBatch0077 ProofBatch0067 ProofBatch0020 ProofBatch0052 ProofBatch0062 ProofBatch0083 ProofBatch0080 ProofBatch0009 ProofBatch0081 ProofBatch0082 ProofBatch0047 ProofBatch0029 ProofBatch0050 ProofBatch0008 ProofBatch0068 ProofBatch0048 ProofBatch0030 ProofBatch0027 ProofBatch0041 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1e80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz65a Qz7e Qz50 Qz51 Qz464 Qz19d Qz5 Qz3.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Import Qzf4e Qz659.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>nested_child_rows u child).
Hypothesis C:code s=guest_table.
Hypothesis Leaves:forall b en last rv,
(b=set_body \/ b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->
P en ->P last.


End Rows.
End Qz1e80.

Module Qz1e81.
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
Import Qz1e7c Qzdeb Qz51.
Theorem external_jdel_directory {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_storage_directory s tx hp log buf outer rows ->rollback_history_at s tx hp log outer rows n ->
has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
known_journal_table s tx(table_address outer)rows tab hp ->external_rollback_target s tx hp log outer rows ->
ordered_journal_updates(function_body guestFn_jdel)s log ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\(c=n \/w2n c=w2n n+1) /\transaction_storage_directory t tx top log buf outer rows /\rollback_history_at t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r & Target & Ready & Apart)U Run.
unfold has_word in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & BE & _).
destruct(returning_jdel_writer_frame _ s s t hp log (table_address r) addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T K (proj1 Hist)(reached_root _ _)Run)
as[Same|(en & fin & rv & next & At & Ev & Exit & Te & Ke & Al & Size & G & Dom & Byte & Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names;exact H).
assert(Dt:transaction_storage_directory t tx hp log buf outer rows).
{ apply(transaction_storage_directory_frame s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D)))) ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(external_journal_history true s t tx hp hp log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c & Choice & Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(journal_prefix_directory s en tx hp next log buf outer rows (n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:reusable_instance_ready en next r).
{ refine(journal_prefix_reusable_row s en hp next log r Ready _ (proj1 Size) Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(external_rollback_table en fin tx next log buf outer rows rv Dir Tx ltac:(lia) Low ltac:(lia) Me (ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top & Grow & Done & _).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal (@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(runtime_delete_writes en fin r next rv Re (proj1 Me)Te Ev).
intros(b & len & Seg & L & R);pose proof(Apart tx 72 b len (or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold segment_apart in Gap;unfold contained_word in Cell;lia. }
destruct(external_journal_history true s t tx hp top log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End Qz1e81.

Module Qz1e82.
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
Import Qz1e7c Qzdeb Qz51.
Import Qz17b4 Qz1e81 Qz1643 Qz1629 Qz1628.
Import Qz196.
Import list.

Lemma reached_journal_argument_words {F}(deleting:bool)(start s:state 64 F):
let body:=if deleting then function_body guestFn_jdel else function_body guestFn_jset in
code start=guest_table ->reached Qz1d.entry_call start body s ->
exists tab key,has_word s(strlit "t")tab /\has_word s(strlit "key")key /\
(deleting=false ->exists val,has_word s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=function_body guestFn_jset \/body=function_body guestFn_jdel)by(destruct deleting;auto).
destruct(reached_journal_target_origin start s body C Kind At)
as(k & f & x & xs & caller & ls & rt & Path & N & _ & (vs & Args & Lookup & Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(shaped_one a(eq_sym A))as(tab & ->).
destruct(shaped_one b(eq_sym B))as(key & ->).
destruct(shaped_one c(eq_sym V))as(value & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(shaped_one a(eq_sym A))as(tab & ->).
destruct(shaped_one b(eq_sym B))as(key & ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End Qz1e82.

Module Qz1e83.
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
Import Qzddf Qzda5 Qzd5c Qzdb Qz39b.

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
Import Qz1615 Qz1566 Qzde3 Qz8c.
Import Qzf0b Qz135a Qzd6a Qzd66 Qz6b5.

Import Qz161f Qz6b0 Qzeb7 Qzd6b Qzd57 Qz183 Qz889.

Import Qz1628 Qz1627 Qz31f.

Import Qz1639 Qz1629 Qz109f Qz17a7 Qz46b Qz196.
Import Qz1638 Qz1622 Qz1633 Qzdd9 Qz260 Qzdd7.
Lemma journal_set_table_argument {F}(s:state 64 F)f x xs ls rt:
code s=guest_table ->journal_name f=true ->Qz7e.entry_call s f(x::xs)(function_body guestFn_jset)ls rt ->
f=strlit "jset" /\exists tab,has_word(set_locals ls(dec_clock s))(strlit "t")tab /\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as <-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool eqn:G in Lookup;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in G as(_ & Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(shaped_one v(eq_sym Sh))as(tab & ->);split;[reflexivity|exists tab;destruct tail as[|a [|b rest]];split;congruence || reflexivity].
- assert(D:FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;discriminate Lookup.
Qed.
End Qz1e83.

Module Qz1e84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import Qz5 Qz3 Qz1 Qz162 Qz4b Qz843 Qze5 Qz46 Qzefc Qz17e Qza4 Qz9fd Qz67b Qze1d Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzdea Qzf0b Qz1e7a Qz1a70 Qzdd9 Qzd57 Qz9f7 Qzf4e.
Import Qz1e7b Qz17 Qz7e Qz19d Qz2ff Qz50 Qzf4b Qzddf Qz1e7c Qz1644 Qz1646 Qz1639 Qz1614.
Import Qzd6c Qz17b3 Qz9fa.
Import Qz1e7d Qz1643 Qz161f Qz15e6 Qzefa Qz1612.
Import Qz1e7e Qz1d Qz1e82.
Import Qz1628 Qz684 Qz1a3 Qz1629 Qz1e83 Qz179f Qz1619.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[journal_table_field off;key;value]).
End Qz1e84.

Module Qz1e85.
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
Import Qz1633 Qz1626 Qz17af Qz17aa Qz17a7 Qz1638 Qz17a9 Qz1622 Qz163b Qz15f1 Qz1618 Qz1639 Qz1640.
Import Qz1e78 Qz1e7e Qz1e7f Qz1e7a Qzf4e Qzefc Qz843 Qze5.
Import Qz1e80 Qz1a3 Qz1d.
Import alignment.
Import Qz1793 Qz15f0 Qz1615 Qz114d Qz1a70.
Import Qz1b Qz1c8 Qzdf8 Qz1e84 Qz1628 Qz180 Qz3c Qz30c Qz123d Qz63.
Import lemmas.
Definition code_slice_set:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition code_slice_stores:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code")))
(Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))code_slice_set).
Definition code_slice_install:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]code_slice_stores.
Local Lemma scalar_descriptor_store {F}(s t:state 64 F) de ve addr word:
eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(store_scalar_other s t de ve addr (panSem.Word word) D V E)as W.
destruct(store_step de ve s t None E)as[(X & _)|(_ & d & v & m & _ & _ & _ & ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End Qz1e85.

Module Qz1e86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz162 Qz1a6d Qz82e Qz684 Qz8c Qz46 Qz4b Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz7e Qz4d.
Import lemmas.
Import extra.
Import Qz7 Qz3fc Qz3fa Qz6a3 Qz400 Qz6a2 Qz3fe Qz39b Qz17ab Qz9fd Qz9f7 Qzdea Qze1d Qze55 Qz843.
Import Qz96.
Definition set_code_updates:=match function_body guestFn_set_code with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End Qz1e86.

Module Qz1e87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qz46 Qze5 Qzf4e Qz1e85 Qz1e86 Qz93e Qz324 Qz60 Qz1 Qz8c Qz82e Qz65a.
Import asm.
Import Qz1a71.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition code_cache_guard:exp 64:=Cmp Equal (Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition code_account_updates:=match set_code_updates with Seq _ (DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Qz1e87.

Module Qz1e88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz162 Qz1a6d Qz82e Qz684 Qz8c Qz46 Qz4b Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz7e Qz4d.
Import lemmas.
Import extra.
Import Qz1099 Qz180.

Definition set_code_account_tail:prog 64:=Seq
(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")])
(Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h")))
(Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End Qz1e88.

Module Qz1e89.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz162 Qz1a6d Qz82e Qz684 Qz8c Qz46 Qz4b Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz7e Qz4d.
Import lemmas.
Import extra.
Import Qz1099 Qz180.

Import Qz1e88 Qz117e Qzde9 Qz1e85 Qz50 Qz324.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key (preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_code_account_high {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin /\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold set_code_account_tail in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest s _ _ (frame_statement_exit q eq_refl)Run)as(u & Copy & Tail);
pose proof(reached_child set_code_account_tail s _ _ _ _ (reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(local_account_copy_globals s u (strlit "a")hp M H Al Fit Copy)as(Au & End & _ & Fm & HighCopy).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound (strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest u _ _ (frame_statement_exit q eq_refl) Tail)as(v & Put & Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(increment_eval u _ _ _ Au)).
destruct(Qz1e85.scalar_descriptor_store u v (increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc & G & W).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & Bt & _).
assert(Updated:table_heap_frame s v hp(heap_next hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold heap_ptr_at;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt heap_limit);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_return_after q rest v _ _ (frame_statement_exit q eq_refl) Next)as(z & Commit & Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(returning_local_call v z None _ _ Commit)as(p & ls & sh & value & fin & Ent & Body & Last & Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args & Get & Look & Tick).
assert(Fs:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:has_word v(strlit "a")hp)by(unfold has_word;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as <-|discriminate Get].
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(return_zero_state _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _ (conj Body (conj Last _))))))).
- intros key Key;unfold has_word in Key;rewrite Loc,(frame_slot_sound (strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as <-;reflexivity.
- eapply(table_heap_frame_exit s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(full_globals_sound key _ (preserves_key_sound key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(heap_next hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem placed_code_account {F}(s t:state 64 F)hp hash ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "h")hash ->
evaluate(set_code_account_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached set_code_account_tail s(function_body guestFn_modify_state_commit)en /\
(forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key) /\
has_word en(strlit "a")hp /\table_heap_frame s en hp (heap_next hp(n2w 56)) /\
(forall key,List.In key [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Al Fit Hash Run;destruct(placed_code_account_high s t hp hash ret M HP Al Fit Hash Run)
as(en & fin & v & At & Key & A & Heap & Names & E & Last & _).
exists en,fin,v;auto 12.
Qed.

Import Qz5e3 Qz43b Qz2f4 Qz43c.
End Qz1e89.

Module Qz1e8a.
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
Import Qz1633 Qz1626 Qz17af Qz17aa Qz17a7 Qz1638 Qz17a9 Qz1622 Qz163b Qz15f1 Qz1618 Qz1639 Qz1640.
Import Qz1e78 Qz1e7e Qz1e7f Qz1e7a Qzf4e Qzefc Qz843 Qze5.
Import Qz1e80 Qz1a3 Qz1d.
Import alignment.
Import Qz1793 Qz15f0 Qz1615 Qz114d Qz1a70.
Import Qz1b Qz1c8 Qzdf8 Qz1e84 Qz1628 Qz180 Qz3c Qz30c Qz123d Qz63.
Import lemmas.
Import Qz1e85 Qz1a2 Qz1e83 Qz1629 Qz684 Qzde9 Qz1853 Qz50.
Theorem placed_code_slice_high {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin /\forall a,w2n heap_limit<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root code_slice_install s)as At.
destruct(normal_bind _ _ _ _ _ s t Run)as(args & p & ls & sh & val & z & last & Args & Look & Al & Stores & ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(normal_bind_clock _ _ _ _ _ s _ Run)).
assert(Ent:Qz7e.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 16) val (proj1 Ms) eq_refl Al)as(base & P & Size & Hi & -> & Mem & G)end.
change(heap_ptr_at s base)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;specialize(Size Fit);change(w2n hp+16<=w2n(heap_next hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in * end.
assert(Sl:has_word b(strlit "sl")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:has_word b(strlit "code")codeptr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:has_word b(strlit "code_len")n)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(seq_done _ _ _ _ Stores)as(u & S0 & Tail);destruct(seq_done _ _ _ _ Tail)as(v & S8 & Put).
destruct(Qz1e85.scalar_descriptor_store b u (Var Local(strlit "sl"))(Var Local(strlit "code")) hp codeptr Sl Cb S0)as(Lu & Gu & W0).
assert(Su:has_word u(strlit "sl")hp)by(unfold has_word;rewrite Lu;exact Sl).
assert(Nu:has_word u(strlit "code_len")n)by(unfold has_word;rewrite Lu;exact Nb).
destruct(Qz1e85.scalar_descriptor_store u v (increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(increment_eval _ _ _ _ Su) Nu S8)as(Lv & Gv & W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:heap_ptr_at v(heap_next hp(n2w 16)))by(unfold heap_ptr_at;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qz1c8.reached_domain _ _ _ _ Visit)as D.
pose proof(Qzdf8.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n heap_limit)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Hi;lia);change(w2n heap_limit)with scratchStart in Hi;lia]. }
destruct(returning_local_call v last None _ _ Put)as(pc & env & rt & value & fin & EntJ & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(path_code _ _ (proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs & Av & Lk & _);pose proof(mapped_body v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(journal_set_table_argument v (strlit "jset")(journal_table_field 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_ & tab & Tab & Tv).
assert(Hv:has_word v(strlit "h")hash).
{ unfold has_word;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:has_word v(strlit "sl")hp)by(unfold has_word;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[journal_table_field 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as <-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as <- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(loaded_journal_slot v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj (proj2 Slot)(conj _(conj _ (conj Body (conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply aligned_heap_next|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with |- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.

Theorem placed_code_slice {F}(s t:state 64 F)hp tx hash codeptr n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")codeptr ->has_word s(strlit "code_len")n ->
evaluate(code_slice_install,s)=(None,t) ->
exists en fin val tab,reached code_slice_install s(function_body guestFn_jset)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")hash /\has_word en(strlit "value")hp /\
gas_cell en tx 48=Word tab /\table_heap_frame s en hp (heap_next hp(n2w 16)) /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return val),fin) /\state_frame t=state_frame fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(placed_code_slice_high s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)
as(en & fin & v & tab & V & T & K & N & Slot & Heap & Names & E & Last & _).
exists en,fin,v,tab;auto 12.
Qed.
End Qz1e8a.

Module Qz1e8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qz46 Qze5 Qzf4e Qz1e85 Qz1e86 Qz93e Qz324 Qz60 Qz1 Qz8c Qz82e Qz65a.
Import asm.
Import Qz1a71.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1e87 Qz1e89 Qz1e8a Qzde9 Qz50 Qzdb Qz324 Qz1 Qz2ff Qz4b Qz162 Qz46 Qz1e88.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=set_code_updates.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,List.In k [strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->P x ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->(forall key,has_word s(strlit "addr")key ->has_word x(strlit "addr")key) ->
P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.

Theorem placed_code_updates t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
has_word s(strlit "h")hash ->has_word s(strlit "code")ptr ->has_word s(strlit "code_len")n ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If code_cache_guard code_slice_install panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]code_account_updates).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall (u v:state 64 F) w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(seq_return_after g q s t ret Exit Run)as(u & Test & Rest).
pose proof(reached_root set_code_updates s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(if_or_skip _ _ _ _ Test)as[(flag & V & NZ & Install)| ->];[|exact Ps].
assert(Site:reached root s code_slice_install s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run code_cache_guard code_slice_install panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp & H & Al & Max).
destruct(placed_code_slice s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x & fin & v & tab & Visit & T & K & Val & Slot & Fm & G & Ev & Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp (reached_trans _ _ _ _ _ _ Site Visit) T K Val Slot
(Transfer s x _ _ M Fm ltac:(intros k [<-|[<-|[]]];apply G;discriminate) Ps) Ev). }
assert(Address:forall key,has_word s(strlit "addr")key ->has_word u(strlit "addr")key)
by(intros key K;unfold has_word;rewrite(frame_slot_sound(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:has_word u(strlit "h")hash)by(unfold has_word;rewrite(frame_slot_sound(strlit "h") g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args & p & ls & sh & val & z & last & A & Look & Site & Ev & Body & E & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in * end.
assert(Key:forall key,has_word s(strlit "addr")key ->has_word en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as <-;reflexivity. }
pose proof(Account _ en z val (or_introl eq_refl) Site Key (Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in * end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:has_word c(strlit "h")hash)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,has_word s(strlit "addr")key ->has_word c(strlit "addr")key)
by(intros key K;unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp & Ptr & Al & Max).
destruct(placed_code_account c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)
as(x & fin & v & Visit & Addr & Fresh & Frame & Keys & Exec & Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v (or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _ (path_mapped _ _ _ _ M Body) Frame Keys Pc) Exec).
Qed.
End Updates.
End Qz1e8b.

Module Qz1e8c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import lemmas.
Import Qz19f7 Qzd66 Qzc30 Qz183 Qz6b0 Qz889 Qz1627 Qze7e Qz481 Qz482 Qz1247.

Import Qz1c93 Qz316 Qz319 Qz43b Qz31c Qz31a Qz31f Qz1840 Qz5dd Qz78e Qz40a Qz1ad Qz2f4 Qz431 Qz43c Qz1233 Qz100d Qz2ff Qz1a3 Qz7e.

Import Qz1e72 Qz18a4 Qz973 Qzdd9 Qzd57 Qz18ea Qzd62 Qz46 Qz18f8 Qz18f3 Qzd6b Qzdb Qz464 Qzd68 Qz67e Qzf0b.

Import Qz1e77 Qz1e76 Qz1a64 Qz1e8b Qz1e86 Qzde9 Qz1e74 Qz1e6f.
Local Abbreviation publish:=(function_body guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:check_marks [] publish=true /\writes_other_heap publish=true /\
excludes_site mem_init_mark after_memory_init publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition publication_registration {F}(en:state 64 F)written second tx dst key:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
linked_transaction_target en dst /\owned_query 32 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.




Import Qz1e73 Qz1dac Qz50 Qz1e5f.
End Qz1e8c.

Module Qz1e8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz162 Qz1a6d Qz82e Qz684 Qz8c Qz46 Qz4b Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz7e Qz4d.
Import lemmas.
Import extra.
Import Qz7 Qz3fc Qz3fa Qz6a3 Qz400 Qz6a2 Qz3fe Qz39b Qz17ab Qz9fd Qz9f7 Qzdea Qze1d Qze55 Qz843.
Import Qz96.
Import Qz1e86 Qz50 Qz13e7.
Local Definition deposit_hash_statement:=
discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key (preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Lemma keccak_preserves_separate_cell {F} (s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap ltac:(lia) ltac:(lia) Fit E (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.

Theorem placed_code_hash_separate {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz50.state_frame t=Qz50.state_frame fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Al & At & Tail & ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 32) val (proj1 M) eq_refl Al)as(p & P & Grow & Limit & -> & Mem & G)end.
change(heap_ptr_at s p)in P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-.
specialize(Grow Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in *;destruct(seq_return_after q rest c last ret (frame_statement_exit q eq_refl) Tail)as(u & Hash & Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:has_word c(strlit "h")hp)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "code_len")n)by(unfold c,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:keccak_scratch_layout c st pad frontier).
{ destruct Scratch as(St & Pd & Rest);unfold keccak_scratch_layout;unfold c;cbn [set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
destruct(returning_local_call c u None _ _ Hash)as(hbody & hls & hsh & hval & hfin & Hen & Hrun & Hframe & Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs & pc & ls & sh & v & mid & fin & _ & L & _ & Eq & Hit & Updates & ->).
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls sh L (set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(V:forall k w,k<>strlit "eq" ->has_word c k w ->has_word en k w).
{ intros k w Ne H;unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm & _ & Bm & _).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (@preserves_key_sound F k 6)deposit_hash_statement (All k K) c u None (path_code _ _ (proj1 M)_ _ At) Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du & _ & Bu & _).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V (strlit "h")hp ltac:(discriminate) D)|split;[exact(V (strlit "code_len")n ltac:(discriminate) Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold heap_ptr_at;rewrite Ge,(Keys _ (or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+ intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+ split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St & Pad & Ast & Ap & Sp & Pf).
eapply(keccak_preserves_separate_cell c u (Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h")) st pad hp n a (path_code _ _ (proj1 M)_ _ At) St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt heap_limit);lia.
Qed.

Theorem placed_code_hash {F}(s t:state 64 F) hp n st pad frontier ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "code_len")n ->keccak_scratch_layout s st pad frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached(function_body guestFn_set_code)s set_code_updates en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")n /\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
heap_ptr_at en(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\
memaddrs en=memaddrs s /\be en=be s /\
(forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\Qz50.state_frame t=Qz50.state_frame fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(placed_code_hash_separate s t hp n st pad frontier ret M HP Max Narg Layout Run)
as(en & fin & Hit & Hash & Len & Names & Ptr & Room & Keys & Dom & Byte & Mem & Updates & Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _ (conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Qz1e8d.

Module Qz1e8e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz2f4 Qz4b Qz400 Qz436 Qz1d Qz1a3 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz431 Qz435 Qz400 Qz437 Qz0 Qz5e2 Qz434.
Import Qz441 Qz62f Qz60f Qz5f Qz5f2 Qz5da Qz43c.
Local Definition code_mark(p:prog 64):=match p with
|DecCall k _ f _ (Seq (panLang.Call _ name _) _)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256")
|_=>false end.
Example early_set_code_exclusion:forallb(excluded_entry code_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_set_code {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site code_mark early_calls a=true ->code_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_set_code_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
code_mark p=true ->reached Qz1d.entry_call s p u ->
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
destruct(skip_before_set_code first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_set_code sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_set_code sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.


Corollary reached_set_code_workspace {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1d.entry_call s(function_body guestFn_set_code)u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B Site;exact(source_set_code_workspace s u (function_body guestFn_set_code) M B eq_refl Site). Qed.
End Qz1e8e.

Module Qz1e8f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1e5f.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import Qz1c87 Qzde9 Qz1e6f Qz1e73 Qz4c1 Qz866.

Import Qz1e8c Qz1e86 Qz1e8d Qz1e8e Qz400 Qz436 Qz435 Qz5e2 Qz434.
Local Abbreviation code_body:=(function_body guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14 [strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(excluded_entry raises_evm code_member)(functions guestAst)=true /\excludes_site raises_evm code_member code_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1e8f.

Module Qz1e90.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e5f Qz1e6f Qzee6 Qz2ff Qz17 Qz7e Qz19d Qz1a3 Qz31f Qz466 Qz1233 Qz195d Qz51 Qz50 Qz464 Qz52 Qz4b3 Qz45b Qz1247 Qz1 Qz5 Qz3 Qz2b8 Qz100d.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only invariant_check bodyof.

Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition query_call_invariant (allow:funname->bool):=
forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->calls_here site f xs ->
Qz7e.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->P t.
Theorem reflected_query_invariant depth:
mapped en ->(forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
query_call_invariant terminal_query ->query_call_invariant(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(next_query depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id;rewrite <-Id in Desc.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in *;assert(Me:mapped e)by exact Mu.
refine(mapped_lexical_check b e P pure_statement(query_check depth)Me (fun x y _=>Same x y) _ _ Desc o t
(Same u e eq_refl eq_refl eq_refl Inv) Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound site Check x z r(lreach_code _ _ _ _ (proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow (reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Path))
Call Enter Live Run Flow).
Qed.
End Query.
End Qz1e90.

Module Qz1e91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dd1 Qz1e12 Qz1d91 Qz1d90 Qzc2d Qz67b Qz9f7 Qz46 Qz1 Qz2a0 Qz4b Qzdb Qz9fd Qz7e Qz19d Qz1d Qz17 Qz6c4 Qz1dad Qz1233 Qz100d Qz5ea Qz5eb Qz1d8e Qz45b Qz5 Qz3.
Import Qz162 Qz31f Qz1dac Qzd78 Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma framed_pair_array_end {F}(s t:state 64 F) written second hp tab:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written<=w2n second ->
(tab=written \/tab=second) ->
(forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros(h & a & d & H & A & Cap & G) P Order Which Keep.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(table_address r)+88<=w2n h).
{ intros r I;exact(proj2(instance_span s h r (table_address r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab /\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _ (or_introl eq_refl))|exact(Span _ (or_intror(or_introl eq_refl)))]. }
apply authorization_array_end_frame;unfold gas_cell;apply Keep;
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem recovery_preserves_array_end {F}(start parent gate:state 64 F)site xs written second tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->calls_here site(strlit "recover_authority")xs ->
w2n written<=w2n second ->(tab=written \/tab=second) ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz7e.entry_call u(strlit "recover_authority")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp & a & d & Ptr & _).
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which
(recovery_cells_at_gate start parent gate site xs written second M Base Root Pre W Zero Here
u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.

Import Qz1e6b Qz1dcb Qz1dcd Qz1de5 Qz195d Qz466 Qz1233 Qz464 Qz51 Qz50 Qz52 Qz1de6 Qz1c93 Qz4b3.

Theorem selected_key_after_recovery {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->
lreach selection_test before site u ->calls_here site f xs ->authorization_tables u written second ->
Qz7e.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(lreach_reached _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end before tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Eq Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(mapped_lexical_check selection_test before P pure_statement selector_writer Mb (fun x y _=>Same x y) _ _ selector_end_quote
None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mb) Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path (Rows & End) Ent E Good.
unfold selector_writer in Write;apply existsb_exists in Write as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+ pose proof(join_lexical_paths _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite <-End;exact(recovery_preserves_array_end start parent gate q xs written second tab M Base Root Pre W Zero Here
Order Which x b ls rt o z Full Rows Ent E Good)].
exact(recovery_pair_invocation _ gate q xs written second Mg (eq_trans(path_base_address _ _ _ _ Gate)Base)Order
(recovery_cells_at_gate start parent gate q xs written second M Base Root Pre W Zero Here) x b ls rt o z Full Rows Ent E Good).
+ assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' & Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final & End);exact(conj Final(selected_key_above_arrays before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End Qz1e91.

Module Qz1e92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd1 Qz1d91 Qz1d90 Qzc2d Qz162 Qz31f Qz7e Qz19d Qz3 Qz5 Qz1dac Qz17 Qz1233 Qz100d Qz1def Qz1de9 Qz1247 Qz2ff Qzefa Qz1444 Qz9fd Qzd60 Qzd78 Qz9f7 Qz67b Qz5c4 Qz45b Qz1853 Qz195d Qz6c4 Qz1 Qz1a3 Qz9fa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma fixed_row_end {F}(s t:state 64 F) hp top r:
instance_ready s hp r ->instance_ready t top r ->
authorization_array_end t(table_address r)=authorization_array_end s(table_address r).
Proof.
intros R T;unfold authorization_array_end;rewrite(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ R)),
(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ T));reflexivity.
Qed.

Theorem warm_keeps_array_end {F}(parent gate:state 64 F)written second site xs tab:
mapped parent ->lreach deleg_body parent after_set_for gate ->warm_registration parent ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->(tab=written \/tab=second) ->
calls_here site(strlit "warm_address")xs ->
forall u b ls rt o t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz7e.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->
finish_or_error o ->authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp & a & d & H & A & Cap & G)Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Ent)as Id.
change(b=function_body guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct(Reg site u xs _ ls rt At Here Ent)as(h & child & warm & Ptr & Max & Ev & Slot & Ready & Peers).
change(heap_ptr_at u h)in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(warm_fixed_peers e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge
(Peers gate written second a d Prefix Path W S G) E Good)as(top & Pt & Al & Size & New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end u t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
Qed.

Import SourceSemantics Parameters.
Import Qz1d Qz1e91 Qz1de6 Qz1de5 Qz5ea Qz5eb.
Theorem selected_key_after_warming {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall site xs u b ls rt o t,
lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->authorization_tables u written second ->
Qz7e.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->finish_or_error o ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(selected_key_after_recovery start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t [->| ->] At Here Rows Ent E Good.
- exact(warm_keeps_array_end parent gate written second site xs tab (path_mapped _ _ _ _ M Root) Pre Reg W S Which Here
u b ls rt o t (join_lexical_paths _ _ _ _ _ _ Select At) Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End Qz1e92.

Module Qz1e93.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz466 Qz461 Qz465 Qz387 Qz7e Qz19d Qz31f Qz45f Qz51 Qz5 Qz100d Qz6f Qz45b Qz460.


Open Scope N_scope.
Import Qz1233 Qz17 Qz2ff Qz1a3 Qzdf8.
Local Opaque evaluate guest_table.


Import Qz1e6c.
Theorem mapped_setter_prefix {F} root(start:state 64 F)(P:state 64 F->Prop) mark leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P q) ->
(forall q f xs,mark q=false ->allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(lreach_reached _ _ _ _ Path)as Re.
apply(Get t (path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(before_setter_sound mark leaf allow root start Lift Same _ _ root Check start q t (lr0 _ _) (Pack start M eq_refl Init) Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At (Get x Mx B Live) E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))
(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At (Get x Mx B Live) En E Flow).
Qed.
End Qz1e93.

Module Qz1e94.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1e5f.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz866 Qz1e90 Qz1dd1 Qz1e91 Qz1e92.
Lemma query_leaf_array_end {F}(s t:state 64 F) f args body ls rt r written second tab:
mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->terminal_query f=true ->
Qz7e.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros M Order Which Leaf Enter (Sets & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *.
pose proof Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame s e hp hp _ _ G ltac:(lia) eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
authorization_array_end t tab=authorization_array_end s tab).
{ intros top New;destruct Which as[->| ->].
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_introl eq_refl)))(proj1(proj1 New _ (or_introl eq_refl)))).
- exact(fixed_row_end s t hp top _ (proj1(proj1 G _ (or_intror(or_introl eq_refl))))(proj1(proj1 New _ (or_intror(or_introl eq_refl))))). }
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 M)Run)as Data.
apply authorization_array_end_frame;unfold gas_cell;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+ refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(empty_account_preserves_older e t hp rv M H Cap Run c ltac:(lia)).
+ change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
destruct(setter_fixed_peers s t args _ ls rt r written second hp a d M Order H A Cap G Enter (Sets e (reached_root _ _)) Run Good)
as(top & _ & _ & _ & New);exact(Fixed top New).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
* destruct(code_fixed_peers e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)
as(top & _ & _ & _ & New);exact(Fixed top New).
* change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err _ _ Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 M) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
refine(framed_pair_array_end s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r (reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.

Import Qz1e6f.
Theorem query_body_array_end {F} root(en t:state 64 F) written second tab depth r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->
invariant_check pure_statement(query_check depth)root=true ->query_layouts root en written second ->
authorization_tables en written second ->evaluate(root,en)=(r,t) ->finish_or_error r ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x tab=authorization_array_end en tab).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
rewrite <-End;apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:query_call_invariant root en P terminal_query).
{ intros q f xs u b ls rt o z Leaf At Here Ent (Rows & End) E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
assert(Sub:query_layouts b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets & Codes & Witness);split;[|split].
- intros x X;exact(Sets _ (reached_trans _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(reached_trans _ _ _ _ _ _ V X)). }
split;[exact(query_leaf_pair u z f xs b ls rt o written second Mu (eq_trans(path_base_address _ _ _ _ At)Base)
Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(query_leaf_array_end u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(mapped_lexical_check root en P pure_statement(query_check depth) M (fun x y _=>Same x y) _ _ Check r t
(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 M)Path) E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(reflected_query_invariant root en P depth M Same Leaves q f xs x b ls rt o z Allow
(lreach_reached _ _ _ _ Path) Here Ent Live E Flow).
Qed.

Example validate_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1de5 Qz1e70 Qz97e Qz2f0 Qz975 Qz5f.
Theorem registered_selected_key_bound {F}(start parent gate before chosen:state 64 F) written second tab key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
lreach deleg_body parent after_set_for gate ->warm_registration parent ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->lreach after_set_for gate selection_test before ->
w2n written<=w2n second ->(tab=written \/tab=second) ->authorization_tables before written second ->
has_word before(strlit "authority")(n2w 0) ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall site xs u b ls rt,lreach selection_test before site u ->calls_here site(strlit "validate_authorization_checks")xs ->
Qz7e.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
registered_query_body b(set_locals ls(dec_clock u))written second) ->
authorization_tables chosen written second /\authorization_array_end chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(selected_key_after_warming start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select
Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Select Path))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Ent _ _ (reached_root _ _))as V.
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ U)Ent)as Id.
pose proof(query_gate_layout start parent gate _ written second (strlit "validate_authorization_checks") b M Base Root Constants Arena Pre W V
ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity) Id
(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=function_body guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(query_body_array_end _ (set_locals ls(dec_clock u)) t written second tab 5 o (path_mapped _ _ _ _ M U)
(eq_trans(path_base_address _ _ _ _ U)Base) Order Which validate_end_quote Layout
(pair_same_data u _ written second Order eq_refl eq_refl eq_refl Rows) E Good).
Qed.
End Qz1e94.

Module Qz1e95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.

Import Qz1dcc Qz1e91 Qz1dd1.
Theorem fee_preserves_array_end {F}(en gate:state 64 F) ev written second tab site f xs:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach deleg_body en after_set_for gate ->
w2n written<=w2n second ->(tab=written \/tab=second) ->fee_entry f=true ->
forall u b ls rt r t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz7e.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->
authorization_tables t written second /\authorization_array_end t tab=authorization_array_end u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(lreach_reached _ _ _ _ (join_lexical_paths _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 M) delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(allowed_callee _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(run_keeps_key _ _ charge_heap_check (_,set_locals ls(dec_clock u)) C Stable _ _ Run)as HPtr.
pose proof Pair as(hp & a & d & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i [64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite frame_slot_offset in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(separated_fee_writes u f xs b ls rt ev cell C (eq_trans G Ev) Away Fee Enter)as Safe.
exact(run_memory_cell b (set_locals ls(dec_clock u)) cell C Safe (_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter) _ _ Run). }
split;[exact(authorization_tables_frame u t written second hp hp Pair Ptr Top Al ltac:(lia) D B Keep Order)|
exact(framed_pair_array_end u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End Qz1e95.

Module Qz1e96.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1e5f.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz866 Qz1e90 Qz1dd1 Qz1e91 Qz1e92.

Import Qz1e93 Qz1e94 Qz1de5 Qz1e6c Qz1e95 Qz1e70 Qz97e Qz2f0 Qz975 Qz5f.
Example account_exists_end_quote:invariant_check pure_statement(query_check 5)(function_body guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem written_prefix_array_end {F}(start parent gate chosen u:state 64 F) ev written second site (key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
lreach after_set_for gate valid_authority_body chosen ->w2n written<=w2n second ->
authorization_tables chosen written second ->authorization_array_end chosen written<=w2n key ->
lreach valid_authority_body chosen site u ->inserts_into(strlit "written")site=true ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
(forall q xs x b ls rt,lreach valid_authority_body chosen q x ->calls_here q(strlit "account_exists")xs ->
Qz7e.entry_call x(strlit "account_exists")xs b ls rt ->registered_query_body b(set_locals ls(dec_clock x))written second) ->
authorization_tables u written second /\authorization_array_end u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(reached_trans _ _ _ _ _ _ Root (lreach_reached _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate (lreach_reached _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>authorization_tables x written second /\authorization_array_end x written<=w2n key).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte (Rows & End);split;[exact(pair_same_data x y written second Order Data Dom Byte Rows)|].
assert(Keep:authorization_array_end y written=authorization_array_end x written).
{ apply authorization_array_end_frame;unfold gas_cell;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(mapped_setter_prefix valid_authority_body chosen P (inserts_into(strlit "written")) pure_statement before_written_writer
Mc (fun x y _=>Same x y) _ _ (proj1 authority_setter_prefixes) site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o(lreach_code _ _ _ _ (proj1 Mc)Path) E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path (Rows & End) Ent E Good.
pose proof(join_lexical_paths _ _ _ _ _ _ Suffix Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Gate(lreach_reached _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(fee_entry f)eqn:Fee.
+ destruct(fee_preserves_array_end parent gate ev written second written q f xs (path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz & Keep);split;[exact Pz|now rewrite Keep].
+ destruct(arithmetic_reader 8 f)eqn:Read.
* destruct Ent as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z o (proj1 Mx)E)D B(conj Rows End)).
* assert(Name:f=strlit "account_exists").
{ unfold before_written_writer in Ok;apply existsb_exists in Ok as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _ (proj1 Mx)Ent)as Id.
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Full) Here Ent _ _ (reached_root _ _))as V.
pose proof(query_gate_layout start parent gate _ written second (strlit "account_exists") b M Base Root Constants Arena Prefix W V
ltac:(vm_compute;reflexivity) Id (Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=function_body guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(query_body_array_end _ (set_locals ls(dec_clock x)) z written second written 5 o Mx (eq_trans(path_base_address _ _ _ _ ToX)Base)
Order (or_introl eq_refl) account_exists_end_quote Layout (pair_same_data x _ written second Order eq_refl eq_refl eq_refl Rows) E Good)
as(Pz & Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End Qz1e96.

Module Qz1e97.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1e5f.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.

Import Qz866 Qz1e90 Qz1dd1 Qz1e91 Qz1e92.

Import Qz1e93 Qz1e94 Qz1de5 Qz1e6c Qz1e95 Qz1e70 Qz97e Qz2f0 Qz975 Qz5f.

Import Qz1de6 Qz1dc8 Qz1e96.
Lemma valid_authority_paths {F} root(gate before chosen:state 64 F) key:
lreach root gate selection_site before ->evaluate(selection_test,before)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
lreach root gate selection_test before /\lreach root gate valid_authority_body chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_ & _ & _ & _ & Shape & _);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen valid_authority_guard=Some(ValWord(n2w 1))).
{ cbn[valid_authority_guard eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.

Definition loop_query_registration {F}(gate:state 64 F) written second:=
forall q f xs u b ls rt,lreach after_set_for gate q u ->account_query f=true ->calls_here q f xs ->
Qz7e.entry_call u f xs b ls rt ->registered_query_body b(set_locals ls(dec_clock u))written second.
End Qz1e97.

Module Qz1e98.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1e12 Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e60 Qz1e5f Qz1e6f Qz1e14 Qz1e13 Qz1d92 Qzee6 Qz2f0 Qz97e Qz975 Qz5f Qz5db Qz5d9 Qz1e5e.
Import Qz1e70 Qz1e74 Qz1e73 Qz1e8f Qz1e8c Qz1e86 Qz1c85 Qz1e97 Qz1dd0 Qz654.
Definition query_evidence F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition lookup_evidence F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition account_query_with {F}(query:query_evidence F) root(gate:state 64 F)site f xs written second:=
forall u b ls rt,lreach root gate site u ->Qz7e.entry_call u f xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
query b e written second.

Definition reached_account_query_layouts {F}:=account_query_with (@registered_query_body F).

Local Opaque arithmetic_reader arithmetic_read_only invariant_check guestAst guest_table.
Lemma checked_account_query f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f.
pose proof query_checks as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.

Definition mutation_guard F:=state 64 F ->word 64 ->Prop ->Prop.
Definition direct_mutation {F}:mutation_guard F:=fun _ _ claim=>claim.
Definition nonce_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz7e.entry_call u(strlit "increment_nonce")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).

Definition publication_with {F}(guard:mutation_guard F)(query:query_evidence F) root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz7e.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e set_code_updates v ->has_word v(strlit "h")hash ->
reached set_code_updates v(function_body guestFn_jset)x ->has_word x(strlit "key")hash ->
gas_cell x tx 48=Word tab ->guard x written(publication_registration x written second tx tab hash)) /\
(forall x,reached b e(function_body guestFn_get_account)x ->query(function_body guestFn_get_account)x written second) /\
(forall x,reached b e(function_body guestFn_modify_state_commit)x ->guard x written(commit_registration x written second)).





Lemma remaining_writer_name f:authorization_writer f=true ->fee_entry f=false ->account_query f=false ->
f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->
bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold authorization_writer in W;apply existsb_exists in W as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.

Definition writer_inputs_with {F}(guard:mutation_guard F)(lookup:lookup_evidence F)(query:query_evidence F)(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
forall site f xs,authorization_writer f=true ->fee_entry f=false ->calls_here site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code") then lookup after_set_for gate site xs written second
else if bool_decide(f=strlit "htab_set") then True
else if bool_decide(f=strlit "recover_authority") then True
else if account_query f then account_query_with query after_set_for gate site f xs written second
else if bool_decide(f=strlit "increment_nonce") then nonce_with guard query after_set_for gate site xs written second
else publication_with guard query after_set_for gate site xs written second.




Example no_loop_get_account:allcalls(strlit "get_account")after_set_for=[].
Proof. vm_compute;reflexivity. Qed.
End Qz1e98.

Module Qz1e99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz29d Qz2f5 Qz2f4 Qz46b Qz5da Qz99a Qz99b Qz17 Qz19d Qz7e Qz1a3 Qz1d Qz6b7 Qz634 Qz9e2 Qz162.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import Qz1e0c Qz1da5 Qz1da6 Qz1e44 Qz1e61 Qz1e60 Qz1d91 Qz1d90 Qz1dac Qz1853 Qz1de8 Qz6c4 Qz1e66 Qzdf9 Qzf0b Qzd57 Qzd59 Qz5db Qz5d9 Qz437 Qz22 Qz9ec Qz320 Qzced Qz9e5 Qz1db0 Qz100d Qz5da Qz17 Qzdfe Qzd6b Qz67b Qz9fd Qzd62.
Import Qz1e67 Qz1 Qz101c Qz4b Qz31f.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Import Qz1e68 Qz18f8 Qz18a4 Qz1e8c Qz1e73 Qzd68 Qz18f3 Qz19b6 Qz19b8 Qz1757 Qz1a64 Qz67e Qzd6c Qz39b.
Lemma initialized_mutation_journal {F}(start en gate u:state 64 F)written p log:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->
creation_journal_names u log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(written_storage_key start en gate written M Base Root Prefix W)as(st & key & j & Visit & Path & _ & Initial & _ & Old).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,fixed_journal_global k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ (path_code _ _ (proj1 M) _ _ Visit) Stable Full)). }
destruct journal_globals_fixed as(Journal & Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as <-.
destruct(initialized_tail_journal start st M Base Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
split;[unfold creation_journal_names;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.

Lemma layout_registered_heap {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first(other_segments owns [auth_row written a;auth_row second d])
packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h & aa & dd & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
destruct Scan as(T & h0 & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & ((Packet & _) & _) & IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.

Lemma extended_query size (owns:word 64->N->Prop) peers key:
owned_query size owns key ->owned_query size(other_segments owns peers)key.
Proof.
intros(Fit & Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b & n & O & Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.

Theorem layout_commit_registration {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate(function_body guestFn_modify_state_commit)u ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
Qz18f3.commit_rows u tx fence ->has_word u(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->creation_journal_bounds bs tx log bo arr floor ->
commit_registration u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(initialized_mutation_journal start en gate u written _ log M Base Root Prefix W At J)as(Names & Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(other_segments owns [auth_row written a;auth_row second d]),key.
split;[exact(layout_registered_heap u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply extended_query;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.




Theorem layout_registered_code_rows {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
registered_code_rows u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]).
split;[exact(layout_owns_authorization_pair u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply Qzdf9.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End Qz1e99.

Module Qz1e9a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz5ea Qz5eb Qz1e12 Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e60 Qz1e5f Qz1e6f Qz1e14 Qz1e13 Qz1d92 Qzee6 Qz2f0 Qz97e Qz975 Qz5f Qz5db Qz5d9 Qz1e5e.
Import Qz1e70 Qz1e74 Qz1e73 Qz1e8f Qz1e8c Qz1e86 Qz1c85 Qz1e97 Qz1dd0 Qz654.
Import Qz1e98 Qz1e68 Qze7e.
Definition lookup_row_inputs {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz7e.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows(set_locals ls(dec_clock u))written second a d.
Definition query_row_inputs {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows v written second a d).
Import Qz1e99 Qz18f8 Qzd57.
Definition initialized_journal_at {F}(s:state 64 F)(written:word 64):=
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
creation_journal_names s log /\ w2n log+journal_bytes<=w2n written.
Definition mutation_from_journal {F}:mutation_guard F:=fun s written claim=>initialized_journal_at s written ->claim.
Definition physical_writer_inputs {F}:=writer_inputs_with (@mutation_from_journal F) (@lookup_row_inputs F)(@query_row_inputs F).
Local Opaque evaluate arithmetic_reader bodyof guestAst guest_table.
End Qz1e9a.

Module Qz1e9b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz10c6 Qz101c Qz100e Qz159 Qz2ff Qzcfd Qz51 Qz464 Qz7e Qz19d Qz5 Qz3 Qz100d Qz1247 Qz1017 Qzcfe Qz17e Qz1a2 Qz993 Qz1425 Qz1a3 Qz17 Qza4 Qz162 Qz3c Qz63 Qz6af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1250 Qz1e64 Qz9fd Qz992 Qz1da4 Qz31f Qze6e Qzf0b Qzd78 Qz162 Qz16e9 Qzd6c Qz889 Qzd66 Qz9b8 Qz29d Qzefd Qz46 Qz67b Qz7f Qzdb Qz183 Qz2ff Qz6b0 Qz1 Qz4b Qzd6a Qzde9 Qzc30 Qz18ea Qzd62 Qzd68.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1502 Qz1758 Qz11fa Qz9ec Qz1853 Qz1d90 Qzc2d Qzd60 Qz1d91 Qz17c7 Qz1e42 Qz1e68 Qz1e60 Qz1de8.

Import SourceSemantics Parameters.
Import Qz1e69 Qz99a Qz99b Qz2f5 Qz1d Qz1dac Qz437 Qz22 Qz6c4 Qz1dae Qz9ec Qz6b7.

Import Qz1e6d Qz1e6e Qz1e5f Qz1247 Qz1e62 Qz1e9a Qz1793.

Definition query_reader_inputs {F} root(e:state 64 F)written second:=
(forall g u,In g account_mark_names ->reached root e(bodyof g)u ->query_setter_registration u written second) /\
(forall u hp a d,reached root e getcode u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->registered_code_rows u written second a d).

Lemma query_local_frame {F}(s:state 64 F)ls written second:
query_setter_registration s written second ->query_setter_registration(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in *.
assert(G0:instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d]).
{ apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs & tx & msg & fence & first & owns & Tables & Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top & os & fs & ws & P & Al & Cap & _).
apply(reserved_tables_across_older_frame s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.

Theorem reader_inputs_supply_query input ctxt s0 k en gate written second f e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate(bodyof f)e ->account_query f=true ->
query_reader_inputs(bodyof f)e written second ->query_row_inputs(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q (Accounts & Codes);split;[|exact Codes].
assert(C:code e=guest_table)by exact(path_code Qz1d.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Pre)Visit))).
intros v Hit;destruct(query_setter_reader f e v Q C Hit)as(q & u & xs & ls & (At & Here & ->) & [Acct|Code]).
- destruct Acct as(g & Name & Entry);exact(query_local_frame u ls written second (Accounts g u Name Entry)).
- destruct Code as(getter & Enter & Path).
refine(code_query_registration input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order
(reached_trans _ _ _ _ _ _ Visit Enter) Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End Qz1e9b.

Module Qz1e9c.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz10c6 Qz101c Qz100e Qz159 Qz2ff Qzcfd Qz51 Qz464 Qz7e Qz19d Qz5 Qz3 Qz100d Qz1247 Qz1017 Qzcfe Qz17e Qz1a2 Qz993 Qz1425 Qz1a3 Qz17 Qza4 Qz162 Qz3c Qz63 Qz6af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1250 Qz1e64 Qz9fd Qz992 Qz1da4 Qz31f Qze6e Qzf0b Qzd78 Qz162 Qz16e9 Qzd6c Qz889 Qzd66 Qz9b8 Qz29d Qzefd Qz46 Qz67b Qz7f Qzdb Qz183 Qz2ff Qz6b0 Qz1 Qz4b Qzd6a Qzde9 Qzc30 Qz18ea Qzd62 Qzd68.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz1502 Qz1758 Qz11fa Qz9ec Qz1853 Qz1d90 Qzc2d Qzd60 Qz1d91 Qz17c7 Qz1e42 Qz1e68 Qz1e60 Qz1de8.

Import SourceSemantics Parameters.
Import Qz1e69 Qz99a Qz99b Qz2f5 Qz1d Qz1dac Qz437 Qz22 Qz6c4 Qz1dae Qz9ec Qz6b7.

Import Qz1e6d Qz1e6e Qz1e5f Qz1247 Qz1e62 Qz1e9a Qz1793.

Import Qz1e9b Qzee6 Qz1e98 Qz1dcc Qz1dc9 Qz1def Qz1e99 Qz175c Qzd62 Qzd6b Qzd6c.
Definition gate_reader_inputs {F}(en:state 64 F):=forall gate written second,
lreach deleg_body en after_set_for gate ->w2n written+88<=w2n second ->has_word gate(strlit "written")written ->
has_word gate(strlit "set_for")second ->query_reader_inputs after_set_for gate written second.
End Qz1e9c.

Module Qz1e9d.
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
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz14f Qz3fa Qza4.
Import Qz11f0 Qz192 Qz29f Qzd8 Qz2be Qz7 Qz3c.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\(size=n2w 0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & u & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");child_gas_load 128]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Mem:memory st=memory s) by exact(f_equal (@memory 64 F) Same).
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:has_word st(strlit "actual")actual) by(unfold has_word,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size) by(unfold actual;rewrite selected_nat;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;rewrite A in Body;cbn [ValWord word_cmp] in Body.
destruct(decide(actual=n2w 0)) as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;injection Body as <-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base & off & Base & Off & W)].
+ rewrite Z in Bound;change(w2n actual<=0) in Bound;exfalso;apply NZ;rewrite <-(n2w_w2n actual);f_equal;lia.
+ assert(Here:has_word st(strlit "out_start")off) by(unfold st,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base)) by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=guest_table) by(change(code(state_frame st)=guest_table);rewrite Fr;exact C).
pose proof(sum_of_loads st (gas_load(strlit "ev")24)(Var Local(strlit "out_start")) base off Bs Here) as Dst.
intros a I;change(memory u a=memory s a);rewrite <-Mem.
apply(return_copy_preserves_meter st u ev rec tail _ (gas_load(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w (w2n actual) Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End Qz1e9d.

Module Qz1e9e.
Import Qz1c81.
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
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz14f Qz3fa Qza4.
Import Qz11f0 Qz7 Qz3c.
Import Qz1e9d Qz2be Qz1c7e Qz192 Qz29f Qzd8 Qz50.
Import Qz100e Qz101c Qz1c80 Qz100d.
(* finish_child's own copy memcpy([ev+24]+out_start,[ev+144],actual), actual=min(out_size,[child+128]): every memcpy site of
   finish_child lies inside cleanup_copy, and there output_window (out_size=0, or [ev+24]+out_start+out_size<=rec) bounds it. *)
Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")
[Op asm.Add[gas_load(strlit "ev")24;Var Local(strlit "out_start")];gas_load(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:cleanup_copy=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");child_gas_load 128]
(If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.

Lemma cleanup_memcpy_operands {F}(s u:state 64 F) q args size:
code s=guest_table ->has_word s(strlit "out_size")size ->
lreach cleanup_copy s q u ->calls_here q(strlit "memcpy")args ->
forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\
w2n n=N.min(w2n size)(w2n len) /\0<w2n n /\
forall base off,eval s(gas_load(strlit "ev")24)=Some(ValWord base) ->
has_word s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & val & z & En & Call & Sh & R1)];[notsite Here|].
pose proof En as(vs & Args & Look & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args.
destruct(eval s(child_gas_load 128)) as[loaded|] eqn:Read;[|discriminate Args].
destruct(scalar_load_word _ _ _ Read) as(len & ->);injection Args as <-.
rewrite C in Look;change(strlit "min") with (select_name true) in Look.
pose proof(guest_select true size len _ _ _ (dec_clock s) z val Look Call) as ->.
unfold lookup_code in Look;rewrite select_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_min) eq_refl (set_locals ls(dec_clock s)) z _ C Call) as Same.
set(actual:=select_word true size len) in *.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z)) in *.
assert(Fr:state_frame st=state_frame s) by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(setv_here _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite selected_nat;reflexivity).
destruct(lreach_if _ _ _ _ _ _ R1)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply lreach_plain2 in Rb;destruct Rb as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as <-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite <-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:has_word st(strlit "out_start")off)by(unfold st,has_word;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(gas_load(strlit "ev")24)=Some(ValWord base))by(change(eval(state_frame st)(gas_load(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(sum_of_loads st(gas_load(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.

Theorem cleanup_bulk {F}(s u:state 64 F) q f args rec:code s=guest_table ->output_window s rec ->
lreach cleanup_copy s q u ->calls_here q f args ->bulk_f f=true ->bulk_below u f args rec.
Proof.
intros C(size & Size & Window) R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(cleanup_memcpy_operands s u q args size C Size R Here d src n Av)as(len & _ & Min & Pos & Dst).
destruct Window as[->|(base & off & Base & Off & Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & ?Ew & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Import Qz47f Qz487 Qz2bc.
Local Opaque evaluate guest_table guestAst.
Lemma cleanup_message_arm {F} (ds s:state 64 F):
evaluate(If(Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0))) failed_message_arm returned_message_arm,ds)=(None,s) ->
exists arm,(arm=failed_message_arm \/ arm=returned_message_arm) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.

Lemma global_assign_view {F} key e(s t:state 64 F):
evaluate(Assign Global key e,s)=(None,t) -> memory t=memory s /\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;split;reflexivity|discriminate].
Qed.
Lemma skipped_creation_identity {F} (s mid:state 64 F) w:
eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=false ->evaluate(creation_finish_prefix,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match creation_finish_prefix with If _ a _=>a|_=>panLang.Skip end).
pose proof(if_zero_enter _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as <-;reflexivity.
Qed.
Lemma switched_parent_binding {F}(en:state 64 F) actual ch value rec parent:
eval en(Var Global(strlit "cur_cont"))=Some actual ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell en rec 0=panSem.Word parent ->
eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(read_record 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as <-.
lazymatch type of Read with eval ?st _ = _ => apply(record_value st rec 0 parent value);[|exact Cell|exact Read] end.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma switch_sets_parent {F}(sn mid ds:state 64 F) e parent:
has_word sn(strlit "parent")parent ->
evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->
evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->
FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as <-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[?Rl|(?w & E & P' & R')]];
[notsite Here|exfalso;match goal with Rl:lreach _ _ _ _ |- _=>pose proof(allcalls_reach _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];
clear P R;rename P' into P;rename R' into R.
Lemma finish_copy_arm_parent {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros R Here.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_ =>
destruct(cleanup_message_arm ds w3z Arm)as(arm & Which & Run);
exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]] end.
all:destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
all:destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).

all:pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

Lemma finish_copy_arm_memory {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists ds arm s,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
memory ds=memory e /\ (arm=failed_message_arm \/arm=returned_message_arm) /\ evaluate(arm,ds)=(None,s) /\
lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_parent e u q args Site Here)
as(ds & arm & s & D & Mem & _ & Which & Run & Scope & Copy);exists ds,arm,s;auto 8.
Qed.

Lemma finish_to_cleanup {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "memcpy")args ->
exists s,lreach(function_body guestFn_finish_child)e cleanup_copy s /\lreach cleanup_copy s q u.
Proof.
intros Site Here;destruct(finish_copy_arm_memory e u q args Site Here)
as(ds & arm & s & _ & _ & _ & _ & Scope & Copy);now exists s.
Qed.
(* finish_child's memcpy sites from the entry e, given lead's output_windows at the entry (every reached cleanup_copy
   state has the output window against rec). *)



Import Parameters.
Import Qz11f1 Qz195c.
End Qz1e9e.

Module Qz1e9f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1c51 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* L1 lexical transport: every stack_push site of finish_child in the message branch is the push of one of the two
   message arms, reached from the dispatch state after the arm's prefix callees. *)
Lemma call_leaf {F} o f xs(s u:state 64 F) q:lreach(panLang.Call o f xs)s q u ->
match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs /\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma global_assign_keys {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) ->
(exists v,eval s ex=Some v /\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.

Definition message_push_prefix {F}(ds u:state 64 F):=
(exists a b c,evaluate(rollback_child_call,ds)=(None,a) /\evaluate(child_merge_call,a)=(None,b) /\
evaluate(refund_if_charged,b)=(None,c) /\evaluate(message_set_retdata,c)=(None,u)) \/
(exists a,evaluate(incorporate_success_call,ds)=(None,a) /\evaluate(message_set_retdata,a)=(None,u)).

Lemma finish_push_message {F}(e u:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
message_push_prefix ds u.
Proof.
intros R Here.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Rl2|(w3z & Arm & P3 & R3)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as(_ & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> & _)|(aw & ATest & Pa & Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold message_push_prefix.
+ left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(b & Eb & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> & _)|[Rx|(c & Ec & Pa3 & Ra3)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> & _)|[Rx|(x & Ex & Pa4 & Ra4)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_ & ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+ right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> & _)|[Rx|(a & Ea & Pa1 & Ra1)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> & _)|[Rx|(x & Ex & Pa2 & Ra2)]];[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_ & ->).
exists a;split;[exact Ea|exact Ex].
Qed.

Import Qz2ff Qz1a3.
Lemma placed_stack_frame {F}(s t:state 64 F) ev:memory t=memory s ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->placed_stack s ev ->placed_stack t ev.
Proof.
intros Mem Fp Sp(base & sp & cap & fp & top & C8 & C16 & C232 & Rest).
exists base,sp,cap,fp,top;unfold gas_cell in *;rewrite Mem,Fp,Sp;auto.
Qed.

(* L1 at the message-arm push sites: the active frame is the parent and its stack is writable.  Entry facts at the
   finish_child entry e; the rollback frame and the success frame (with the heap bound after it) stay explicit. *)





Theorem message_push_writable_room {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.

Theorem message_push_writable_keys {F}(e u:state 64 F) q args(rec parent prev hp ew:word 64):
mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell e rec 0=panSem.Word parent ->
frame_record parent ->placed_stack e parent ->
return_room e parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
heap_ptr_at e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)e finish_dispatch ds ->memory ds=memory e ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
lreach(function_body guestFn_finish_child)e q u ->calls_here q(strlit "stack_push")args ->
(exists ds w,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/
active_child u parent /\placed_stack u parent /\writable_stack u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(finish_push_message e u q args Site Here)as[Creation|(ds & Pds & Mem & EvF & Keys & Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':placed_stack ds parent)
by(apply(placed_stack_frame e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent prev)by exact(room_memory e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a & b & c & Ea & Eb & Ec & Ex)|(a & Ea & Ex)].
- assert(Acc:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(failed_push_entry_room ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea) Acc Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa & hp' & Hp' & Hpl').
destruct(returned_push_entry_room ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W & K).
destruct(push_entry_writable ds u parent Pds' W K)as(Pu & Wu).
exact(conj(kept_active _ _ _ K Evds)(conj Pu Wu)).
Qed.
End Qz1e9f.

Module Qz1ea0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz195b Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz7e Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qz2f5 Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz12c7 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz195c Qz196c Qz196b Qz177c Qz39b Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964 Qz7f.
Import Qz29f Qz191 Qz51 Qz1c27 Qz944 Qz2f4 Qz2f5 Qz942 Qz1247 Qz454 Qz12c7 Qz195b Qz7e.
(* P5 child catch: finish_child raises EvmErr only after it switched to the parent frame, so the catch sees the parent layout. *)
Import Qz100d Qz1c2a Qz1a3 Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import lemmas.
(* P5 child catch: switch_geometry from the finish_child entry facts. *)
Import Qz1c2b Qz31f.
(* P5 child sites: lexical reach stays among the lexical subterms; finish_child never calls frame_exception lexically. *)
Fixpoint lsub(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>lsub b
| Seq a b|If _ a b=>lsub a++lsub b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>lsub h
| _=>[] end.
Lemma lsub_closed:forall root p,List.In p(lsub root) ->forall r,List.In r(lsub p) ->List.In r(lsub root).
Proof.
fix IH 1;intros root p I r J.
destruct root as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I|-*;destruct I as[<-|I];try exact J;right;try contradiction.
- exact(IH b p I r J).
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- apply in_or_app;apply in_app_or in I as[I|I];[left;exact(IH a p I r J)|right;exact(IH b p I r J)].
- exact(IH b p I r J).
- destruct o as[[d[[t[k h]]|]]|];try contradiction;exact(IH h p I r J).
- exact(IH b p I r J).
Qed.
Lemma head_in p:List.In p(lsub p).
Proof. destruct p;left;reflexivity. Qed.
Lemma lchild_sub {F} p(s:state 64 F) q u:lchild p s q u ->List.In q(lsub p).
Proof.
intros L;destruct L;cbn[lsub];first[left;reflexivity|right;
first[exact(head_in _)|apply in_or_app;left;exact(head_in _)|apply in_or_app;right;exact(head_in _)
|destruct(negb _);apply in_or_app;[left|right];exact(head_in _)]].
Qed.
Lemma lreach_sub {F} root(start u:state 64 F) q:lreach root start q u ->List.In q(lsub root).
Proof.
intros R;induction R as[|p s q u R IH L];[destruct root;left;reflexivity|].
exact(lsub_closed root p IH q(lchild_sub p s q u L)).
Qed.
Definition calls_exception(p:prog 64):bool:=match p with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "frame_exception") |_=>false end.
Example finish_no_exception_call:forallb(fun p=>negb(calls_exception p))(lsub(function_body guestFn_finish_child))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem finish_exception_unreached {F}(fin u:state 64 F) q args:
lreach(function_body guestFn_finish_child)fin q u ->calls_here q(strlit "frame_exception")args ->False.
Proof.
intros R H;pose proof(lreach_sub _ _ _ _ R)as I.
pose proof finish_no_exception_call as All;rewrite forallb_forall in All;specialize(All q I).
destruct q;cbn[calls_here]in H;try contradiction;destruct H as[-> _];cbn[calls_exception]in All;
rewrite(proj2(bool_decide_spec _)eq_refl)in All;discriminate All.
Qed.
End Qz1ea0.

Module Qz1ea1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1c51 Qz1e9f Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The lexical dispatch state of finish_child is unique, and when cleanup_copy is reached it is the message-branch
   dispatch.  This turns the Keep premise of saved_finish_copy_above / initialized_finish_copy into frame facts at the
   one actual dispatch state. *)
Fixpoint psize(p:prog 64):N:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>1+psize b
| Seq a b|If _ a b=>1+psize a+psize b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>1+psize h
| _=>1 end.
Lemma lsub_size:forall p r,List.In r(lsub p) ->psize r<=psize p.
Proof.
fix IH 1;intros p r I.
destruct p as[|x sh e b|vk x e|x pop es|ea eb|ea eb|ea eb|a b|e a b|e b| | |o f l|x sh f l b|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[lsub]in I;destruct I as[<-|I];try lia;try contradiction.
- pose proof(IH b r I);cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- apply in_app_or in I as[I|I];[pose proof(IH a r I)|pose proof(IH b r I)];cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
- destruct o as[[d[[t[k h]]|]]|];try contradiction;pose proof(IH h r I);cbn[psize];lia.
- pose proof(IH b r I);cbn[psize];lia.
Qed.
Lemma no_reach {F} X(s u:state 64 F) q:N.ltb(psize X)(psize q)=true ->~lreach X s q u.
Proof. intros L R;apply N.ltb_lt in L;pose proof(lsub_size X q(lreach_sub X s u q R));lia. Qed.
Ltac szdiff E:=apply(f_equal psize)in E;vm_compute in E;discriminate E.
Ltac dstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let v:=fresh "v" in let v':=fresh "v" in
let E:=fresh "E" in let E':=fresh "E" in let Hv:=fresh "Hv" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R1)as[(E & _)|(v & E & P1 & Ra)];[exfalso;szdiff E|];
destruct(tdecl _ _ _ _ _ _ _ _ _ P R2)as[(E' & _)|(v' & E' & _ & Rb)];[exfalso;szdiff E'|];
rewrite E in E';injection E' as Hv;subst v';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.
Ltac sstep P R1 R2:=
let P1:=fresh "P" in let Ra:=fresh "R" in let Rb:=fresh "R" in let w:=fresh "w" in let w':=fresh "w" in
let E:=fresh "E" in let E':=fresh "E" in let Rl:=fresh "Rl" in let Hw:=fresh "Hw" in
destruct(tseq _ _ _ _ _ _ _ P R1)as[(E & _)|[Rl|(w & E & P1 & Ra)]];
[exfalso;szdiff E|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
destruct(tseq _ _ _ _ _ _ _ P R2)as[(E' & _)|[Rl|(w' & E' & _ & Rb)]];
[exfalso;szdiff E'|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];
rewrite E in E';injection E' as Hw;subst w';clear P R1 R2;rename P1 into P;rename Ra into R1;rename Rb into R2.

Theorem dispatch_unique {F}(e d1 d2:state 64 F):
lreach(function_body guestFn_finish_child)e finish_dispatch d1 ->lreach(function_body guestFn_finish_child)e finish_dispatch d2 ->d1=d2.
Proof.
intros R1 R2.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R1,R2;cbn[guestFn_finish_child body]in R1,R2.
match type of R1 with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 dstep P R1 R2.
do 3 sstep P R1 R2.
destruct(tseq _ _ _ _ _ _ _ P R1)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(tseq _ _ _ _ _ _ _ P R2)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
Qed.

(* Reaching cleanup_copy passes through a message-branch dispatch state: entry memory, ev = parent, the other globals
   of the entry, and a word in cur_cont. *)
Lemma finish_min_message {F}(e s:state 64 F) q args:
lreach(function_body guestFn_finish_child)e q s ->calls_here q(strlit "min")args ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof.
intros R Here.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Rl|(wz & _ & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> & _)|(gwz & Test & Pb & Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec).
destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "kind") creation_finish_prefix eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>
pose proof(skipped_creation_identity sn mid gwz Test Message Create)as Same end.
destruct(global_assign_keys _ _ _ _ SetRec)as((cv & Cv & Cc) & Krec).
destruct(global_assign_keys _ _ _ _ SetEv)as(_ & Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- destruct(scalar_load_word _ _ _ Cv)as(cw & ->);exists cw;exact Cc.
Qed.
Corollary finish_cleanup_message {F}(e s:state 64 F):
lreach(function_body guestFn_finish_child)e cleanup_copy s ->
exists ds,lreach(function_body guestFn_finish_child)e finish_dispatch ds /\memory ds=memory e /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\
exists w,FLOOKUP(globals ds)(strlit "cur_cont")=Some(ValWord w).
Proof. intros R;refine(finish_min_message e s _ _ R _);rewrite cc_eq;split;reflexivity. Qed.

(* The Keep premise of saved_finish_copy_above / initialized_finish_copy, from entry facts at fin plus the two
   explicit callee frames at the actual dispatch (rollback rows; incorporate_on_success with its heap bound). *)





Theorem saved_keep_room {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.

Theorem saved_keep_keys {F}(fin:state 64 F)(rec0 parent0 prev hp ew:word 64):
mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec0) ->gas_cell fin rec0 0=panSem.Word parent0 ->
frame_record parent0 ->placed_stack fin parent0 ->
return_room fin parent0 prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent0 ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent0) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent0 ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent0 /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
forall ds arm s len parent rec,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge ds arm s len parent rec Dispatch Mem A Which Run Scope _ _ _ _.
destruct(finish_cleanup_message fin s Scope)as(d & Pd & _ & EvF & Kf & cw & Cw).
pose proof(dispatch_unique fin ds d Dispatch Pd)as Same;subst d.
pose proof(EvF rec0 parent0 Cur Word)as Ev0.
unfold active_child in A;rewrite Ev0 in A;injection A as <-.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Dispatch))as Ms.
assert(Pds:placed_stack ds parent0)
by(apply(placed_stack_frame fin ds parent0 Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
assert(Hpd:heap_ptr_at ds hp)by(unfold heap_ptr_at;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
assert(Roomd:return_room ds parent0 prev)by exact(room_memory fin ds parent0 prev Mem Room).
assert(St:startup_stack ds parent0 cw)by exact(conj Ev0(conj Cw(conj(ex_intro _ ew Empd) Pds))).
destruct Which as[->| ->].
- exact(failed_arm_buffer_room ds s parent0 cw prev hp Ms Fr St Roomd Hpd Hpl Low Gap
(fun a Ra=>Roll ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
- exact(returned_arm_buffer_room ds s parent0 cw prev Ms Fr St Roomd Low Gap
(fun a Ra=>Merge ds a Dispatch Mem Ev0 Kf Ra) Run 24 ltac:(unfold buffer_offset;auto)).
Qed.
End Qz1ea1.

Module Qz1ea2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e9e Qz1c51 Qz1e9f Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Open Scope N_scope.
Import Qz1ea1 Qzefc Qz1709 Qz1963 Qzf4b Qz1aca Qz479 Qz8c Qzc Qz10 Qze1d Qz9fd Qzdeb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The child local at the lexical dispatch state is the entry's ev. *)
Ltac d1 P R:=let P1:=fresh "P" in let R1:=fresh "R" in let v:=fresh "v" in let E:=fresh "Ev" in let E0:=fresh "E" in
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(E0 & _)|(v & E & P1 & R1)];[exfalso;szdiff E0|];clear P R;rename P1 into P;rename R1 into R.
Ltac s1 P R E:=let P1:=fresh "P" in let R1:=fresh "R" in let w:=fresh "w" in let E0:=fresh "E" in let Rl:=fresh "Rl" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(E0 & _)|[Rl|(w & E & P1 & R1)]];
[exfalso;szdiff E0|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|];clear P R;rename P1 into P;rename R1 into R.
Lemma dispatch_child {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
FLOOKUP(locals ds)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(_ & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(_ & Lev).
rewrite Lrec,Lev,(frame_slot_sound(strlit "child") creation_finish_prefix eq_refl _ _ None Create Logic.I).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
Qed.

(* Rollback frame: an unchanged rollback (both snapshots cover) keeps all memory; a changed one needs bounded rows. *)
Definition rollback_ready {F}(s:state 64 F)(child:word 64):=
(snapshot_covers(memory s)child 168 264 /\snapshot_covers(memory s)child 176 272) \/
exists hp a b,child_access_rows s hp child a b /\w2n hp<=w2n child.
Lemma rollback_ready_fields {F}(s t:state 64 F)(child parent:word 64):
mapped s ->has_word s(strlit "child")child ->frame_record child ->frame_record parent ->w2n child<=w2n parent ->
rollback_ready s child ->evaluate(rollback_child_call,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Fc Fp Le[(A & B)|(hp & a & b & (Ac & St & A20 & S52 & AR & SR & Away & _) & Floor)] E.
- destruct(source_work_total statement_steps rollback_child_call s)as(k & W).
destruct(unchanged_child_rollback_call s t child k M Ch A B E W)as(_ & Mem & _).
intros i _;unfold gas_cell;apply Mem.
- exact(rollback_parent_fields s t child hp a b parent M Ch Floor Fc Fp Le Ac St A20 S52 AR SR Away E).
Qed.
Lemma rollback_ready_frame {F}(s t:state 64 F) child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
rollback_ready s child ->rollback_ready t child.
Proof.
intros Mem Dom Byte[(A & B)|(hp & a & b & R & Floor)];[left;rewrite Mem;exact(conj A B)|right].
exists hp,a,b;exact(conj(rollback_rows_same_heap s t hp child a b Mem Dom Byte R) Floor).
Qed.

(* An empty-collection incorporate_child_on_success keeps all globals as well as the parent fields. *)



Import SourceSemantics.
Import Qz1425 Qz50 Qzf31.
(* The two message-dispatch callee frames, in the premise form of the _keys theorems. *)
Lemma dispatch_roll_frame {F}(fin:state 64 F)(ev parent:word 64):
mapped fin ->active_child fin ev ->frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->rollback_ready fin ev ->
forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
active_child ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals fin)k) ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent.
Proof.
intros M Ev Fc Fp Le Ready ds a D Mem _ _ Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Ch:has_word ds(strlit "child")ev)by(unfold has_word;rewrite(dispatch_child fin ds D);exact Ev).
assert(Rd:rollback_ready ds ev).
{ apply(rollback_ready_frame fin ds ev Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D))|exact Ready]. }
exact(rollback_ready_fields ds a ev parent Md Ch Fc Fp Le Rd Run).
Qed.



(* The state after the creation run is the entry of the rest of finish_child. *)
Definition creation_rest:=match drop_declarations 11(function_body guestFn_finish_child)with Seq _ r=>r|_=>panLang.Skip end.
Lemma no_reach_sz {F} X(s u:state 64 F) q:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=false ->~lreach X s q u.
Proof.
intros H R;pose proof(lreach_sub X s u q R)as I.
assert(T:existsb(fun r=>N.eqb(psize r)(psize q))(lsub X)=true)by(apply existsb_exists;exists q;split;[exact I|apply N.eqb_refl]).
congruence.
Qed.
Lemma lchild_size {F} p(s:state 64 F) r w:lchild p s r w ->(exists g b,p=While g b) \/psize r<psize p.
Proof. intros L;destruct L;first[left;do 2 eexists;reflexivity|right;cbn[psize];try destruct(negb _);lia]. Qed.
Lemma lreach_self {F} p(s u:state 64 F):(forall g b,p<>While g b) ->lreach p s p u ->u=s.
Proof.
intros NW R;destruct(lreach_first _ _ _ _ R)as[(_ & ->)|(r & w & L & R')];[reflexivity|exfalso].
destruct(lchild_size _ _ _ _ L)as[(g & b & E)|Lt];[exact(NW g b E)|].
pose proof(lsub_size r p(lreach_sub r w u p R'));lia.
Qed.
Lemma creation_rest_reach {F}(e sn mid:state 64 F):
lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
lreach(function_body guestFn_finish_child)e creation_rest mid.
Proof.
intros R Run.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
exact(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run)).
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

(* Every lexical dispatch state comes from the actual creation_finish_prefix run (skipped or not). *)
Lemma dispatch_run {F}(e ds:state 64 F):lreach(function_body guestFn_finish_child)e finish_dispatch ds ->
exists sn mid,lreach(function_body guestFn_finish_child)e creation_finish_prefix sn /\state_frame sn=state_frame e /\
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(creation_finish_prefix,sn)=(None,mid) /\
memory ds=memory mid /\locals ds=locals mid /\
(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_ & ->)|[Rl|(wz & _ & _ & Rr)]];
[|exfalso;refine(no_reach _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(no_reach _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(global_assign_view _ _ _ _ SetRec)as(Mrec & Lrec);destruct(global_assign_view _ _ _ _ SetEv)as(Mev & Lev).
pose proof(frame_slot_sound(strlit "parent") creation_finish_prefix eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[now rewrite Mrec,Mev|split;[now rewrite Lrec,Lev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- intros rec parent Cur Word.
refine(switch_sets_parent _ _ _ _ parent _ SetEv SetRec).
unfold has_word;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(switched_parent_binding e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.

(* The creation-arm callee frames at x=set_var empty v ds: the rollback from rollback_ready after the actual creation
   run, the success from empty collections at x; populated collections stay explicit. *)
Lemma creation_roll_frame {F}(fin:state 64 F)(rec ev parent:word 64):
mapped fin ->active_child fin ev ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell fin rec 0=panSem.Word parent ->
frame_record ev ->frame_record parent ->w2n ev<=w2n parent ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid ev) ->
forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent.
Proof.
intros M Ev Cur Word Fc Fp Le Ready ds v a D Run.
destruct(dispatch_run fin ds D)as(sn & mid & Lsn & Frame & Ch & Cr & Mem & Loc & _).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ D))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:has_word(set_var(strlit "empty")v ds)(strlit "child")ev).
{ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(dispatch_child fin ds D);exact Ev. }
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Frame;exact(proj1 M)).
assert(Rx:rollback_ready(set_var(strlit "empty")v ds)ev).
{ apply(rollback_ready_frame mid _ ev).
- exact Mem.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(state_frame sn)=ordinaryDomain);rewrite Frame;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(mapped_preserved _ _ _ _ Cr Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ D)),(evaluated_byte_order _ _ _ _ Cr).
change(be fin=be(state_frame sn));rewrite Frame;reflexivity.
- exact(Ready sn mid Lsn Frame Cr). }
exact(rollback_ready_fields _ a ev parent Mx Chx Fc Fp Le Rx Run).
Qed.
End Qz1ea2.

Module Qz1ea3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz1dae Qz6ac Qz1ea2 Qzdb Qz46 Qz50 Qz117c Qz319 Qz1ad Qz43b Qz43a.
Definition authorization_recipient_seed {F}(en:state 64 F):=exists msg key hp,
eval en authorization_msg=Some(ValWord msg) /\heap_ptr_at en hp /\w2n msg+176<=w2n hp /\
sourceBase<=w2n key /\w2n key+27<=w2n hp /\gas_cell en msg 32=Word key.

Lemma recipient_value_at {F}(s:state 64 F)msg key value:
has_word s(strlit "msg")msg ->gas_cell s msg 32=Word key ->eval s recipient_read=Some value ->value=ValWord key.
Proof.
intros M Cell E.
change(match eval s(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs s)(memory s)(structs s)|_=>None end=Some value)in E.
rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec _)in E;try discriminate E.
change(memory s(msg+n2w 32)%w=Word key)in Cell;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem initialized_recipient_key input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->authorization_recipient_seed en ->recipient_key_below en.
Proof.
intros D start Root(msg & key & hp & Read & Hp & Room & Low & High & Slot) u tab value R Named Actual.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad & _)|(v & V & P1 & R1)];[discriminate Bad|rewrite Read in V;injection V as <-].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad & _)|(te & T & P2 & R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad & _)|(ben & Bn & P3 & R3)];[discriminate Bad|].
set(caller:=set_var(strlit "benv")ben(set_var(strlit "te")te(set_var(strlit "msg")(ValWord msg)en)))in *.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad & _)|(body & ls & rt & rv & fin & Enter & Run & _ & P4 & R4)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P3))as At.
destruct constructor_heap_checks as(W & I & F).
destruct(source_heap_region start caller constructor_binding (DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)
M(declaration_base _ _ _ D) W I eq_refl eq_refl F eq_refl At)as(h & Ptr & Base & Limit & Align).
change(heap_ptr_at en h)in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(authorization_table_entry caller body ls rt (proj1 Me)Enter)as(-> & KL & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock caller))fin hp 20 24 4 rv Me Hp Base Limit Align
ltac:(vm_compute;reflexivity) KL Cap Run)as(-> & stop & New).
set(gate:=set_var(strlit "written")(ValWord hp)(set_locals(locals caller)fin))in *.
assert(Cell:w2n(msg+n2w 32)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
pose proof(constructor_heap_prefix (set_locals ls(dec_clock caller))fin hp _ Me Hp Limit Run _ Cell)as Kept.
assert(Written:has_word gate(strlit "written")hp)by apply cont_here.
rewrite written_first_site in P4,R4.
destruct(tseq _ _ _ _ _ _ _ P4 R4)as[(Bad & _)|[Inside|(z & Insert & P5 & R5)]].
- discriminate Bad.
- destruct(lreach_first _ _ _ _ Inside)as[(Bad & _)|(? & ? & L & _)];[discriminate Bad|inversion L].
- destruct(first_written_effect _ _ _ _ _ (path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P4)) Written New Insert)
as(_ & Loc & _ & _ & Old).
rewrite recipient_prefix_shape in P5,R5.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P5 R5)as[(Bad & _)|(rd & rl & rr & val & mid & Call & Zero & _ & P6 & R6)];[discriminate Bad|].
pose proof(lreach_self (Seq optional_recipient before_set_for) _ _ ltac:(intros;discriminate) R6)as ->.
destruct Call as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ (proj1 Me)P5)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (lreach_code _ _ _ _ (proj1 Me)P5) Zero)as Data.
set(cond:=set_var(strlit "vz")val(set_locals(locals z)mid))in *.
assert(Names:forall n,n<>strlit "vz" ->FLOOKUP(locals cond)n=FLOOKUP(locals gate)n).
{ intros n Ne;unfold cond;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence. }
unfold has_word in Named;rewrite Names in Named by discriminate;rewrite Written in Named;injection Named as <-.
assert(Msg:has_word cond(strlit "msg")msg).
{ unfold has_word;rewrite Names by discriminate;unfold gate,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mem:gas_cell cond msg 32=gas_cell z msg 32)by exact(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Data)).
assert(GateCell:gas_cell gate msg 32=gas_cell en msg 32)by exact Kept.
assert(Final:gas_cell cond msg 32=Word key)by(exact(eq_trans Mem(eq_trans (Old _ (or_introl Cell))(eq_trans GateCell Slot)))).
exists key;exact(conj(recipient_value_at cond msg key value Msg Final Actual)(conj Low High)).
Qed.

Import Qz18c6 Qzf0b.
End Qz1ea3.

Module Qz1ea4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbd Qz1dbc Qz1db2 Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz12c7 Qzfcc SiteEm Qz100d Qz1247 Qz7e Qz31f Qz19d Qz1d Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dbe Qz1dc1 Qz1628 Qz1629 Qz320 Qz2f4 Qz1a2 Qz109f Qz1a3.
Definition delete_call (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "jdel")
|_=>false end.
Example delegated_destroy_check:
forallb(fun p=>negb(delete_call p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(delete_call p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_destroy_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "destroy_storage") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.

Theorem delegated_destroy_caller {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->delete_call site=true ->
exists u,reached deleg_body en (function_body guestFn_destroy_storage)u /\ lreach(function_body guestFn_destroy_storage)u site s.
Proof. exact(delegated_destroy_site delete_call en s site (proj1 delegated_destroy_check)(proj2 delegated_destroy_check)). Qed.

Theorem delegated_destroy_origin {F}(en z:state 64 F):
code en=guest_table ->reached deleg_body en(journal_root true)z ->
exists writer,reached deleg_body en(function_body guestFn_destroy_storage)writer /\
reached(function_body guestFn_destroy_storage)writer(journal_root true)z.
Proof.
intros C At;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qz1628.journal_name Names Parents
deleg_body en z (journal_root true) C eq_refl eq_refl At eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
assert(Name:f=strlit "jdel").
{ unfold Qz1628.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[|reflexivity].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Prior)(jname_declaration false)Look)as Bad;discriminate Bad. }
subst f;assert(D:delete_call p=true)by(destruct p;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_destroy_caller en s p C Prior D)as(w & W & L).
exists w;split;[exact W|exact(enter_observed_call _ w p s _ xs _ ls rt(lreach_reached _ _ _ _ L)Here Enter)].
Qed.
End Qz1ea4.

Module Qz1ea5.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz3 Qze51 Qz1 Qz39b Qz17 Qz63 Qz2ff Qz7e Qzdeb Qzdea Qzd6c Qz5 Qz9fd Qz1d Qz162 Qz9f7 Qz4b.

Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delete_cell_above_heap {F}(s t:state 64 F)hp row ret a:
reusable_instance_ready s hp row ->w2n hp<=w2n heap_limit ->code s=guest_table ->
has_word s(strlit "t")(table_address row) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Ready Hi Code Tab Run Above.
apply(runtime_delete_writes s t row hp ret Ready Code Tab Run a).
destruct Ready as(Base & Width & Stride & Arrays).
intros(b & n & Segment & Cell & CellEnd).
destruct(reusable_table_contents_segments s hp _ _ _ _ Arrays Base Stride b n Segment)
as(_ & _ & End).
change scratchStart with (w2n heap_limit) in Above;lia.
Qed.
End Qz1ea5.

Module Qz1ea6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzdb Qz3 Qz17a7 Qz17ad Qz1 Qzd57 Qz17 Qz2ff Qz50 Qz7e Qze51 Qz17a3 Qzd6c Qz1ea5 Qz1172 Qz5 Qz9fd Qz6b0 Qz889 Qz4b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation table_del := (function_body guestFn_htab_del).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem returning_clear_storage_mark_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run High.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exact(reusable_set_high s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run a High).
Qed.

Theorem returning_clear_storage_delete_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run High.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep)].
- exact(f_equal(fun data=>fst data a)Early).
- assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(returning_delete_cell_above_heap inside last hp row v a Ready Hi
(proj1(path_mapped _ _ _ _ Map Seen))Table Eval High).
exact(Keep a High).
Qed.
End Qz1ea6.

Module Qz1ea7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz17a7 Qz17ad Qz1 Qzd57 Qz17 Qz2ff Qz50 Qz7e Qzdeb Qzefd Qz17a3 Qzd6c Qzdec Qz1172 Qz67b Qz9fd Qz6b0 Qz162 Qz889.

Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma message_word_in_interval(msg fence first a:word 64):
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
contained_word msg 176 a ->contained_word fence (w2n first-w2n fence)a.
Proof. unfold contained_word;lia. Qed.

Theorem returning_clear_storage_mark_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Low:88<=w2n fence)
by(exact(proj1(Bounds _ _ Own))).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run fence(w2n first-w2n fence)a
Low ltac:(lia)ltac:(lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
(message_word_in_interval msg fence first a Fence Msg Cell)).
Qed.

Theorem returning_clear_storage_delete_keeps_message_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Disjoint:apart_from(fun b len=>b=fence /\len=w2n first-w2n fence)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row fence (w2n first-w2n fence)a Disjoint(message_word_in_interval msg fence first a Fence Msg Cell))).
unfold contained_word in Cell;apply Writes;[left;lia|lia].
Qed.
End Qz1ea7.

Module Qz1ea8.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qz46 Qz183 Qz17 Qzded Qz115a Qz50 Qzefd Qzdea Qzd6c Qz1705 Qz67b Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qze1d Qz4b.

Open Scope N_scope.

Theorem runtime_key_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp selected key ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)
as(stop & target & Next & Span & Addr & Width & Done & Tables & Keep).
split;[exact Tables|].
pose proof R as(h & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
R Indexes Heap Next (proj1 Span) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(Low & Len & Top).
exact(reusable_set_segment s t hp selected key value ret (proj1 Selected)Heap Limit Map Tab K V Run
b len cell Low Len Top
((proj1(apart_as_segments _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.

Theorem runtime_set_keeps_read_indexes {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address selected) ->
truncate_row s hp selected ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address selected)(array_order(table_arrays_at selected))
(array_capacity(table_arrays_at selected))key hp(table_bytes selected) ->
read_indexes s bs tx ->
(forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from owns row ->apart_from(instance_segments row)selected) ->
mapped s ->has_word s(strlit "t")(table_address selected) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
exact(runtime_key_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first owner spec selected
hp key value ret R Member Field Selected Heap Al Limit (or_introl Key)Indexes Apart Map Tab K V Run).
Qed.
End Qz1ea8.

Module Qz1ea9.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import Qzd6b Qz6b5 Qzdb Qz183 Qzc30 Qzefa Qzd6c Qz9fd Qz6b0 Qz162 Qz889 Qze1d.

Open Scope N_scope.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros [<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem runtime_transaction_read_apart {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec changed:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address changed) ->reusable_instance_ready s hp changed ->
forall base off row,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot s base off(table_address row) ->truncate_row s hp row ->
apart_from(instance_segments row)changed.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Heap Member Different Field Ready base off row Read Slot Live.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall base spec row,represents_block_row s base spec row ->List.In row members ->
forall expected,reusable_instance_ready s hp expected ->
gas_cell s base(record_offset spec)=Word(table_address expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_ & Value) & _ & _).
apply(reusable_address_unique s hp hp item Expected (proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i & selected & AtSpec & AtSel & Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(table_address changed)(map table_address fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map table_address fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj (map table_address old) (map table_address fresh) Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In account_index_table (block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ account_index_table Block MemberBlock)
as(j & peer & _ & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs account_index_table peer Bind InPeer row (proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between (table_address row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite <-Eq].
- destruct(row_at_index _ _ _ (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))
as(j & peer & AtRead & AtPeer & Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx (Build_record_table 8 20 24 32) peer Bind InPeer row
(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map table_address fresh)i=Some(table_address changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map table_address fresh)j=Some(table_address row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map table_address fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End Qz1ea9.

Module Qz1eaa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdf9 Qzdb Qz3 Qz17ad Qz1 Qz17e Qz46 Qz183 Qz17 Qzdfe Qzded Qz2ff Qz115a Qz7e Qzd6c Qz1ea8 Qz1154 Qz1172 Qz1ea9 Qz5 Qz67b Qz9fd Qz9ec Qz6b7 Qz6b0 Qzf80 Qz162 Qz9f7 Qz889 Qze1d Qz4b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_indexed_clear_storage_mark {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->reached clear_storage en table_set s ->
(forall hp row key,heap_ptr_at s hp ->gas_cell s tx 24=Word(table_address row) ->
reusable_instance_ready s hp row ->has_word s(strlit "key")key ->truncate_row s hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)) ->
evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables Member Field)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row & Query).
refine(runtime_set_keeps_read_indexes s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _
(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row
Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.

Theorem returning_indexed_storage_key {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
code s=guest_table ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->R s ->read_indexes s bs tx ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R Code Key (Before & After) Tables Reads Run.
set(buf:=block_key_address bs)in *.
destruct(storage_key_range s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split.
- exact(runtime_storage_key_frame s t bs pl rows n bo arr tx log builder msg fence first
Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp & past & fresh & warm & Ptr & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr Stop (N.le_refl _) Domain Byte _ _ _).
+ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Words;left;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64)
by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold segment_apart in Away;unfold contained_word in Cell.
apply Words;lia.
Qed.
End Qz1eaa.

Module Qz1eab.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz2f4 Qz320 Qz942 Qz19d Qz31f Qz7e Qz34f Qz5 Qz170f Qz1a2 Qz18f4.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Local Definition storage_mark(p:prog 64):bool:=
match p with Call(Some(None,None))f
[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&
bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
| _=>false end.

Local Definition mark_parent(p:prog 64):bool:=
match p with
| Seq a b=>storage_mark a &&negb(storage_mark b)
| DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make")
| _=>false end.

Local Definition out_of_scope_parent(p:prog 64):bool:=
match p with Seq a _=>storage_mark a|_=>false end.
Local Definition nested_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))nested_callees.
Local Definition unexpected_set(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p)
| _=>false end.

Local Example storage_mark_checked:
origins_checked storage_mark mark_parent no_origin /\
excludes_site(disallowed_parent storage_mark mark_parent)(fun _=>true)clear_storage=true /\
forallb(excluded_entry unexpected_set in_clear)(functions guestAst)=true /\
excludes_site unexpected_set in_clear clear_storage=true /\
forallb(excluded_entry out_of_scope_parent in_clear)(functions guestAst)=true /\
excludes_site out_of_scope_parent in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example storage_key_decl:
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [in_clear].

Local Lemma reached_storage_mark {F}(en caller:state 64 F)site args:
code en=guest_table ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_ & _ & Sites & Safe & _).
pose proof(excluded_reach _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
cbn[unexpected_set]in Good;apply Bool.negb_false_iff;exact Good.
Qed.

Theorem clear_storage_mark_uses_key_buffer {F}(en caller:state 64 F)site args buf:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->has_word caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl & Parents) & Root & _ & _ & Local & Scope).
pose proof(reached_storage_mark en caller site args Code At Call)as Mark.
destruct(reached_incoming storage_mark mark_parent no_origin Decl Parents clear_storage en caller site
Code Root eq_refl At Mark)as(p & s & Visit & Edge & [Parent|(f & xs & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(excluded_reach _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(path_code _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1 &&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[mark_parent]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+ match goal with Entry:Qz7e.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
discriminate Mark.
+ match goal with Entry:Qz7e.entry_call s(strlit "sk_make")_ _ _ _|-_ =>
pose proof Entry as(vs & Operands & Lookup & Tick);
pose proof(mapped_body s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->
end.
assert(ReachedKey:reached clear_storage en storage_key(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(transfer_table_bindings_at_reached en _ _ _ (or_intror(or_introl eq_refl))Code ReachedKey);
[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(storage_key,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_ =>
pose proof(returning_storage_key_is_buffer (set_locals ls(dec_clock s)) _ buf ret Cs Global Fit KeyRun)as ->
end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Lemma storage_mark_key_operand p args:
storage_mark p=true ->calls_here p(strlit "htab_set")args ->
exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.

Local Example storage_mark_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem clear_storage_mark_entry_key {F}(en caller:state 64 F)site args buf ls rt:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->
calls_here site(strlit "htab_set")args ->
Qz7e.entry_call caller(strlit "htab_set")args(function_body guestFn_htab_set)ls rt ->
has_word (set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(clear_storage_mark_uses_key_buffer en caller site args buf Code Buf Fit At Call)as Key.
destruct(storage_mark_key_operand site args (reached_storage_mark en caller site args Code At Call)Call)
as(field & value & ->).
destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz1eab.

Module Qz1eac.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qze58 Qz3 Qz1 Qz46 Qz183 Qz17 Qzded Qzefd Qzdea Qzd6c Qz1705 Qz18ab Qz5 Qz67b Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qz1173 Qz889 Qze55 Qze1d Qz4b.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_key_set_keeps_fields_and_regions {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer) /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(stop & target & Stop & Span & Address & Size & New & Tables & Keep).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(widen_truncate_row t hp stop other (proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell).
Qed.

Theorem returning_transaction_key_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(returning_transaction_key_set_keeps_fields_and_regions s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as(Tables & Cells & Links & Regions).
exact(conj Tables(conj Cells Links)).
Qed.

Theorem returning_transaction_set_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(returning_transaction_key_set_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit (or_introl Key)Map T K V Run).
Qed.
End Qz1eac.

Module Qz1ead.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qzdb Qz3 Qzd6b Qzdf9 Qz1ea6 Qz1ea7 Qz1eaa Qz17ad Qz1 Qz2f4 Qz17e Qz46 Qz117a Qz17 Qzdfe Qzded Qz942 Qz944 Qzc30 Qz1174 Qz2ff Qz945 Qz1179 Qz115a Qz51 Qzefa Qz19d Qz31f Qzeaf Qz7e Qz461 Qz1eab Qzd6c Qz1172 Qz1eac Qz5 Qz67b Qz9fd Qz9ec Qz6b7 Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qz1a2 Qz1173 Qz889 Qz18f4 Qze1d Qz4b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_storage_clear_reached_call_with_message {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,contained_word msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(returning_indexed_clear_storage_mark en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(returning_clear_storage_mark_keeps_high_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(returning_clear_storage_mark_keeps_message_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(old_owned_region_keeps_transaction_fields z t bs pl rows n bo arr tx log builder msg fence first
hp hp (block_key_address bs)64 Tables Ptr Stop (N.le_refl _)Buffer (proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold contained_word in Cell;pose proof(proj2 Order);lia.
Qed.

Theorem indexed_storage_clear_reached_call {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(indexed_storage_clear_reached_call_with_message en caller site f args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)
as(Tables & Indexes & Ordered & Links & Cells & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End Qz1ead.

Module Qz1eae.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd6b Qzd62 Qzdb Qz46 Qzd57 Qzdd9 Qzd63 Qz115a Qz16f0 Qzdea Qzd6c Qz67b Qz9fd Qz162 Qz4b.

Open Scope N_scope.

Theorem runtime_journal_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(runtime_tables_across_journal s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop (proj1 Span) Domain Byte _ _ _).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B & W & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents B Wide b len Seg)
as(_ & _ & Top).
specialize(Away log journal_bytes b len J Seg).
unfold contained_word in Cell;unfold segment_apart in Away;apply Write;lia.
Qed.
End Qz1eae.

Module Qz1eaf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz18f1 Qz1 Qz46 Qzd57 Qzdd9 Qz183 Qz17 Qzded Qz1174 Qz2ff Qzd63 Qz115a Qzf17 Qz50 Qz51 Qzefa Qz7e Qzddf Qz1eae Qzd6c Qz1ea8 Qz1705 Qz1172 Qz1ea9 Qz1eac Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qz1173 Qz889 Qze1d Qz4b.

Import Qz67b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_commit_jset_keeps_fields_and_message {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs /\off=72 \/base=tx /\off=8) ->
leaf_table_slot z base off(table_address q) ->truncate_row z stop q ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)q ->
apart_from(instance_segments q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(runtime_transaction_read_apart z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(runtime_key_set_keeps_read_indexes z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_key_set_keeps_fields_and_regions z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_ & CellsLast & LinkedLast & Message).
split;[exact(runtime_msg_state_frame last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(read_indexes_state_frame last t bs tx End ReadsLast)|split;[|split]].
- apply(transaction_field_floor_frame s t tx Floor);intros spec MemberSpec.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell s tx(record_offset spec)).
rewrite End;change(gas_cell last tx(record_offset spec)=gas_cell s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(linked_transaction_field_data last t tx spec(f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
assert(Within:contained_word fence(w2n first-w2n fence)a)by(unfold contained_word in *;lia).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold contained_word in Cell;apply Write;[left;lia|lia].
Qed.
End Qz1eaf.

Module Qz1eb0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qz46 Qz39b Qze15 Qz17 Qzded Qzc30 Qz115a Qzefa Qzdeb Qz9fa Qzdee Qzd6c Qz1ea9 Qz67b Qz9fd Qz6b0 Qz162 Qz9f7 Qz889 Qze1d.

Open Scope N_scope.

Theorem runtime_transaction_delete_keeps_reads {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->read_indexes s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->
gas_cell s tx(record_offset spec)=Word(table_address selected) ->truncate_row s hp selected ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address selected) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=selected)
by(apply(reusable_address_unique s hp hp row selected Ready (proj1 Row));congruence).
subst row;exact(proj1(linked_member_delete s t hp selected ret (proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec (table_address selected)ret Tables Member Field Map Tab Run Contents)as(TablesT & Keep & High).
split;[exact TablesT|].
pose proof Tables as(h & past & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(PtrT:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT (N.le_refl _) Domain Byte _ _ _).
- unfold gas_cell;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(runtime_transaction_read_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field (proj1 Row)base off q Which Slot Live)as ApartRows.
apply(runtime_delete_writes s t selected hp ret (proj1 Row)Code Tab Run).
intros(addr & size & Target & CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz1eb0.

Module Qz1eb1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qz46 Qz183 Qze15 Qz17 Qzded Qzc30 Qzefa Qz9fa Qzdeb Qzdee Qzd6c Qz18ab Qz5 Qz67b Qz9fd Qz6b0 Qz162 Qz1173 Qz889 Qze55 Qze1d Qz4b.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_transaction_delete_keeps_linked_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->
mapped s ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
R t /\(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/linked_transaction_field s tx peer) ->linked_transaction_field t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(linked_member_delete s t hp r ret (proj1 Linked)(proj2 Linked)Code T Run)as(Deleted & Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,heap_ptr_at s frontier ->
represents_block_row s tx spec row ->reusable_instance_ready s frontier row ->
reusable_table_contents t frontier(table_address row)(table_bytes row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct Bind as((_ & Cell) & _ & _).
assert(Eq:row=r)by(apply(reusable_address_unique s hp hp row r Ready (proj1 Linked));congruence).
now subst row. }
destruct(runtime_message_delete s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(table_address r)ret Layout Member Slot Map T Run Contents)as(Tables & Keep & High).
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap & other & Heap & Other & Row)];[contradiction|].
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(truncate_row_segments s t hp other Row Domain Byte).
assert(Apart:apart_from(instance_segments other)r).
{ exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Different) Slot (proj1 Linked) Other (proj1 Row)). }
intros b len a Seg Cell;apply(runtime_delete_writes s t r hp ret (proj1 Linked)Code T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold segment_apart in Disjoint;unfold contained_word in *;lia.
Qed.
End Qz1eb1.

Module Qz1eb2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz17a7 Qz1 Qzd57 Qzdd9 Qz17 Qz1174 Qz2ff Qzd63 Qz1179 Qz115a Qz50 Qz51 Qzefa Qz7e Qz1eb0 Qz17a3 Qz1eae Qzd6c Qz1eb1 Qz1172 Qz9fd Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qze1d Qz4b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem returning_indexed_storage_delete_keeps_fields {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Reads & Ordered & Link);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Link spec Member)). }
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_ & ReadsZ).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Ordered:transaction_fields_after_record z tx).
{ apply(transaction_field_floor_frame s z tx Floor);intros spec Member;exact(Old _ (transaction_field_fits spec Member)). }
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(runtime_transaction_delete_keeps_reads z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast & ReadsLast).
destruct(returning_transaction_delete_keeps_linked_fields z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_ & CellsLast & LinkedLast).
apply(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+ apply(transaction_field_floor_frame z last tx Ordered);intros spec MemberSpec;exact(CellsLast _ (transaction_field_fits spec MemberSpec)).
+ intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End Qz1eb2.

Module Qz1eb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz464 Qz2a0 Qz2c8 Qzd95 Qz3 Qz248 Qz191 Qz50 Qz51 Qz19d Qz7e Qz684 Qz5 Qz9b4 Qz8c.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Definition storage_clear_delete_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition storage_clear_delete_call:=Call(Some(None,None))(strlit "jdel")storage_clear_delete_args.
Local Definition return_zero:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition delete_tail:=Seq storage_clear_delete_call return_zero.
Local Definition after_lookup:=
match clear_storage with Dec _ _ _ (DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition early_test:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=
match p with Seq(If _ (panLang.Return _) Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition delete_tail_mark(p:prog 64):=
match p with Seq(Call _ f _)(panLang.Return _) => bool_decide(f=strlit "jdel")|_=>false end.

Local Example clear_prefix_checked:
prefix_target lookup_mark [] clear_storage=Some after_lookup /\
prefix_target delete_tail_mark [] on_hit=Some delete_tail /\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true /\
arithmetic_read_only(arithmetic_reader 10)early_test=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example after_lookup_shape:after_lookup=Seq early_test on_hit.
Proof. reflexivity. Qed.

Local Example journal_delete_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_storage_clear_cut {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/
exists caller en last value,reached clear_storage s storage_clear_delete_call caller /\
reached clear_storage s journal_del en /\state_frame en=state_frame caller /\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\state_frame t=state_frame last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup & Delete & Pure & Guard).
destruct(checked_prefix_path _ _ _ _ Lookup _ _ _ _ _ (reached_root _ _)Run)
as(u & result & Path & At & _ & Suffix).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(v & Full & Frame).
rewrite Run in Full;injection Full as <-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(early_test,u))as[[out|] z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(before_mark_state _ _ _ _ _ Path)as(mid & Prefix & Entry).
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Pure s mid None Code Prefix)as Begin.
pose proof(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10)
_ Guard u result (Some(panSem.Return ret))
(path_code _ _ Code _ _ At)Gate)as End.
change(memory_globals (state_frame t)=memory_globals s).
rewrite Frame;change(memory_globals result=memory_globals s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(checked_prefix_path _ _ _ _ Delete _ _ _ _ _ Hit Suffix)
as(caller & stop & Cut & Tail & _ & Exec).
destruct(caller_path_exit_frame _ _ _ _ _ Cut _ _ Exec)as(w & Whole & Same).
rewrite Suffix in Whole;injection Whole as <-.
destruct(returning_sequence storage_clear_delete_call return_zero caller stop ret eq_refl Exec)
as(after & Call & Return).
unfold return_zero in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as <- <-.
pose proof(reached_child _ _ _ _ _ _ Tail (seq_left_run _ _ _))as Seen.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & body & ls & rt & value & last & Args & Look & Body & _ & ->).
assert(Entered:entry_call caller(strlit "jdel")storage_clear_delete_args body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Call]]. }
pose proof(path_code _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+ exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+ now rewrite Frame,Same.
Qed.
End Qz1eb3.

Module Qz1eb4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzdb Qz3 Qz1eb2 Qz1ea6 Qz1ea7 Qz1ead Qzd57 Qz17 Qzdfe Qz1179 Qz115a Qz50 Qz51 Qzd6c Qz5 Qz67b Qz9ec Qz1eb3 Qz6b7 Qz6b0 Qz1175 Qz1173 Qz889 Qz18f4.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem returning_indexed_storage_clear_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)
(returning_indexed_storage_delete_keeps_fields en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_high_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_message_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.

Theorem returning_indexed_storage_clear {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(returning_indexed_storage_clear_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qz1eb4.

Module Qz1eb5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qzdb Qz3 Qz1e71 Qz1eaf Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz115a Qz50 Qz51 Qz19d Qz7e Qz65a Qz1eb4 Qzd6c Qz1705 Qz5 Qz9fd Qz9ec Qz6b7 Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qz1173 Qz889 Qz18f4.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Import Qz67b.

Theorem returning_indexed_commit_frame {F}(en t:state 64 F)ret(P:state 64 F->Prop):
code en=guest_table ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->
returning_frame_calls commit en P commit_writer ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
exact(Same (state_frame u)(state_frame v)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same (state_frame t)t eq_refl eq_refl eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Same en (state_frame en)eq_refl eq_refl eq_refl Seed)).
Qed.

Theorem returning_indexed_modify_state_commit_with_message {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,contained_word msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,contained_word msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Scratch & Message);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Scratch & Message).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.

Theorem returning_indexed_modify_state_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(returning_indexed_modify_state_commit_with_message en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)
as(Tables & Indexes & Ordered & Linked & Scratch & Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End Qz1eb5.

Module Qz1eb6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzdb Qz3 Qz18f2 Qz1 Qzd57 Qz17 Qzdfe Qz115a Qz1eb5 Qzd6c Qz5 Qz9fd Qz9ec Qz6b7 Qzf80 Qz1175 Qz1173 Qz889 Qz4b.

Open Scope N_scope.

Definition separated_account_commit_key tx (key:word 64):=
w2n key+27<=w2n(tx:word 64)+72 \/(w2n heap_limit<=w2n key /\w2n key+20<=dimword 64).

Theorem returning_indexed_commit_with_separated_key {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret address:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")address ->separated_account_commit_key tx address ->
evaluate(function_body guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(returning_indexed_modify_state_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from address (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold has_word in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End Qz1eb6.

Module Qz1eb7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz998 Qz109a Qz3 Qz1176 Qz17 Qz115a Qzd6c Qz5 Qz162 Qzde9 Qz1175 Qz1173 Qz889 Qz4b.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).

Theorem returning_account_copy_heap_frame {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp (heap_next hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(acct_copy_fresh s t hp ret Map Ptr Hi Run)as(_ & Span & G & Keep).
set(next:=heap_next hp(n2w 56))in *.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite aligned_heap_next_words by
(try exact Al;change(w2n heap_limit)with 2952790016 in Hi;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.

Theorem returning_account_copy_keeps_indexed_tables {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _).
exact(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first
hp (heap_next hp(n2w 56)) Layout Indexes Floor Links (returning_account_copy_heap_frame s t hp ret Map Ptr Align Hi Run)).
Qed.
End Qz1eb7.

Module Qz1eb8.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz887 Qz2f4 Qz320 Qz942 Qz19d Qz31f Qz7e Qz34f Qz5 Qz4c0.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_name := (strlit "modify_state_commit").

Local Definition commit_body_marker (p:prog 64):bool:=
match p with Seq a (DecCall _ _ f _ (Seq (If _ _ _) (panLang.Return _))) =>
invokes_name (strlit "set_account") a && bool_decide(f=strlit "acct_is_empty")
| _=>false end.

Local Definition transfer_commit key account (p:prog 64):bool:=
match p with panLang.Call (Some(None,None)) f [Var Local k;Var Local v] =>
bool_decide(f=commit_name) && bool_decide(k=key) && bool_decide(v=account)
| _=>false end.

Local Definition sender_commit:=transfer_commit(strlit "sender")(strlit "s").
Local Definition recipient_commit:=transfer_commit(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name commit_name p &&negb(sender_commit p ||recipient_commit p).
Local Definition commit_parent mark (p:prog 64):bool:=
match p with Seq a b=>mark a &&negb(mark b)|_=>false end.

Local Example commit_origins_checked:
origins_checked commit_body_marker no_origin (fun f=>bool_decide(f=commit_name)) /\
excludes_site(disallowed_parent commit_body_marker no_origin)(fun _=>true)move=true /\
forallb(excluded_entry other_commit transfer_callee)(functions guestAst)=true /\
excludes_site other_commit transfer_callee move=true /\
origins_checked sender_commit (commit_parent sender_commit) no_origin /\
excludes_site(disallowed_parent sender_commit (commit_parent sender_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent sender_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "sender")(commit_parent sender_commit)transfer_callee move=true /\
origins_checked recipient_commit (commit_parent recipient_commit) no_origin /\
excludes_site(disallowed_parent recipient_commit (commit_parent recipient_commit))(fun _=>true)move=true /\
forallb(excluded_entry (commit_parent recipient_commit) transfer_callee)(functions guestAst)=true /\
scoped_slot(strlit "recipient")(commit_parent recipient_commit)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_decl:
FLOOKUP guest_table commit_name=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma commit_operands key account site args:transfer_commit key account site=true ->
calls_here site commit_name args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold transfer_commit in Mark.
repeat match type of Mark with
| context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]
end;try discriminate Mark.
cbn[calls_here]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.

Local Lemma commit_binds_key {F}(s:state 64 F)operand account key ls rt:
code s=guest_table ->has_word s operand key ->
Qz7e.entry_call s commit_name[Var Local operand;Var Local account]commit ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as <-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Local Lemma reached_commit_parent {F}(en caller:state 64 F)mark site:
origins_checked mark (commit_parent mark) no_origin ->
excludes_site(disallowed_parent mark (commit_parent mark))(fun _=>true)move=true ->mark move=false ->
code en=guest_table ->reached move en site caller ->mark site=true ->
exists p,reached move en p caller /\commit_parent mark p=true.
Proof.
intros(Decl & Parents)Root Off Code At Mark.
destruct(reached_incoming mark (commit_parent mark) no_origin Decl Parents move en caller site
Code Root Off At Mark)as(p & s & Visit & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[commit_parent]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold commit_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem transfer_commit_reads_its_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->has_word en(strlit "sender")sender ->
has_word en(strlit "recipient")recipient ->reached move en commit seen ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl & Parents) & Root & Only & InRoot &
SenderOrigin & SenderRoot & StableSender & ScopedSender &
RecipientOrigin & RecipientRoot & StableRecipient & ScopedRecipient).
destruct(reached_incoming commit_body_marker no_origin (fun f=>bool_decide(f=commit_name))
Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)
as(site & caller & At & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name commit_name site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(excluded_reach _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
destruct(sender_commit site)eqn:From.
- rewrite(commit_operands _ _ _ _ From Call)in Entry.
left;refine(commit_binds_key caller (strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(reached_commit_parent en caller sender_commit site SenderOrigin SenderRoot eq_refl Code At From)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "sender")(commit_parent sender_commit)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:recipient_commit site=true)by(destruct(recipient_commit site);[reflexivity|discriminate Safe]).
rewrite(commit_operands _ _ _ _ To Call)in Entry.
right;refine(commit_binds_key caller (strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(reached_commit_parent en caller recipient_commit site RecipientOrigin RecipientRoot eq_refl Code At To)
as(p & P & Mark).
unfold has_word;rewrite(scoped_slot_sound (strlit "recipient")(commit_parent recipient_commit)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End Qz1eb8.

Module Qz1eb9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1eb6 Qz1 Qz1eb7 Qzd57 Qz17 Qzdfe Qz944 Qz2ff Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz5 Qz1181 Qz9ec Qz6b7 Qz1a2 Qz18f4 Qz1eb8.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation copy_body := (function_body guestFn_acct_copy).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Local Example transfer_writers_checked:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem indexed_transfer_commit_frame {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t /\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout & Indexes & Floor & Links).
pose proof(transfer_table_bindings_at_reached en z move_body commit
(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,has_word z(strlit "addr")address /\separated_account_commit_key tx address).
{ destruct(transfer_commit_reads_its_address en z sender recipient (proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address & Addr & Range).
destruct(returning_indexed_commit_with_separated_key z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)
as(New & NewIndexes & NewFloor & NewLinks & High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) High).
Qed.

Theorem returning_indexed_transfer_commit {F}(en z t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first sender recipient ret:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(indexed_transfer_commit_frame en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.

Theorem indexed_transfer_prefix {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_account_commit_key tx sender ->separated_account_commit_key tx recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall p args,calls_here p(strlit "get_account")args ->
preserves_invocation move_body en R p(strlit "get_account")args) ->
reached move_body en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(returning_transfer_prefix en caller site R Map Ready _
(fun p Good=>returning_sender_store_keeps_indexes en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)
_ At Mark).
- intros s t;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+ apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+ apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "acct_copy")args body ls rt r (proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
destruct(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout & Indexes & Floor & Links).
exact(returning_account_copy_keeps_indexed_tables z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+ apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(quiet_call_finishes_as_return s t(strlit "modify_state_commit")args body ls rt r (proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(returning_indexed_transfer_commit en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Qz1eb9.

Module Qz1eba.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz117d Qz123 Qz464 Qz2a0 Qzdb Qz3 Qz1 Qz1176 Qz17 Qzc43 Qz2ff Qz50 Qz51 Qz19d Qz7e Qz684 Qz5 Qz1181 Qz130 Qz162 Qzde9 Qz1a2 Qz117e Qz8c Qz4b.

Open Scope N_scope.

Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(copy_local_account(strlit "r"))
(Seq add_amount(Seq(copied_balance_store_at(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP guest_table(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(function_body guestFn_u256_add,fields)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem returning_receiver_balance_frame {F}(s t:state 64 F)(R:state 64 F->Prop) ret:
(forall u v,state_frame v=state_frame u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(returning_binding_state _ _ _ _ _ receiver_balance_suffix s s t ret (reached_root _ _)Run)
as(vs & body & ls & shape & value & loaded & finish & Args & Lookup & _ & ReadRun & AtCopy & Tail & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in * end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp & Ptr & Align & Hi).
destruct(returning_sequence (copy_local_account(strlit "r")) _ before finish ret eq_refl Tail)
as(copied & Copy & Suffix).
destruct(local_account_copy_globals before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)
Ptr Align Hi Copy)as(Address & Fit & GlCopy & Heap & CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy (seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(returning_sequence add_amount _ copied finish ret eq_refl Suffix)as(sum & Add & Rest).
destruct(returning_local_call copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn & ls' & sh & v & out & (vals & Operands & L & Tick) & Calc & Data & Bind).
pose proof(path_code _ _ (proj1 Map) _ _ AtAdd)as C.
rewrite C in L.
pose proof(@arithmetic_functions_sound F 8(strlit "u256_add")eq_refl vals fn ls' sh
L (set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:memory_globals sum=memory_globals copied).
{ change(memory_globals(state_frame sum)=memory_globals copied);rewrite Data;exact Pure. }
assert(SumPtr:has_word sum(strlit "r")hp).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(assigned_return_shape copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word & Bound & Width).
destruct(returning_sequence (copied_balance_store_at(strlit "r")) _ sum finish ret eq_refl Rest)
as(updated & Write & CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n heap_limit)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(copied_balance_store_keeps_older_words sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals & Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1 & _ & E1 & _).
destruct(evaluate_invariants _ _ _ _ Write)as(D2 & _ & E2 & _).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp (heap_next hp(n2w 56))).
{ constructor.
- exact Old.
- unfold heap_ptr_at;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(upper_frame_of_copied_balance sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _ (path_mapped _ _ _ _ Map AtCopy) (mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Add (mapped_preserved _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy)))) Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd (seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore (seq_right_run _ _ _ _ Write))as AtCommit.
destruct(returning_sequence commit_receiver end_return updated finish ret eq_refl CommitTail)
as(saved & Committed & Return).
apply return_zero_state in Return;subst finish.
destruct(returning_local_call updated saved None(strlit "modify_state_commit")_ Committed)
as(proc & locals' & result_shape & res & final & Entry & Call & Exit & _).
pose proof Entry as(argv & _ & Look & _).
pose proof(mapped_body updated _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Map) _ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _ (Commit _ _ _ Entered (Same updated (set_locals locals'(dec_clock updated)) eq_refl Updated)Call)).
exact Exit.
Qed.
End Qz1eba.

Module Qz1ebb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd57 Qz797 Qz191 Qz17 Qzdfe Qz2ff Qz321 Qz945 Qz51 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz9ec Qz6b7 Qz1a2.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
End Qz1ebb.

Module Qz1ebc.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qz993 Qzd6b Qzdb Qz3 Qz1eb6 Qz1 Qz116f Qz1159 Qz183 Qz17 Qz115a Qzf17 Qz50 Qz51 Qzefa Qzd6c Qz1705 Qz1172 Qz1eac Qz5 Qz1181 Qz67b Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qz1173 Qz116c Qz889 Qze1d.

Open Scope N_scope.

Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma linked_transaction_read_from_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_transaction_field s tx account_reads ->linked_account_reads s tx.
Proof.
intros Tables (hp & row & Ptr & Field & Linked).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_reads(table_address row)Tables read_row Field)
as(h & actual & Heap & _ & Address & (Slot & Width & _) & Ready & _).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.

Theorem indexed_transaction_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables & (Read & Block) & Floor & Links).
destruct Read as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_mark_read s t 8 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en tx(record_offset account_reads)=Word(table_address row)).
{ change(gas_cell(state_frame en)tx 8=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(returning_transaction_key_set_keeps_fields_and_regions en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field (truncate_row_frame s en hp row Entry Linked)
PtrE Align Hi Safe Me T K V Body)as(New & Cells & Kept & Regions).
assert(Layout:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first)
by(exact(runtime_msg_state_frame fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
{ intros spec Member;exact(linked_transaction_field_data fin t tx spec(f_equal (@memory_globals F)Exit)
(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+ exact(linked_transaction_read_from_layout t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+ exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+ apply(transaction_field_floor_frame en t tx OrderE);intros spec Member.
change(gas_cell(state_frame t)tx(record_offset spec)=gas_cell en tx(record_offset spec)).
rewrite Exit;exact(Cells _ (field_fit spec Member)).
+ exact LinksT.
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End Qz1ebc.

Module Qz1ebd.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qzd6b Qz6b5 Qzdb Qze58 Qz3 Qz1 Qz994 Qz46 Qz116f Qz1158 Qz1ebc Qz183 Qz17 Qzded Qzc30 Qz50 Qz51 Qzefa Qzefd Qzdea Qzd6c Qz1705 Qz5 Qz67b Qz1181 Qz9fd Qz6b0 Qzf80 Qz162 Qz9f7 Qz1175 Qzd66 Qz1173 Qz889 Qze55 Qze1d.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp item spec peer:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->gas_cell s bs 72=Word(table_address item) ->reusable_instance_ready s hp item ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address peer) ->
reusable_instance_ready s hp peer ->apart_from(instance_segments peer)item.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Group & Unique & _)
Hp Fld BlockItem Member Slot TxItem.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block MemberBlock)
as(pre & selected & post & Old & ((_ & Cell) & _)).
destruct(row_binding_member s tx _ fresh spec Tx Member)
as(earlier & kept & later & Fresh & ((_ & Other) & _)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(gas_cell s bs 72=Word(table_address selected))in Cell.
assert(First:selected=item).
{ apply(reusable_address_unique s hp hp selected item (proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(reusable_address_unique s hp hp kept peer (proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj (map table_address old)(map table_address fresh)Unique(table_address item)
(in_map table_address old item Selected)ltac:(rewrite Equal;exact(in_map table_address fresh peer Kept))).
Qed.

Theorem indexed_block_account_mark_with_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
(forall hp row,heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
table_bytes row=20 ->runtime_set_key s hp row addr) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t /\
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables & (_ & Block) & Floor & Links).
destruct Block as(hp & row & Ptr & Slot & Linked & Width).
pose proof Tables as(cap & old & fresh & warm & Heap & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
destruct(returning_block_mark s t bs (table_address row)ret (proj1 Map)Bs Slot Run)
as(en & fin & value & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
destruct(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Entry)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)Ready)
as(TablesE & IndexesE & OrderE & LinksE).
assert(Field:gas_cell en bs 72=Word(table_address row)).
{ change(gas_cell(state_frame en)bs 72=Word(table_address row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(RowE:truncate_row en hp row)by(exact(truncate_row_frame s en hp row Entry Linked)).
assert(MemberBlock:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
assert(Safe:runtime_set_key en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(repeat_read_frame s en hp row addr Entry Resident). }
destruct(runtime_set_with_key en fin bs pl rows n bo arr tx log builder msg fence first
block_fields account_index_table row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)
as(stop & target & Next & Span & Address & Size & New & TablesF & Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
assert(Cells:forall off,off+8<=72 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Fit;unfold gas_cell;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->linked_transaction_field fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h & peer & H & Peer & Row).
unfold heap_ptr_at in PtrE,H;rewrite PtrE in H;injection H as <-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(widen_truncate_row fin hp stop peer (proj1 Span)).
apply(truncate_row_segments en fin hp peer Row Domain Byte).
assert(Apart:apart_from(instance_segments peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base & W & Wide & Contents).
destruct(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & Top).
exact(reusable_set_segment en fin hp row addr(n2w 1)value (proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(apart_as_segments _ _))Apart b len Seg)Cell). }
assert(BlockF:linked_block_index fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold gas_cell;rewrite(Keep bs 80).
+ exact Field.
+ left;left;left;split;reflexivity.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(indexed_transfer_tables_same_data fin t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Exit)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)
(conj TablesF(conj(conj(linked_transaction_read_from_layout fin bs pl rows n bo arr tx log builder msg fence first
TablesF (LinksF (Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(transaction_field_floor_frame en fin tx OrderE(fun spec Member=>Cells _ (field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qz1ebd.

Module Qz1ebe.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz993 Qzd6b Qz2a0 Qz9b7 Qzd62 Qz3 Qz1eb6 Qz1 Qz1ebd Qz1ebc Qz183 Qz17 Qz1aa4 Qze93 Qz2ff Qz50 Qz51 Qzcfa Qz7e Qz1705 Qz5 Qz67b Qz1181 Qz9fd Qzf80 Qz162 Qz9f7 Qze1d.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation block_mark := (function_body guestFn_record_pre_state_read).

Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.

Local Lemma frame_keeps_indexes (s t:state 64 F):
state_frame t=state_frame s ->R s ->R t.
Proof.
intro Frame;exact(indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F)Frame)(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame)).
Qed.

Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Owned:forall (s:state 64 F),R s ->forall a,tracked a ->
exists b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len /\contained_word b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
R t /\forall a,tracked a ->memory t a=memory s a.

Local Lemma tracked_kept(s t:state 64 F):
R s ->(forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a) ->
forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b & len & Region & Cell).
exact(Frame b len a Region Cell).
Qed.

Local Lemma frame_keeps_tracked (s t:state 64 F):
state_frame t=state_frame s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.

Local Lemma returning_indexed_block_lookup s t ret:
reached root start block_lookup_tail s ->R s ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(block_lookup_frame_reached_read root start s t addr ret At
(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark & marked & before & last & value &
AtMark & Entry & Key & Write & ReadEntry & _ & AtRead & Read & Exit)].
- exact(conj(frame_keeps_indexes s t Same Live)(frame_keeps_tracked s t Same)).
- pose proof(frame_keeps_indexes s mark Entry Live)as Rm.
destruct(indexed_block_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr value (path_mapped _ _ _ _ Map AtMark)Rm Key (fun hp row=>BlockKey mark hp row AtMark Rm)Write)
as(Updated & KeepMark).
destruct(Witness before last ret AtRead(frame_keeps_indexes marked before ReadEntry Updated)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track.
rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(frame_keeps_tracked marked before ReadEntry a Track), (tracked_kept mark marked Rm KeepMark a Track).
exact(frame_keeps_tracked s mark Entry a Track).
Qed.

Theorem returning_indexed_optional_with_frame s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t /\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(returning_sequence (mark_read_call 8 "addr") (after_account_mark optional) s t ret eq_refl Run)
as(u & Mark & Tail).
destruct(indexed_transaction_account_mark_with_frame s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr (fun hp row=>TxKey s hp row Live)Mark)as(Ru & KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u addr Ptr Mark)as Au.
destruct(optional_mark_branches _ _ u t addr ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- split;[exact(frame_keeps_indexes u t Same Ru)|].
intros a Track;rewrite(frame_keeps_tracked u t Same a Track).
exact(tracked_kept s u Live KeepFirst a Track).
- pose proof(frame_keeps_indexes u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(state_frame mark));rewrite Entry;exact Mu. }
destruct(indexed_transaction_account_mark_with_frame mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM (fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked & KeepSecond).
destruct(returning_indexed_block_lookup marked last value
AtBlock Rmarked (account_mark_keeps_bindings mark marked addr AddrM MarkM)Read)as(Rlast & KeepRead).
split;[exact(frame_keeps_indexes last t Exit Rlast)|].
intros a Track;rewrite(frame_keeps_tracked last t Exit a Track), (KeepRead a Track),
(tracked_kept mark marked Rm KeepSecond a Track), (frame_keeps_tracked u mark Entry a Track).
exact(tracked_kept s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.

Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R := (fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall (s:state 64 F) hp row,R s ->heap_ptr_at s hp ->leaf_table_slot s tx 8(table_address row) ->
truncate_row s hp row ->table_bytes row=20 ->runtime_set_key s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->table_bytes row=20 ->
runtime_set_key s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.

Theorem returning_indexed_optional_account s t ret:
reached root start optional s ->R s ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(returning_indexed_optional_with_frame root start bs pl rows n bo arr tx log builder msg fence first addr
(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a [].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a []].
Qed.
End OptionalAccount.
End Qz1ebe.

Module Qz1ebf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz9b7 Qz6b5 Qzdb Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1ebe Qz186f Qz183 Qz17 Qz946 Qz9e3 Qz2ff Qz60f Qzd63 Qzefa Qz7e Qz1a3 Qzd6c Qz1705 Qz1183 Qz5 Qz67b Qz1181 Qz9fd Qz1d Qz6b0 Qzf80 Qz162 Qz9f7 Qzd66 Qze1d Qz4b.

Open Scope N_scope.

Local Abbreviation optional := (function_body guestFn_get_account_optional).

Definition separated_block_account_key(bs addr:word 64):=
w2n addr+27<=w2n bs+80 \/(w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64).

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
w2n bs+80<=w2n(table_address row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(reusable_address_unique s hp hp chosen row Ready(proj1 Linked));change(gas_cell s bs 72=Word(table_address chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Head:instance_segments row(table_address row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold segment_apart in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem returning_initialized_indexed_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start optional s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->separated_block_account_key bs addr ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(TxRange:separated_account_commit_key tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(returning_indexed_optional_account optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret (reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(table_address row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row
(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.

Import Qz183 Qz1705 Qz67b.

Theorem returning_initialized_indexed_optional_with_message input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start optional s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
R s ->w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->
(forall u hp row,R u ->heap_ptr_at u hp ->leaf_table_slot u tx 8(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
(forall u hp row,reached optional s (function_body guestFn_record_pre_state_read)u ->
R u ->heap_ptr_at u hp ->leaf_table_slot u bs 72(table_address row) ->
truncate_row u hp row ->table_bytes row=20 ->runtime_set_key u hp row addr) ->
evaluate(optional,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,contained_word msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(returning_indexed_optional_with_frame optional s bs pl rows n bo arr tx log builder msg fence first addr
(contained_word msg 176) Ms TxKey BlockKey _ _ s t ret (reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & _).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold contained_word in *;lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other & nib & B & Nib & Before).
pose proof(proj1 Ready)as(h & older & new & hot & H & A & Limit & BsBefore & TxFence & Fence & Msg & First & Block & _).
rewrite Block in B;injection B as <-.
exact(returning_witness_keeps_indexed_tables_and_message input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qz1ebf.

Module Qz1ec0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz887 Qz2f4 Qz320 Qz431 Qz4bf Qz942 Qz50 Qz19d Qz31f Qz7e Qz34f Qz5 Qz1a2.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Definition read_site f b key (p:prog 64):bool :=
match p with DecCall x One n [Var Local k] _ =>
bool_decide(x=b) && bool_decide(n=f) && bool_decide(k=key)
| _=>false end.

Local Definition sender_site := read_site get (strlit "s") (strlit "sender").
Local Definition recipient_site := read_site get (strlit "r") (strlit "recipient").

Local Definition account_wrapper (p:prog 64):bool :=
read_site get_optional (strlit "a") (strlit "addr") p &&
match p with DecCall _ _ _ _ (Seq (If _ call _) (panLang.Return _)) =>
invokes_name (strlit "acct_empty") call
| _=>false end.

Local Definition optional_reader (p:prog 64):bool :=
match p with Seq (panLang.Call _ f [panLang.Load One (Op asm.Add [Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g [panLang.Load One (Op asm.Add [Var Global y;Const next]);_] _) =>
bool_decide(f=strlit "htab_set") && bool_decide(g=strlit "htab_get") &&
bool_decide(y=strlit "ts") && bool_decide(next=n2w 16) &&
bool_decide(x=strlit "ts") && bool_decide(off=n2w 8) &&
bool_decide(k=strlit "addr") && bool_decide(one=n2w 1)
| _=>false end.

Local Definition transfer_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition unexpected_read p :=
(invokes_name get_optional p && negb(account_wrapper p)) ||
(invokes_name get p && negb(sender_site p || recipient_site p)).

Local Definition sender_tail :=
match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Local Example read_origins_checked:
origins_checked optional_reader no_origin (fun f=>bool_decide(f=get_optional)) /\
origins_checked account_wrapper no_origin (fun f=>bool_decide(f=get)) /\
excludes_site(disallowed_parent optional_reader no_origin)(fun _=>true)move=true /\
excludes_site(disallowed_parent account_wrapper no_origin)(fun _=>true)move=true /\
forallb(excluded_entry unexpected_read transfer_callee)(functions guestAst)=true /\
excludes_site unexpected_read transfer_callee move=true /\
forallb(excluded_entry sender_site transfer_callee)(functions guestAst)=true /\
excludes_site sender_site transfer_callee sender_tail=true /\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [transfer_callee].

Local Lemma invokes_calls f site args:calls_here site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> _];apply bool_decide_spec;reflexivity.
Qed.

Local Lemma read_operands f b key p args:
read_site f b key p=true ->calls_here p f args ->
exists tail,p=DecCall b One f[Var Local key]tail /\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[read_site calls_here];intros Pass [-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.

Local Lemma initial_sender {F}(en caller:state 64 F)site:
code en=guest_table ->reached move en site caller ->sender_site site=true ->site=move /\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_ & _ & _ & _ & _ & _ & Closed & Tail & Get).
destruct(reach_first _ _ _ _ Visit)as[(-> & ->)|(? & ? & Step & Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:Qz7e.entry_call en get _ _ _ _|-_ =>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.

Theorem transfer_account_read_origin {F}(en on:state 64 F)p:
code en=guest_table ->reached move en p on ->account_wrapper p=true ->
exists site caller args ls rt,reached move en site caller /\calls_here site get args /\
Qz7e.entry_call caller get args account ls rt /\p=account /\on=set_locals ls(dec_clock caller) /\
((caller=en /\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_ & (DeclGet & ParentsGet) & _ & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming account_wrapper no_origin (fun f=>bool_decide(f=get)) DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)
as(site & caller & AtRead & _ & [Off|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & E & Lookup & Tick).
pose proof(mapped_body caller _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ AtRead) Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold unexpected_read in Safe;rewrite(invokes_calls _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(initial_sender en caller site Code AtRead Sender)as(_ & ->).
destruct(read_operands _ _ _ _ _ Sender Call)as(_ & _ & ->);left;auto.
- assert(Recipient:recipient_site site=true)
by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(read_operands _ _ _ _ _ Recipient Call).
Qed.

Theorem transfer_optional_read_origin {F}(en seen:state 64 F):
code en=guest_table ->reached move en optional seen ->
exists site caller args ls rt op_ls op_rt,
reached move en site caller /\
calls_here site get args /\
Qz7e.entry_call caller get args account ls rt /\
Qz7e.entry_call (set_locals ls(dec_clock caller)) get_optional
[Var Local(strlit "addr")] optional op_ls op_rt /\
seen=set_locals op_ls(dec_clock (set_locals ls(dec_clock caller))) /\
((caller=en /\ args=[Var Local(strlit "sender")]) \/
exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail /\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp & ParentsOp) & (DeclGet & ParentsGet) &
RootOp & RootGet & NoBad & NoRootBad & _).
destruct(reached_incoming optional_reader no_origin (fun f=>bool_decide(f=get_optional)) DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)
as(p & on & AtOp & _ & [Off|(f & xs & ols & ort & Name & CallOp & EnterOp & ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold unexpected_read in Form;rewrite(invokes_calls _ _ _ CallOp)in Form.
assert(Wrapper:account_wrapper p=true).
{ destruct(account_wrapper p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:read_site get_optional(strlit "a")(strlit "addr")p=true).
{ unfold account_wrapper in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(read_operands _ _ _ _ _ Mark CallOp)as(_ & _ & Args);exact Args.
}
subst xs.
destruct(transfer_account_read_origin en on p Code AtOp Wrapper)as(site & caller & args & ls & rt & AtRead & Call & Entry & -> & -> & Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End Qz1ec0.

Module Qz1ec1.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz998 Qz109a Qz3 Qz17 Qz944 Qz2ff Qz945 Qzf17 Qz7e Qz461 Qzdea Qzd6c Qz5 Qz162 Qz1a2 Qz4b.

Open Scope N_scope.

Local Abbreviation copy_body := (function_body guestFn_acct_copy).




Local Example copy_decl:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
evm_quiet_fn(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1ec1.

Module Qz1ec2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1ec1 Qz1aa9 Qz3 Qz1 Qz2f4 Qz436 Qz17 Qz942 Qz944 Qz2ff Qz945 Qzf17 Qz19d Qz31f Qz7e Qz461 Qz117b Qzd6c Qz5 Qz4c0 Qz1180 Qz1a3 Qz1d Qz1a2.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation account_body := (function_body guestFn_get_account).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Definition transfer_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees move_body).
Local Definition in_transfer f:=existsb(fun k=>bool_decide(k=f))transfer_callees.

Local Example recipient_binding_checked:
forallb(excluded_entry recipient_account_site in_transfer)(functions guestAst)=true /\
scoped_slot(strlit "recipient")recipient_account_site in_transfer move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem transfer_recipient_keeps_its_key {F}(en caller:state 64 F)site key:
code en=guest_table ->reached move_body en site caller ->recipient_account_site site=true ->
has_word en(strlit "recipient")key ->has_word caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold has_word.
rewrite(scoped_slot_sound (strlit "recipient")recipient_account_site in_transfer
(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.




Local Opaque evaluate.
End Qz1ec2.

Module Qz1ec3.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz1aa4 Qz50 Qz19d Qz7e Qzf17 Qz1170 Qz1159 Qzdea Qzd6c Qz5 Qz1ec0 Qz1ec2.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation account := (function_body guestFn_get_account).
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation get_optional := (strlit "get_account_optional").

Local Example read_declarations:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP guest_table get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma scalar_account_binding {F}(s:state 64 F) f body read_key key ls rt:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "addr",One)],(body,One)) ->
has_word s read_key key ->Qz7e.entry_call s f[Var Local read_key]body ls rt ->
has_word (set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key (vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
injection Lookup as <- _.
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem transfer_optional_table_rows {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:
let R:=fun s=>runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first in
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en (DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->
exists key,has_word caller(strlit "recipient")key /\R caller /\account_key_phase true caller tx key) ->
exists key,R seen /\account_key_phase true seen tx key /\has_word seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
set(s:=set_locals op_ls(dec_clock a))in *.
assert(Same:state_frame s=state_frame caller)by reflexivity.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
Qz7e.entry_call caller get[Var Local operand]account ls rt ->
R caller ->account_key_phase true caller tx key ->
R s /\account_key_phase true s tx key /\has_word s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(runtime_msg_state_frame caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+ destruct Phase as[(Linked & Lo & Hi)|Heap].
* left;exact(conj(account_reads_frame caller s tx Same Linked)(conj Lo Hi)).
* right;exact(heap_account_read_frame true caller s tx key Same Heap).
+
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call) Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- exists sender;exact(Handoff (strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key & Addr & Tables & Phase).
exists key;exact(Handoff (strlit "recipient")key Addr Entry Tables Phase).
Qed.

Theorem transfer_getter_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en account seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_account_read_origin en seen account Code Visit eq_refl)as(site & caller & args & ls & rt & At & Here & Enter & _ & -> & Role).
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(scalar_account_binding en get account (strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(scalar_account_binding caller get account (strlit "recipient")recipient ls rt (path_code _ _ Code _ _ At)(proj1 read_declarations)
(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.

Theorem transfer_optional_read_address {F}(en seen:state 64 F)sender recipient:
code en=guest_table ->reached move en optional seen ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
has_word seen(strlit "addr")sender \/has_word seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(transfer_optional_read_origin en seen Code Visit)as
(site & caller & args & ls & rt & op_ls & op_rt & At & Called & Entry & Read & -> & Role).
assert(C:code caller=guest_table)by exact(path_code _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in *.
assert(Ca:code a=guest_table)by exact C.
assert(Handoff:forall operand key,has_word caller operand key ->
Qz7e.entry_call caller get[Var Local operand]account ls rt ->
has_word (set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(scalar_account_binding a get_optional optional (strlit "addr")key op_ls op_rt
Ca (proj2 read_declarations)
(scalar_account_binding caller get account operand key ls rt C (proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail & -> & ->)].
- left;exact(Handoff (strlit "sender")sender Sender Entry).
- right;apply(Handoff (strlit "recipient")recipient);[|exact Entry].
exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient).
Qed.
End Qz1ec3.

Module Qz1ec4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate.

Theorem indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start move en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
calls_here site get args ->preserves_invocation move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(quiet_call_finishes_as_return s t get args body ls rt r Code (proj2 get_declaration)Enter Run Flow)as(ret & ->).
pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(returning_account_keeps_indexed_tables input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered
(indexed_transfer_tables_same_data s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)
Sponge _ Run).
intros u v value Visit Ready Read.
destruct(transfer_optional_read_address en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge From SenderRange Read).
- exact(returning_initialized_indexed_optional input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D (reached_trans _ _ _ _ _ _ Root Visit)Releases Saved
(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Whole Read))
Ready Sponge To RecipientRange Read).
Qed.

Theorem initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start move en ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & _).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ intros addr [Older|High];[left;lia|right;exact High]. }
exact(indexed_transfer_prefix en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient
(path_mapped _ _ _ _ Map Root)Live Sender Recipient (Range _ SenderRange)(Range _ RecipientRange)
Order Buffer Before After Log Cap
(fun p args Here=>indexed_transfer_get_account_invocation input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End Qz1ec4.

Module Qz1ec5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1ec4 Qz1aa4 Qz115a Qz1159 Qz1170 Qz116a Qzf11 Qzd6b Qz1175 Qz6b0 Qzf17 Qz183 Qz9f7 Qz67b Qz162 Qz1ec2 Qzd6c Qz9fd.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Lemma indexed_account_phase {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
separated_block_account_key bs addr ->account_key_phase true s tx addr.
Proof.
intros (Layout & (Read & _) & Floor & Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
destruct Read as(hp & row & H & Slot & Ready & Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Width.
pose proof(Floor (Build_record_table 8 20 24 32)(table_address row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem initialized_transfer_optional_rows input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start move en ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached move en (function_body guestFn_get_account_optional) seen ->
exists addr,runtime_message_tables seen bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true seen tx addr /\has_word seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Root)as Code.
apply(transfer_optional_table_rows en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender
(proj1 Live)(indexed_account_phase en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(transfer_recipient_keeps_its_key en caller _ recipient Code At eq_refl Recipient)|].
pose proof(initialized_indexed_transfer_prefix input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(indexed_account_phase caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End Qz1ec5.

Module Qz1ec6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1099.
Import Qz3 Qz1eb6 Qz1 Qz1eba Qz1eb9 Qzd57 Qz797 Qz191 Qz17 Qzdfe Qz2ff Qz321 Qz945 Qz51 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz9ec Qz6b7 Qz1a2.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation getter := (strlit "get_account").
Local Abbreviation recipient_args := ([Var Local(strlit "recipient")]).

Local Example recipient_suffix_checked:
prefix_target recipient_account_site [] move=Some receiver_balance_suffix /\
recipient_account_site receiver_balance_suffix=true /\calls_here receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate.

Import Qz109a Qz1eb7 Qz1180 Qz117f Qzde9 Qz162 Qz4b Qz12c7 Qz944 Qz45b.
Import alignment.
Local Example move_writer_decls:
FLOOKUP guest_table(strlit "acct_copy")=Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)) /\
FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
evm_quiet_fn(strlit "acct_copy")=true /\evm_quiet_fn(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qzd95 Qz50.
Local Opaque guest_table.
Theorem returning_transfer_observed {F}(en t:state 64 F)(R:state 64 F->Prop) ret:
mapped en ->R en ->
(forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,heap_ptr_at u hp /\aligned 3 hp /\w2n hp<=w2n heap_limit) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,calls_here p getter args ->preserves_invocation move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check & Mark & Call).
destruct(checked_prefix_path _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s & last & Path & Found & _ & Suffix).
assert(Live:R s).
{ refine(returning_transfer_prefix en s receiver_balance_suffix R M Init Same _ _ Found (orb_true_intro _ _ (or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R M Init Same Read At)as Before.
destruct(returning_sender_store_globals en x y p outcome M (fun pre At=>Heap _ (Before pre At)) Store Site StoreRun Flow)as(pre & hp & Entry & Gl & High & Frame).
apply(Carry pre y hp _ (path_mapped _ _ _ _ M Entry) (mapped_preserved _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry) Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in *;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h & Ptr & Al & Max).
pose proof(returning_account_copy_heap_frame u y h v Mx Ptr Al Max Body)as Frame.
destruct(acct_copy_range u y h v Mx Ptr Max Body)as(_ & Span & Gl & Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n heap_limit<=w2n a)in A;lia. }
apply(Carry u y h _ Mx (mapped_preserved _ _ _ _ Body Mx) Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ destruct(quiet_call_finishes_as_return x y _ args b ls rt r (proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v (entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Rx) Body). }
assert(End:R last).
{ refine(returning_receiver_balance_frame s last R ret _ Heap Carry (path_mapped _ _ _ _ M Found) Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@memory_globals F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v (reached_trans _ _ _ _ _ _ Found At)). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Suffix)as(done & Back & Frame);rewrite Run in Back;injection Back as <-.
exact(Same last t(f_equal(@memory_globals F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End Qz1ec6.

Module Qz1ec7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Qz1ec4 Qz1ec5 Qz1ec6 Qz1176 Qz12c7 Qz1aa4 Qz1e3b Qz946 Qz9b7 Qz51 Qz50.
Import Parameters.
Theorem initialized_indexed_move_high input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call start move en ->R en ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
separated_block_account_key bs sender ->separated_block_account_key bs recipient ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
scratchStart<=w2n a ->returning_witness_read_cell move en a ->R fin /\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\ memory x a=memory en a).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ now rewrite(f_equal fst Same:memory y=memory x).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Floor & Links) & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ now rewrite(Upper a High).
- intros site args Here x body ls rt r y At (Tables & Word) Enter Run Flow;split.
+ exact(indexed_transfer_get_account_invocation input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+ pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
assert(Optional:returning_optional_account_cell_from move en a).
{ intros u last rv Seen Read.
destruct(initialized_transfer_optional_rows input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)
as(key & Ready & Phase & Addr).
exact(returning_optional_account_high move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(initialized_scoped_get_account_keeps_high input ctxt initial k move en (set_locals ls(dec_clock x)) y v a D Root Optional
(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter) High Run) Word).
- intros u last rv Seen (Ready & Word) Run.
destruct(indexed_transfer_commit_frame en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Range _ SenderRange)(Range _ RecipientRange) Order Buffer Before After Log Cap Seen Run)as(New & Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Qz1ec7.

Module Qz1ec8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzdb Qz3 Qz1 Qz17 Qz2ff Qz2ee Qz1177 Qz51 Qz19d Qz31f Qz7e Qz5.

Local Lemma loaded_message_field {F}(s:state 64 F)msg offset value:
has_word s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->
gas_cell s msg offset=panSem.Word value ->
eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(increment_eval _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold gas_cell in Cell;rewrite Cell;reflexivity.
Qed.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_addresses {F}(en caller:state 64 F)site args body ls rt ev msg from dst:
mapped en ->reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
gas_cell en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 16)%w ->gas_cell en msg 16=panSem.Word from ->
memaddrs en(msg+n2w 32)%w ->gas_cell en msg 32=panSem.Word dst ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->
let entry:=set_locals ls(dec_clock caller)in
body=function_body guestFn_move_ether /\memory_globals entry=memory_globals en /\
has_word entry(strlit "sender")from /\has_word entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(prologue_move_memory en caller site args(proj1 Map)At Called)as Same.
pose proof(prologue_move_operands en caller site args(proj1 Map)At Called)as ->.
assert(Loc:has_word caller(strlit "msg")msg).
{ exact(prologue_move_message en caller site _ msg(proj1 Map)At Called
(prologue_loads_message _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(loaded_message_field _ msg 16);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(loaded_message_field _ msg 32);[exact Loc|now rewrite Dom|unfold gas_cell;now rewrite Mem]. }
destruct Enter as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as <-|discriminate].
destruct prologue_move_decl as(amount & Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as <- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qz1ec8.

Module Qz1ec9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz440 Qz9b7 Qz3 Qz4ac Qz319 Qz2f4 Qz441 Qz316 Qz43b Qz431 Qz444 Qz43a Qz17 Qz942 Qz63 Qz43c Qz2ee Qz19d Qz7e Qz5 Qzee9 Qz117c Qz1d Qz434 Qz4b.

Open Scope N_scope.

Import Qz13bc.

Import Qz865 Qz437 Qz6b6 Qz22 Qz6c0 Qz9e3 Qz60f Qz13bb Qz1a3.

Theorem returning_prologue_witness_separate input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start prologue en ->
reached prologue en after_block_read s ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
pose proof(Qz437.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(prologue_witness_scratch_cap en s (w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(reached_account_witness_heap start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D)as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(reached_witness_high_cell input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp (proj2 Range) Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End Qz1ec9.

Module Qz1eca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd6b Qz464 Qzdb Qz3 Qz17a7 Qz17ad Qz1 Qz2f4 Qz17e Qz46 Qz17 Qz942 Qza4 Qz944 Qz2ff Qz945 Qz50 Qz51 Qz19d Qz31f Qzeaf Qz7e Qz461 Qzefd Qzd6c Qz1172 Qz5 Qz67b Qz9fd Qz9ec Qz6b7 Qz6b0 Qz162 Qz1a2 Qz889 Qz4b.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem returning_clear_storage_mark_keeps_transaction_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret off:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Hi0 & Bs & Tx & Fence & Msg & First & Block & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low & Width & End).
subst tab;unfold gas_cell.
apply(reusable_set_segment s t hp row key(n2w 1)ret Ready Hp Hi
(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(apart_as_segments _ _)Apart tx 72 Own).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem outer_table_field_at_storage_delete {F}(en s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n(block_key_address bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) ->
reached clear_storage en journal_del s ->
gas_cell s tx 32=gas_cell en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp & xs & ys & zs & Ptr & Align & Hi & Bs & Tx & Fence & Msg & First & _).
pose proof(w2n_lt hp);lia. }
destruct(clear_storage_delete_reached_caller en s (proj1 Map)Visit)
as(site & caller & At & Mark & Entry).
set(P:=fun z:state 64 F=>gas_cell z tx 32=gas_cell en tx 32).
assert(Same:forall u v,memory_globals v=memory_globals u ->P u ->P v).
{ intros u v Data Old;unfold P,gas_cell in *;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed & Check).
assert(Before:P caller).
{ refine(reached_prefix_sound delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller (proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(returning_clear_storage_mark_keeps_transaction_cell en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v (block_key_address bs)ret Code (Key z AtBody)
ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
unfold P,gas_cell;rewrite Words.
* exact Live.
* right;rewrite frame_slot_offset by lia;lia. }
change(gas_cell(state_frame s)tx 32=gas_cell en tx 32);rewrite Entry;exact Before.
Qed.
End Qz1eca.

Module Qz1ecb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz65a Qz7e Qz50 Qz51 Qz464 Qz19d Qz5 Qz3.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Definition returning_account_write_cells {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.

Theorem returning_modify_state_commit_frame {F} root(start s t:state 64 F)a ret:
code start=guest_table ->returning_account_write_cells root start a ->
reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl & StorageDecl & DestroyDecl).
assert(Leaf:returning_frame_calls root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup|injection Lookup as <- _ _|discriminate Lookup];
unfold P in *;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _ (or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _ (or_intror eq_refl)At Eval);exact Before. }
assert(Commit:returning_frame_calls root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)
u v _ At Eval Logic.I Before).
- pose proof(path_code _ _ Code _ _ At)as Cu.
pose proof(arithmetic_reader_sound 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in *;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(checked_normal_frame_control root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)
s t _ Visit Run Logic.I eq_refl).
Qed.

Import SourceSemantics Parameters.
Import Qz1d Qz437 Qz17 Qz22 Qz2ff Qz6b7 Qz6b8 Qz2b8 Qz1a2 Qz1a3.




















Local Transparent guest_table.
End Qz1ecb.

Module Qz1ecc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz464 Qzdb Qz3 Qz1e71 Qz1ea6 Qz1eca Qz1 Qz17e Qzd57 Qz17 Qza4 Qz2ff Qz50 Qz51 Qz19d Qz7e Qz65a Qzd6c Qz1a3 Qz5 Qz9ec Qz6b7 Qz1a2 Qz1ecb Qz4b.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation set_account := (function_body guestFn_set_account).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation storage_key := (function_body guestFn_sk_make).

Definition journal_binding {F}(s:state 64 F)log:Prop:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition storage_clear_tables {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
R s /\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s storage_key z ->
FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))) /\
(forall z,reached clear_storage s journal_del z ->R z /\journal_binding z log).

Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition is_jdel f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||is_jdel f.

Local Example commit_high_control:
checked_frame_control(fun _=>false)clear_callee clear_storage=true /\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_high_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Theorem returning_clear_storage_keeps_high_cell {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->storage_clear_tables s R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map (Layout & Marks & Key & Deletes) Before After Buffer High Run.
pose proof Layout as(hp & xs & ys & zs & H & Al & Hi & Bs & Tx & Fence & Msg & First & _ & Ts & _).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl & KeyDecl & DeleteDecl & _).
assert(Callees:returning_frame_calls clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
pose proof(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(returning_clear_storage_mark_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(storage_key_range u v (block_key_address bs)value Code (Key u Visit)
ltac:(pose proof(w2n_lt hp);lia)Eval)as(_ & Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with (w2n heap_limit)in High;lia].
- unfold is_jdel in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables & Log & Cap).
pose proof(outer_table_field_at_storage_delete s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(returning_clear_storage_delete_keeps_high_cell s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(checked_normal_frame_control clear_storage s P (proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)
s t _ (reached_root _ _)Run Logic.I eq_refl).
Qed.

Definition commit_layout_sites {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u /\journal_binding u log) /\
(forall u,reached commit en clear_storage u ->storage_clear_tables u R bs log).

Theorem returning_commit_keeps_high_cell_from_tables {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
let R:=fun state=>runtime_message_tables state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->commit_layout_sites en R bs log ->w2n bs+80<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n tx ->
scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros R Map (Journal & Clear) Before After Buffer High Run.
refine(returning_modify_state_commit_frame commit en en t a ret (proj1 Map) _ (reached_root _ _)Run).
intros body u v value [->| ->] Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:returning_frame_calls set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables & Log & Cap).
change(memory z a=memory u a).
rewrite(returning_commit_jset_keeps_high_cell en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(checked_normal_frame_control set_account u P (path_code _ _ (proj1 Map) _ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)
u v _ (reached_root _ _)Eval Logic.I eq_refl).
- exact(returning_clear_storage_keeps_high_cell u v bs pl rows n bo arr tx log builder msg fence
first value a (path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End Qz1ecc.

Module Qz1ecd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz9b7 Qz3 Qz4ac Qz1 Qz22 Qz1ecc Qzd57 Qz17 Qz946 Qz1b32 Qz1aa4 Qz2ff Qz60f Qz1b33 Qz2ee Qz1ec9 Qz19d Qz31f Qz7e Qzd6c Qz9ec Qz1a3 Qz5 Qz1d Qz1a2 Qz1e3b.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).

Local Abbreviation commit := (function_body guestFn_modify_state_commit).

Definition reached_transfer_table_frames {F}(en:state 64 F):Prop:=
(forall s t value,
reached move_body en commit s ->
evaluate(commit,s)=(Some(panSem.Return value),t) ->
exists bs pl rows n bo arr tx log builder msg fence first,
commit_layout_sites s
(fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first)bs log /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\w2n(block_key_address bs)+64<=w2n tx) /\
(forall s t value,
reached move_body en optional_body s ->
evaluate(optional_body,s)=(Some(panSem.Return value),t) ->
exists key bs pl rows n bo arr tx log builder msg fence first,
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
account_key_phase true s tx key /\has_word s(strlit "addr")key).

Definition reached_prologue_transfer_table_frames {F}(en:state 64 F):Prop:=
forall move,reached prologue en move_body move ->reached_transfer_table_frames move.

Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.

Theorem prologue_transfer_scopes_from_table_frames input ctxt initial k en r fin a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->
lower<=clock fin ->scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->
reached_prologue_transfer_table_frames en ->
prologue_transfer_scopes start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
destruct prologue_move_decl as(amount & Decl).
pose proof Entry as(vs & Args & Look & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in *.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit & Optional).
assert(Witness:returning_witness_read_cell move_body move a).
{ intros u v value Visit Run.
pose proof(reached_trans _ _ _ _ _ _ Within Visit)as Actual.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(returning_prologue_witness_separate input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia) Pro Actual Above Order Run). }
intros fn u v value [->| ->] Visit Run.
- refine(initialized_scoped_get_account_keeps_high input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)
as(key & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Tables & Phase & Addr).
exact(returning_optional_account_high move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Layout & Before & After & Buffer).
exact(returning_commit_keeps_high_cell_from_tables u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit) Layout Before After Buffer Above Run).
Qed.
End Qz1ecd.

Module Qz1ece.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz3 Qz1 Qz2f4 Qz7f Qz1c1 Qz431 Qz942 Qz63 Qz1b33 Qz2ee Qz19d Qz31f Qz7e Qz5f2 Qz5.

Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
eval(prologue_entry en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=prologue_entry en msg).
pose proof(increment_eval s (strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(read_stored_scalar s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s (panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))
with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0) then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.

Theorem zero_transfer_excludes_move_ether {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->gas_cell en msg 136=Word(n2w 0) ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>
is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;
rewrite Off in Tested;injection Tested as <-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach move_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Qz1ece.

Module Qz1ecf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzdb Qz3 Qz2cb Qze5 Qz7f Qz1b89 Qz60f Qz2ee Qz1c48 Qz1ecd Qz19d Qz7e Qz50 Qz322 Qz350 Qz5 Qz1d Qz13b2 Qz949 Qz468 Qz1ece.

Open Scope N_scope.

Import Qz1b29 Qz1b28 Qz463 Qz4b5 Qz38f Qz4ab Qz13ae Qz13af Qz6de Qz1b2a Qze59 Qz4c6 Qz17 Qz22 Qz2ff Qz31f Qz13b7.

Import Qzd8b Qzecc Qz1c9e.
Import Qz1b33 Qz4ac.




Definition transfer_above_cursor {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->transfer_call_frame en a.
End Qz1ecf.

Module Qz1ed0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz50 Qz12b5 Qz1177 Qzdf8.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.






Import Qz1ecd Qz1ecf Qz1c8b Qz463 Qz350 Qz1b2a Qz13b7 Qz468.
End Qz1ed0.

Module Qz1ed1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e65 Qz1e66 Qz1db0 Qz99a Qz99b Qz46b Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz31f Qz9ec Qz437 Qz22 Qzd6c Qz4b Qz1181 Qzdfe Qz1502 Qz17ad Qz1ead Qz320 Qz1179 Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1e66 Qz1db0 Qzced Qzd06 Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz9ec Qz6b7 Qzd59 Qz437 Qz22 Qzd6c Qz4b Qz2ee Qz1ed0 Qz1181 Qz1ebf Qz1502 Qzdfe Qz9ed.
Import Qz1ea4 Qz1dc2 Qz17a7 Qz1628 Qz1dbc Qz1a2 Qz6c4 Qz1db1 Qz1dbd Qzf0b Qzd57 Qz889 Qz6b0 Qz1629 Qz183 Qzdb Qz109f Qzd6b Qzd63.
Definition registered_destroy_entry {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End Qz1ed1.

Module Qz1ed2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbd Qz1dbc Qz1db2 Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz12c7 Qzfcc SiteEm Qz100d Qz1247 Qz7e Qz31f Qz19d Qz1d Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dbe Qz1dc1 Qz1628 Qz1629 Qz320 Qz2f4 Qz1a2 Qz109f Qz1a3.

Import Qz1ea4 Qz1ed1 Qz1dc3 Qz7f Qz1da4 Qz1250 Qz101c Qz16e9 Qzd6c Qzd6b Qzf0b Qz1e66.
Definition destruction_mark_setter(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24)
|_=>false end
|_=>false end.
Example destruction_mark_scope:
forallb(fun p=>negb(destruction_mark_setter p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(destruction_mark_setter p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1ed2.

Module Qz1ed3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e65 Qz1db0 Qzced Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz31f Qz9ec Qz6b7 Qz5db Qz5d9 Qz1ba7 Qz1ba8 Qzd57 Qzd59 Qz437 Qz22 Qzd6c Qz4b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz6c4 Qz1e66.
Example delegation_requires_initialized_tables:
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark
ProofBatch0086.Qz1db0.before_journal_name deleg_body=false.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_storage_key input ctxt s0 k en p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->reached deleg_body en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qz1ed3.

Module Qz1ed4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz10c6 Qz101c Qz100e Qz159 Qz2ff Qzcfd Qz51 Qz464 Qz7e Qz19d Qz5 Qz3 Qz100d Qz1247 Qz1017 Qzcfe Qz17e Qz1a2 Qz993 Qz1425 Qz1a3 Qz17 Qza4 Qz162 Qz3c Qz63 Qz6af.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz1250 Qz1e64 Qz9fd Qz992 Qz1da4 Qz31f Qze6e Qzf0b Qzd78 Qz162 Qz16e9 Qzd6c Qz889 Qzd66 Qz9b8 Qz29d Qzefd Qz46 Qz67b Qz7f Qzdb Qz183 Qz2ff Qz6b0 Qz1 Qz4b Qzd6a Qzde9 Qzc30 Qz18ea Qzd62 Qzd68.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem code_mark_ready {F}(s u:state 64 F) q args buf bs tx msg fence first owns bytes b ls rt:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->
lreach getcode s q u ->calls_here q(strlit "htab_set")args ->
Qz7e.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,set_ready(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(code_mark_prefix s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia) At Here)as(-> & K & G & D & B & Write).
destruct Here as(_ & <-).
destruct Tables as(hp & os & fs & ws & H & Al & Cap & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base & Width & Wide & Live) & Away).
assert(SlotU:leaf_table_slot u tx 40(table_address target)).
{ destruct Slot as(Dom & Cell);split;[now rewrite D|]. unfold gas_cell;rewrite Write;[exact Cell|right;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
destruct(checked_scalar_call_argument u _ _ b ls rt _ _ _ 0%nat(strlit "t")(record_table_load(strlit "ts")40)
(proj1 Mu) Enter hs_lookup eq_refl eq_refl)as(tab & _ & Rd & Tab).
rewrite(record_table_loaded u (strlit "ts") tx 40 _ ltac:(rewrite G;exact Ts) SlotU)in Rd;injection Rd as <-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(heap_ptr_at u hp);unfold heap_ptr_at;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s _ hp hp _ _ _ (table_lanes target) _ Live (N.le_refl _) Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold contained_word in Cell;unfold segment_apart in Away;lia.
Qed.
End Qz1ed4.

Module Qz1ed5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e65 Qz1db0 Qzced Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz31f Qz9ec Qz6b7 Qz5db Qz5d9 Qz1ba7 Qz1ba8 Qzd57 Qzd59 Qz437 Qz22 Qzd6c Qz4b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz6c4 Qz1e66.
Import Qz1ed3 Qz1e6a Qz1ed4 Qz2ff Qz16e9 Qz7f Qzf0b Qz1db1 Qz100d.
Definition code_mark_registration {F}(en:state 64 F):=forall u,reached deleg_body en(function_body guestFn_get_code)u ->
exists bs tx msg fence first owns bytes,runtime_tables_owning u bs tx msg fence first owns /\
owns(block_key_address bs)bytes /\52<=bytes.

Theorem registered_code_mark input ctxt s0 k en site s key value b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->code_mark_registration en ->reached deleg_body en site s ->
calls_here site(strlit "htab_set")[gas_load(strlit "ts")40;key;value] ->
Qz7e.entry_call s(strlit "htab_set")[gas_load(strlit "ts")40;key;value]b ls rt ->
exists hp row,set_ready(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:code_operand site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(delegated_code_site code_operand en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)
as(u & Prior & Path).
destruct(Rows u Prior)as(bs & tx & msg & fence & first & owns & len & Tables & O & Fit).
pose proof Tables as(hp & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & Bs & Ts & _).
destruct(delegation_storage_key input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk & End).
exact(code_mark_ready u s site _ (block_key_address bs) bs tx msg fence first owns len b ls rt (path_mapped _ _ _ _ Me Prior)
Tables O Fit Sk ltac:(lia) Path Here Enter).
Qed.
End Qz1ed5.

Module Qz1ed6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e9a Qz1def Qz1e98 Qz1dcc Qz1dcb Qz1ea3 Qz1dc6 Qz1dae Qz1ed2 Qz7f Qz1ed1 Qz1ea4 Qz1e66 Qz1dbf Qz1dc3 Qz1dc2 Qz1dbe Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz7e Qz31f Qz19d Qz1d Qzf0b Qzd57 Qz17 Qz3 Qz5 Qz1a3 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ed5.
Definition external_setter_rows {F}(en:state 64 F)(needs_row:exp 64->Prop):=
forall site s x key value b ls rt,reached deleg_body en site s ->
calls_here site(strlit "htab_set")[x;key;value] ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz7e.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->pair_setter site=false ->x<>gas_load(strlit "ts")24 ->x<>gas_load(strlit "ev")168 ->needs_row x ->setter_row_input s(set_locals ls(dec_clock s))x.

Definition authorization_source_rows {F}(en:state 64 F):=
(forall u,reached deleg_body en (journal_root false)u ->
exists bs tx msg fence first owns log,runtime_tables_owning u bs tx msg fence first owns /\
owns log journal_bytes /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached deleg_body en(function_body guestFn_destroy_storage)writer ->registered_destroy_entry writer) /\
warm_registration en /\physical_writer_inputs en /\
(external_setter_rows en (fun _=>True) \/
code_mark_registration en /\external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40)).

Import SourceSemantics Parameters.
Import Qz5eb Qz437 Qz22 Qz97e Qz975 Qz5f.
End Qz1ed6.

Module Qz1ed7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e9a Qz1def Qz1e98 Qz1dcc Qz1dcb Qz1ea3 Qz1dc6 Qz1dae Qz1ed2 Qz7f Qz1ed1 Qz1ea4 Qz1e66 Qz1dbf Qz1dc3 Qz1dc2 Qz1dbe Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz7e Qz31f Qz19d Qz1d Qzf0b Qzd57 Qz17 Qz3 Qz5 Qz1a3 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1ed5.
Import Qz1e62 Qz1ed6 Qz1dc0 Qz1793 Qz162 Qz31f Qz100d Qz1247 Qz1250 Qz101c.

Definition account_mark_registration {F}(en:state 64 F):=forall g u,In g account_mark_names ->reached deleg_body en(bodyof g)u ->
exists bs tx msg fence first owns,runtime_tables_owning u bs tx msg fence first owns.

Theorem account_entries_supply_rows {F}(en:state 64 F):
code en=guest_table ->account_mark_registration en ->external_setter_rows en (fun x=>x<>gas_load(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(remaining_setter_argument en s site _ C V Here Fw S R)as(y & k & v & [= <- <- <-] & Cases).
assert(Handles:x=gas_load(strlit "bs")72 \/x=gas_load(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;
destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(account_mark_entry en s site C V Mark)as(g & Member & At).
destruct(Rows g s Member At)as(bs & tx & msg & fence & first & owns & Tables).
pose proof Tables as(hp & os & fs & ws & H & A & Cap & _).
assert(T:runtime_tables_owning (set_locals ls(dec_clock s)) bs tx msg fence first owns).
{ apply(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End Qz1ed7.

Module Qz1ed8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz99b Qz1da8 Qz1dac Qz1e62 Qz1e5f Qz6c4 Qz17f5 Qz46b Qz2f4 Qz19d Qz7e Qz5 Qz3 Qz1247 Qz100d.

Import Qz1e63 Qz1def Qz1dec.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>warm_operand a|_=>false end.
Example warm_gate_checks:
forallb(cut_entry authorization_gate warm_body_mark prefix_name)(functions guestAst)=true /\
before_cut authorization_gate warm_body_mark prefix_name deleg_body=true /\
before_cut authorization_gate warm_body_mark prefix_name(function_body guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_warm_after_gate {F}(en e:state 64 F):
code en=guest_table ->reached deleg_body en(function_body guestFn_warm_address)e ->
exists gate,lreach deleg_body en after_set_for gate /\reached after_set_for gate(function_body guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad At)as(q & gate & On & Pre & Post).
destruct reader_gate_checks as(_ & _ & _ & _ & Lex & Unique).
pose proof(marked_delegation_lexical authorization_gate en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter authorization_gate(subs deleg_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qz1ed8.

Module Qz1ed9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e63 Qz1e9c Qz1e99 Qz1e61 Qz1e44 Qz1ed7 Qz1ed5 Qz1dac Qz6c4 Qz1e62 Qz1e5f Qz1e9b Qzd6b Qzdf9 Qzd62 Qzf0b Qz1d Qz19d Qz7e Qz100d Qz1247 Qz3 Qz5 Qz1 Qz101c Qz9ec Qz31f.
Open Scope N_scope.

Import Qz12c7 Qz4b Qz2a3 Qzdb Qz1ed8 Qz1def Qze89 Qzefa Qz1dc2 Qz1627 Qzd6b Qz9fd Qzd78 Qzd68 Qzc30 Qz183 Qzd66 Qz1853 Qz67b Qz162 Qzc2d Qz1d91 Qz1d90 Qz175c Qzd6c Qzd8a Qz6b0 Qz31f Qz1a3 Qz17 Qzd60.

Lemma catalog_warm_row {F}(e:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning e bs tx msg fence first owns ->message_warm_handle e child msg ->
exists hp row,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\active_child e child /\gas_cell e child 168=Word(table_address row) /\
reusable_instance_ready e hp row /\apart_from owns row.
Proof.
intros Cat(tab & Ev & Slot & Cell).
pose proof Cat as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre & item & post & Eq & ((Dom & Field) & _)).
change(gas_cell e msg 152=Word(table_address item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:runtime_catalog_slot e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(catalog_slot_row e bs tx msg fence first owns tab Cat Member)as(hp & row & H & Max & <- & Ready & Apart).
exists hp,row;auto 8.
Qed.
End Qz1ed9.

Module Qz1eda.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d.
Import Qz13e7 Qz14e8 Qz14e7 Qz1550 Qz14e9.
Import Qz3 Qzd5c Qzd57 Qzdd9 Qz17 Qz2ff Qzf17 Qz50 Qzddf Qz5.

Import Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz14be Qz6b0 Qz6af Qz889 Qzc30 Qzd66 Qz162 Qz39b Qz67b Qz183 Qz15c Qzdb Qz1 Qz4b Qz1428 Qz1430 Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967 Qz11fa.
Import Qz1758 Qz6b1.
Import Qz7f Qz46 Qzc2d.
Import Qz18b4 Qz18cc.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d Qz2f5 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz7e Qz9f7 Qz63 Qz1e42.
Import Qz1a0e Qz19b8.
Import Qz6b3 Qz6b5 Qzefa Qzdea Qz1a0c.

Import Qzd60 Qz9fd.
Import Qz9fa Qzd6c Qzd77.
Import Qz1e5d Qz1e5c Qz1e46 Qz1e50 Qzf0b Qzd6b Qz1e44 Qze1d Qz19b6 Qz18b7 Qz1444.
Import Qz1e61 Qz1ed9 Qze89.
Open Scope N_scope.

Lemma warm_heap_unique {F}(s:state 64 F)(a b:word 64):heap_ptr_at s a ->heap_ptr_at s b ->a=b.
Proof. unfold heap_ptr_at;intros A B;rewrite A in B;injection B as E;exact E. Qed.





(* Layout and scan across one warm_address call: built at the inner setter exit z over X plus the moved row, then moved to t. *)
End Qz1eda.

Module Qz1edb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz19d.
Import Qz13e7 Qz14e8 Qz1550 Qz14e9.
Import Qzd6b Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qzd6c Qzf0b Qz889 Qzc30 Qzd66 Qz9fa Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967 Qz11fa.
Import Qz1758 Qz6b1.
Import Qzc2d.
Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz9f7.
Import Qz1e5c Qz1a0e.
Import Qz6b3 Qz6b5 Qzefa Qz1a0c.

Import Qzd60 Qz9fd.
Import Qz5 Qz3 Qz1 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qza4 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz7e Qz684 Qz50.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz1e5d Qz14e7 Qz1e42 Qz1444 Qzdea.
Open Scope N_scope.

(* The temporary band region over X: X pieces above lo below the old heap pointer, and single words inside X pieces. *)
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=
lo<=w2n b /\w2n b+n<=w2n hp /\(X b n \/(n=8 /\exists p k,X p k /\contained_word p k b)).

Lemma band_region_wide X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_ & _ & [Xb|(-> & _)])W;[exact Xb|lia]. Qed.

(* Directory pieces are at least 24 bytes: a band read cover projects back to X. *)
Lemma read_covered_scan_project {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(band_region_wide X lo hp b len(DirCover b len P)).
exact(proj1(proj2(directory_piece_bounds t h0 dir parts records zones Dir b len P))).
Qed.

(* A lookup cell covered by a band word lies in the X piece containing that word. *)
Lemma covers_lookup_project {F}(t:state 64 F)bs tx msg owns X lo hp:
covers_runtime_lookup t bs tx msg owns(band_region X lo hp) ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b & len & (_ & _ & [Xb|(-> & p & k & Xp & Cp)]) & Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold contained_word in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.

(* Index segments are at least 24 bytes: a band index cover projects back to X. *)
Lemma index_cover_project {F}(t:state 64 F)top X lo hp:
named_builder_index_covered t top(band_region X lo hp) ->named_builder_index_covered t top X.
Proof.
intros C ix N R b len S;apply(band_region_wide X lo hp b len(C ix N R b len S)).
destruct(fresh_instance_is_reusable t top ix R)as(Bi & Wi & Si & Ri).
exact(proj1(proj2(reusable_table_contents_segments t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End Qz1edb.

Module Qz1edc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18a6 Qz175c Qz18aa Qz1753 Qzf0b Qz17 Qz1d Qz1a3 Qz50 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz156a Qz29d Qz9ec Qzd06 Qz148f Qz65a Qz5f7 Qzd56 Qz9dc Qz7f Qzdfe Qz22.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz183 Qzdfd Qzd62 Qzd6b Qzd6c Qzdea Qz145f Qz973 Qz972 Qz18ab Qzefd Qz67b Qz9fd Qz889 Qzc30 Qzc2d Qzefa Qz162 Qzdb Qz9f7 Qz46 Qz6b0 Qz1 Qzd68 Qzdee Qzd66 Qz6af Qz39b.
Import lemmas.
Import Qz19f5 Qz1513 Qz14ef Qz6b8 Qz175d Qz14eb.
Import Qz18ea Qz1516 Qzdf9 Qzd63 Qzd64 Qz66d Qzd6a Qzd62 Qz46 Qz993.
Import alignment.
Import Qzefd Qzd78 Qz657 Qz67d Qz13de Qz1513.
Import SourceSemantics Parameters.
Import Qz183 Qz4b Qz17c Qz2f5 Qz1427.
Import Qz19f6 Qz19f7 Qz19f9 Qz19fa Qz19f8 Qz19b6 Qz19e2 Qz164f Qz164e Qz164a Qz14f3.
Import Qz19fb.
Import Qz843 Qz1655 Qz13e7 Qz13e5 Qz67e.
Lemma reusable_segment_above_address {F}(s:state 64 F)hp r b n:
reusable_instance_ready s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & z & live & slots & Lay & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem code_lookup_preserves_slab_storage_index {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
(forall b n,instance_segments ix b n ->w2n dir<=w2n b /\ w2n b+n<=w2n buf) ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->
w2n buf<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address ix)) /\ instance_ready t top ix /\
forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros owns M Sk (Runtime & h & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Rest) P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
set(spec:=Build_record_table 40 52 56 8).
destruct(row_binding_member s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart(block_key_address bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply Qzdf9.active_key_region) S);unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx _ q rv M P A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as((top & Hp & Al & Grow) & _ & Keep).
assert(Addr:load_table(memory s)tx 40=table_address q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(table_address q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,instance_segments ix b n ->contained_word b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b n S)as(Lo & Size & End).
destruct(Span b n S)as(Left & Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(reusable_segment_above_address s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(body,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- destruct Ready as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live (proj1 Grow) Width eq_refl (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Words).
Qed.
End Qz1edc.

Module Qz1edd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz19d.
Import Qz13e7 Qz14e8 Qz1550.
Import Qzd6b Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qzd6c Qzf0b Qz889 Qzc30 Qzd66 Qz9fa Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967 Qz11fa.
Import Qz1758 Qz6b1.
Import Qzc2d.
Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz9f7.
Import Qz1e5c Qz1a0e.
Import Qz6b3 Qz6b5 Qz1a0c.

Import Qzd60 Qz9fd.
Import Qz5 Qz3 Qz1 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qza4 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz7e Qz684 Qz50.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444 Qzdea.
Import Qz1edb Qz1e5d Qz1eda Qz14e9 Qz1edc Qzefa.
Open Scope N_scope.

(* registered_scan_index_owned_frame for a write band: only cells in [lo, old hp) need to be kept, given that every lookup cell,
   directory read piece and builder-index segment lies above lo. *)
Theorem registered_scan_band_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
index_message_separation s msg ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->named_builder_index_covered s hp X ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->
lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\index_message_separation t msg /\
covers_runtime_lookup t bs tx msg owns X /\named_builder_index_covered t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->lo<=w2n b).
{ pose proof RC as(_ & h0 & parts & records & zones & old & fresh & index & H0 & _ & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(reusable_address_unique s hp hp index ix(fresh_instance_is_reusable s hp index Ready)(fresh_instance_is_reusable s hp ix R)Ea)as Ei;subst ix.
pose proof(reusable_segment_above_address s hp index b len(fresh_instance_is_reusable s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & Bl & Tl & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
pose proof(warm_heap_unique s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(catalog_read_piece_floor s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len P))). }
assert(CovY:covers_runtime_lookup s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(warm_heap_unique s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b & len & Xb & Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La & Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold contained_word;lia. }
assert(IxY:named_builder_index_covered s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(fresh_instance_is_reusable s hp ix R)as(Bi & Wi & Si & Ri).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a(Lb & Hb & _)Ca;unfold contained_word in Ca;apply Band;lia. }
destruct(registered_scan_index_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt & Ixt & Covt & IxCt).
split;[exact(read_covered_scan_project t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(covers_lookup_project t bs tx msg owns X lo hp Covt).
- exact(index_cover_project t top X lo hp IxCt).
Qed.
End Qz1edd.

Module Qz1ede.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz19d.
Import Qz13e7 Qz14e8 Qz1550.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz9fa Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz1758 Qz6b1.
Import Qzc2d.
Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161.
Import Qz1e5c Qz1a0e.
Import Qzefa Qz1a0c.


Import Qz5 Qz3 Qz1 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz17 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz7e Qz684 Qz50.
Import Qz63c Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qz67b Qz9fd Qzd6c Qz6b0 Qz162 Qz9f7 Qzd60 Qzd66 Qz889 Qz4b.
Import Qz1edd Qz1915 Qz11fa Qzdea Qz1eda Qzf0b.
Open Scope N_scope.

(* Every lookup cell lies in [bs, hp): the records by the table layout, row segments by apartness from the owned withdrawal prefix. *)
Lemma lookup_cells_above_block {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h & os & fs & ws & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & _).
pose proof(warm_heap_unique s h hp Ptr H)as E;subst h.
unfold lookup_layout_cell in At;destruct At as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
destruct(proj1 G r I)as(R & Ap).
pose proof(table_segment_above_prefix s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si b len Seg)as(_ & _ & Hb).
lia.
Qed.
End Qz1ede.

Module Qz1edf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Import Qz481 Qz482 Qz483.
Import Qz16a0.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz31f Qzdd6 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz45.

Import Qz401 Qz3fc Qz3fa.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz3a5 Qz16f2 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz1626 Qz161c Qz161a Qz1621 Qz161f.
Import Qz16f0.


Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qze58.
Import Qz171d.
Import Qz1718 Qz1617.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171e.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.

Import Qzde9.

Import Qz15f0 Qzf0a Qz843 Qze5.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qz14f4 Qz1443 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d Qz183 Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qz14be Qz1550 Qz14e9.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.
Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz1967.

Import Qz19b8 Qz19b6.
Import Qz1918 Qz482 Qz481 Qz45b.
Open Scope N_scope.

Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(function_body guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma warm_avoids_error {F}:@avoids_evm_error F(function_body guestFn_warm_address).
Proof. exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 11)_ warm_cannot_raise_evm). Qed.
(* A finished warm_address call returns normally. *)
Lemma warm_finish_returns {F}(s t:state 64 F)o:code s=guest_table ->
evaluate(function_body guestFn_warm_address,s)=(o,t) ->finish_or_error o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with
|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity
|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(warm_avoids_error s t x C E)
end.
Qed.
End Qz1edf.

Module Qz1ee0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qz14e3 Qzd5f Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d.
Import Qz13e7 Qz14e8 Qz14e7 Qz1550 Qz14e9.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qz50 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz14be Qz6b0 Qz6af Qz889 Qzc30 Qz162 Qz39b Qz183 Qz15c Qz4b Qz1428 Qz1430 Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qz1967 Qz11fa.
Import Qz1758 Qz6b1.
Import Qzc2d.
Import Qz18b4 Qz18cc.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz100d Qz1dc8 Qz974 Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz1a62 Qz1d Qz2f5 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz7e Qz1e42.
Import Qz1a0e Qz19b8.
Import Qz6b5 Qzefa Qzdea Qz1a0c.

Import Qzd60 Qz9fd.
Import Qz9fa Qzd77.
Import Qz1e5d Qz1e46 Qzf0b Qz1e44 Qze1d Qz19b6 Qz18b7 Qz1444.

Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import Qz35 Qz36.
Import Qz1edf Qz1e50 Qz1e47 Qz46 Qz1e61 Qz1ed9 Qze89 Qz45b.
Import Qze90 Qzd6b.
Import Qz9f7 Qz66e Qz9fc Qz66d.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qzefc Qze5.
Import Qz1eda Qz1e5c Qzd6c Qzf0a Qz1ad2 Qz843.
Open Scope N_scope.

Lemma warm_msg_first_row_bytes {F}(s:state 64 F)(msg:word 64) wl:
List.Forall2(represents_block_row s msg)Qzd6b.message_access_rows wl ->
exists w1,List.In w1 wl /\gas_cell s msg 152=Word(table_address w1) /\table_bytes w1=20.
Proof.
intros W;unfold Qzd6b.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.

(* The warm slot child+168 holds a word: warm_address loads it as htab_set's table argument. *)
Lemma warm_slot_word {F}(s t:state 64 F)(child:word 64)ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,gas_cell s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & _ & Etab & _).
exists tab;exact(load_glob_w s _ child 168 tab Ev Etab).
Qed.

(* The actual warm row at a warm_address call inside the preparation links. *)
Lemma warm_row_at_call {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->
exists r,gas_cell s msg 152=Word(table_address r) /\gas_cell s child 168=Word(table_address r) /\table_bytes r<=24 /\
forall hp,heap_ptr_at s hp ->truncate_row s hp r.
Proof.
intros M Ev Run(RM & (L168 & _) & W152 & _).
destruct(warm_slot_word s t child ret M Ev Run)as(tab & Wt).
destruct W152 as(h1 & r & G152 & Tr1).
assert(Et:tab=table_address r).
{ unfold load_table in L168;unfold gas_cell in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0 & old & fresh & warm & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & G & _ & _).
destruct(warm_msg_first_row_bytes s msg warm Wl)as(w1 & Iw & Ew1 & Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:table_address w1=table_address r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(reusable_address_unique s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(warm_heap_unique s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End Qz1ee0.

Module Qz1ee1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qz14e3 Qzd5f Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d.
Import Qz13e7 Qz14e8 Qz14e7 Qz1550 Qz14e9.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qz50 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz14be Qz6b0 Qz6af Qz889 Qzc30 Qz162 Qz39b Qz183 Qz15c Qz4b Qz1428 Qz1430 Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qz1967 Qz11fa.
Import Qz1758 Qz6b1.
Import Qzc2d.
Import Qz18b4 Qz18cc.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz100d Qz1dc8 Qz974 Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz1a62 Qz1d Qz2f5 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz7e Qz1e42.
Import Qz1a0e Qz19b8.
Import Qz6b5 Qzefa Qzdea Qz1a0c.

Import Qzd60 Qz9fd.
Import Qz9fa Qzd77.
Import Qz1e5d Qz1e46 Qzf0b Qz1e44 Qze1d Qz19b6 Qz18b7 Qz1444.

Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import Qz35 Qz36.
Import Qz1e50 Qz1e47 Qz46 Qz1e61 Qz1ed9 Qze89 Qz45b.
Import Qze90 Qzd6b.
Import Qz9f7 Qz66e Qz9fc Qz66d.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qzefc Qze5.
Import Qz1eda Qz1e5c Qzd6c Qzf0a Qz1ad2 Qz843.
Import Qz1ee0 Qz1edf.
Open Scope N_scope.

(* The key argument of warm_address is a word local. *)
Lemma warm_key_word {F}(s t:state 64 F)ret:
mapped s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,has_word s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & _).
exists kw;cbn[eval lookup_kvar]in Ek;unfold has_word;exact Ek.
Qed.

(* joint_warm_case with the warm row and slot produced from prep_links and the call itself. *)
End Qz1ee1.

Module Qz1ee2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.
Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz5ea Qz1e0e Qz1e11 Qz1df1 Qz1e05 Qz1e06 Qz1e07 Qz1e08 Qz1e0a Qz45b Qz117c Qz436 Qz435 Qz78e Qz5dc Qz5e2 Qz5d9 Qz5dd Qz40a Qzee6 Qz1c93.
Import Qz1e0c.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import Qz1d Qz7e Qz2f4 Qz431 Qz19d Qz5 Qz3 Qz4b Qz63 Qz8c Qz1 Qz2ff Qz1ad Qz3ac Qz1a2 Qz2f9 Qz3ff Qz7 Qz4bf Qz1804.
Import alignment.
Import Qz10f1 Qz4be Qz16d2.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz46b Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812.
Import Qz180b Qz180c.
Import Qz1e0f Qz1e10 Qz1813 Qz16d7 Qz16d0 Qz180e Qz5ea Qz5eb Qz5f7 Qz16c7 Qz3ff Qzee6 Qz1250 Qz1918 Qz484 Qz482.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz1247 Qz1 Qzdb.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Import Qz466 Qz1233 Qz195d Qz51 Qz45b Qz45f Qz1e03 Qz1e04 Qz1df0 Qz1df1 Qz93f Qz2b8.
Import Qz1e12 Qz1e11 Qz1e05 Qz1e06.
Open Scope N_scope.

(* One older cell kept across recovery_body, for any floor above the sponge frontier and the workspace. *)
Theorem recovery_cell_frame {F}(start en:state 64 F) cell ws:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached recovery_body en p z ->FLOOKUP(globals z)workspace_key=Some(ValWord ws)) ->
forall out t,evaluate(recovery_body,en)=(out,t) ->launch_flow out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(path_code _ _(proj1 M)_ _ Full)as C.
eapply(recovery_older_cells start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(recovery_header_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(recovery_bytes_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(recovery_nonce_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(recovery_scalar_older_word en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold recovery_pending in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(recovery_curve_older_word start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End Qz1ee2.

Module Qz1ee3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzd6c Qzd6b Qzf0a Qz843 Qz67b Qzf0b Qz9fd Qz889 Qz6b0 Qzdb Qz9f7 Qzdea Qzd64 Qzd63 Qzd68.
Open Scope N_scope.
Theorem linked_warm_tables_above_block {F}(s:state 64 F)bs tx msg fence first owns child:
runtime_tables_owning s bs tx msg fence first owns ->owns (n2w 88)(w2n bs+80-88) ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds) Low (Ac & St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with reusable_instance_group _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(table_address r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base & _) & Apart).
specialize(Apart _ _ _ _ Low (or_introl(conj eq_refl eq_refl))).
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off [->| ->];[rewrite Ac|rewrite St];unfold load_table;unfold gas_cell in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];
apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary runtime_warm_tables_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(load_table(memory s)child off).
Proof.
intros Tables Links;apply(linked_warm_tables_above_block s bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End Qz1ee3.

Module Qz1ee4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.
Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18b4 Qzf0b Qz18be Qz1599 Qz67b Qz4c6 Qz4c8 Qz4c9 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz1853 Qz13e7 Qz390 Qz2a5 Qz162 Qzc2d Qzc30 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz18c4 Qz18c7 Qz18c9.
Import Qza4 Qz18bb Qzd68.
Import Base.
Import words.
Import Qze6 Qz3e.
Import Qz191 Qz2ff Qz1c92.
Import Qz3a6 Qz31f Qz2f5 ProtectedGlobal Qz3a5 Qz248 Qz464 Qz52 Qz1d Qz4b Qz63 Qz82e Qz1ad Qz1 Qzd95 Qz50 Qz17 Qz22 Qz19d.
Import Qz5 Qz3 Qz1a2 Qz2a5 Qz3ac Qz1014 Qz684 Qz2a0 Qz162 Qz46 Qz1a3 Qz7e Qz2f9.
Import alignment.
Import Qz18ca Qz1c93.
Open Scope N_scope.

Example recovery_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 8)recovery_body)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

(* recover_authority keeps the block, transaction, account-list and builder-index globals. *)
Lemma recovery_names_kept {F}(e t:state 64 F)o:
code e=guest_table ->evaluate(recovery_body,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 8)recovery_body Check e t o C Run).
Qed.

Import Qz6b3 Qz6b5.
Import Qzd63 Qz6af Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64.
Import Qzd67 Qzc30 Qzd6a.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import panSem.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import Qz5 Qz3 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qz9fd Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz17c2.
Import Qz15f0 Qze55.
Import Qzd63.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715 Qzd6c.
Import Qz1733 Qz177d Qz177c Qz67b Qz9fd Qz162 Qz11fa Qzdea Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz19d.
Import Qz13e7 Qz14e8 Qz1550.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.
Import Qzc2d.
Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161.
Import Qz1e5c Qz1a0e.
Import Qz1a0c.


Import Qz5 Qz3 Qz1 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz17 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz7e Qz684 Qz50.
Import Qz63c Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qz67b Qz9fd Qzd6c Qz162 Qz9f7 Qzd60 Qzd66 Qz889 Qz4b.
Import Qz1edd Qz11fa Qzdea Qzf0b.
Import Qzefa Qz6b0 Qz9fa.
Import Qz1e47 Qz1ede Qz1758 Qz1915 Qz1ad2 Qze1d Qz1eda.

(* The message runtime tables across a call that keeps only [bs, old hp). *)
Lemma runtime_message_band {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(runtime_tables_owning s bs tx msg fence first(message_table_regions bs pl rows n bo arr tx log builder fence first))in RM.
change(runtime_tables_owning t bs tx msg fence first(message_table_regions bs pl rows n bo arr tx log builder fence first)).
destruct(runtime_group_snapshot s bs tx msg fence first hp _ RM H)as(old & fresh & warm & Bl & Tl & Wl & G & Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(lookup_cells_above_block s bs tx msg fence first hp _ old fresh warm RM
(message_prefix_region bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo & Hi).
exact(Band a Lo Hi).
Qed.

(* Both warm links across a call that keeps only [bs, old hp). *)
Lemma warm_links_band_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
warm_link_at t msg 152 /\warm_link_at t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,gas_cell s msg off=Word(table_address r) ->(off=152 \/off=160) ->
warm_link_at s msg off ->warm_link_at t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(warm_link_instance s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold gas_cell in *;rewrite Keep;[exact Sr| |];rewrite frame_slot_offset by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(truncate_row_segments s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(row_segments_below s hp r b0 len T Seg)as Hb.
pose proof(table_segment_above_prefix s hp r bs b0 len Ready Seg
(Ap _ _ b0 len(message_prefix_region bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End Qz1ee4.

Module Qz1ee5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz162 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qze1d Qz9fd Qz67b Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz46 Qz17c2.
Import Qz15f0 Qze58 Qze55.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qz6af Qz9ec.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import words.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd46.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz19d.
Import Qz13e7 Qz14e8 Qz1550.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz9fa Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz1758 Qz6b1.

Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz45b Qz2a5 Qz12 Qz2b8 Qz1a62 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d.
Import Qz1e5c Qz1a0e.
Import Qzefa Qz1a0c.


Import Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz14f Qz8c Qz3c.
Import Qz10a5.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz7f.
Import Qzfe4.
Import Qz63c Qz15f.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzd6c Qzd66.
Import Qz1915 Qz11fa Qzdea Qz1eda Qzf0b.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz52c Qz162 Qz4b Qz50 Qz1 Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz5ce Qz64b Qz649 Qz5c4.
Import Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz2f5 Qz974.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import Qz17c Qz161 Qz67d Qz186 Qz183.
Import Qz9f7.
Import Qz9fc.
Import Qz9f2 Qz6b0 Qz681.
Import Qz9fd.
Import Qz1ede Qz1edd Qz1e44 Qzd60 Qzc2d Qz1d91.
Open Scope N_scope.

(* The authorization layout across a call that keeps only the band [lo, old hp). *)
Theorem authorization_layout_band_frame {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->
index_message_separation s msg ->mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\
index_message_separation t msg.
Proof.
intros(h & a0 & b0 & X & H0 & A0 & Cap0 & Gr & Bound & Prefix & Cover & Dir & Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(warm_heap_unique s h hp H0 H)as E;subst h.
destruct(registered_scan_band_frame s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo
M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt & Ixt & Covt & IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(group_data_frame s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(instance_span s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb & Hb).
assert(Ra:w2n written<=w2n(table_address r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold contained_word in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L & Sz & En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End Qz1ee5.

Module Qz1ee6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz29d Qz2f5 Qz2f4 Qz46b Qz5da Qz99a Qz99b Qz17 Qz19d Qz7e Qz1a3 Qz1d Qz6b7 Qz634 Qz9e2 Qz162.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qz1e0c Qz1da5 Qz1da6 Qz1e44 Qz1e61 Qz1e60 Qz1d91 Qz1d90 Qz1dac Qz1853 Qz1de8 Qz6c4 Qz1e66 Qzdf9 Qzf0b Qzd57 Qzd59 Qz9ec Qz320 Qzced Qz1db0 Qz100d Qzdfe Qzd6b Qz67b Qz9fd Qzd62.
Import Qz1e67 Qz101c.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz17.
Import Qz1a3 Qz516 Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Import Qzca8 Qz1bf.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Import extra.
Import Qz5 Qz3 Qz4b Qz17 Qz7e Qz177a Qz17c6 Qzefd Qz1250 Qzfb8 Qzdb Qz1 Qz17c2.
Import Qz15f0 Qze55.
Import Qz6b3 Qz6b5.
Import Qz6af.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qzb34 Qzb1e.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzd6a.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd64 Qzd63.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz9fd Qz162 Qz11fa Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd46 Qz436.
Import Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qz14e3 Qzd5f Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz1a3 Qz19d.
Import Qz13e7 Qz14e8 Qz14e7 Qz1550 Qz14e9.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qz50 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz14be Qz6b0 Qz6af Qz889 Qzc30 Qz162 Qz39b Qz183 Qz15c Qz4b Qz1428 Qz1430 Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qz1967 Qz11fa.
Import Qz1758 Qz6b1.
Import Qzc2d.
Import Qz18b4 Qz18cc.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz100d Qz1dc8 Qz974 Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz1a62 Qz1d Qz2f5 ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161 Qz7e Qz1e42.
Import Qz1a0e Qz19b8.
Import Qz6b5 Qzefa Qzdea Qz1a0c.

Import Qzd60 Qz9fd.
Import Qz9fa Qzd77.
Import Qz1e5d Qz1e46 Qzf0b Qz1e44 Qze1d Qz19b6 Qz18b7 Qz1444.

Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import Qz35 Qz36.
Import Qz1e50 Qz1e47 Qz46 Qz1e61 Qz1ed9 Qze89 Qz45b.
Import Qze90 Qzd6b.
Import Qz9f7 Qz66e Qz9fc Qz66d.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qzefc Qze5.
Import Qz1eda Qz1e5c Qzd6c Qzf0a Qz1ad2 Qz843.
Import Qz1ee0 Qz1edf.

Import Qz1017.
Import Qz1dc8 Qz10c6 Qz1de4.
Import Qz1de5 Qz3c Qz1b Qz486 Qz30c Qz16db Qz66d.
Import Qz5f2 Qz1deb Qz1738 Qz1dea.
Import Qz12c7.
Import Qze6.
Import Qz191 Qz1c92.
Import Qz3a6 ProtectedGlobal Qz3a5 Qz248 Qz82e Qzd95.
Import Qz2a5 Qz1014 Qz684 Qz2a0.
Import Qz1ee1 Qz1ee0 Qz1dec Qz1a0e Qz1a0c.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz16e9 Qz17f5 Qz437.
Import Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz1dae Qz1dc3 Qz1853 Qzc2d Qz680.
Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz50 Qzdf8.
Import Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz2bf Qz4c7.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e0e Qz1e07 Qz1e08 Qz1e0a Qz5dd.
Import Qz1e0c.
Import Qz8c Qz1ad Qz3ac Qz2f9 Qz7 Qz4bf Qz1804.
Import Qz10f1 Qz4be Qz16d2.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz46b Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812.
Import Qz180b Qz180c.
Import Qz1e0f Qz1e10 Qz1813 Qz16d7 Qz16d0 Qz180e Qz5eb Qz5f7 Qz16c7 Qz3ff Qzee6 Qz1250 Qz1918 Qz484 Qz482.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz1.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Import Qz466 Qz1233 Qz195d Qz51 Qz45b Qz45f Qz1e03 Qz1e04 Qz1df0 Qz1df1 Qz93f Qz2b8.
Import Qz1e12 Qz1e11 Qz1e05 Qz1e06.
Import Qzd6c Qzd6b Qz67b Qzf0b Qz9fd Qz889 Qz6b0 Qzdb Qz9f7 Qzd64 Qzd63 Qzd68.
Import Qz1ee2 Qz1ee3 Qzf0a Qz843 Qzca8 Qz9ed Qz9e5 Qz5ea Qz99b Qz1db0 Qz1de6 Qz1247 Qzdea Qz1eda.
Local Opaque before_cut.
Open Scope N_scope.

Example deleg_after_initialization:
before_cut tail_marker ProofBatch0086.Qz1db0.journal_entry_mark ProofBatch0086.Qz1db0.before_journal_name deleg_body=false.
Proof. Local Transparent before_cut. vm_compute;reflexivity. Qed.

(* The initialized attempt tail before any delegation entry: block pointer above the digit workspace and the sponge frontier, kept afterwards. *)
Theorem deleg_attempt_floors input ctxt s0 k(callD:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body callD ->
exists st(bs ws:word 64),reached Qz1d.entry_call start initialized_attempt_tail st /\reached initialized_attempt_tail st deleg_body callD /\
w2n ws+640<=w2n bs /\w2n sponge_frontier<=w2n bs /\
forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q & st & Q & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & B & W & Room).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & _ & _ & (bs' & tab & B' & _ & Sp & _)).
rewrite B in B';injection B' as <-.
pose proof(path_code _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(reached_keeps_key _ _(proj1 Qz9e5.block_pointer_after_init)_ st _ u Cs(proj2 Qz9e5.block_pointer_after_init)R));exact B.
- rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ u Cs eq_refl R));exact W.
Qed.

(* Recovery at the capture leaf keeps the header of the warm row. *)
Theorem capture_warm_header_keep {F}(start st s z:state 64 F)(bs ws:word 64) body1 ls1 rt1 rv
bsR pl rows n bo arr tx log builder msg fence first child:
mapped start ->base_addr start=n2w sourceBase ->
w2n ws+640<=w2n bs ->w2n sponge_frontier<=w2n bs ->
(forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)workspace_key=Some(ValWord ws)) ->
reached initialized_attempt_tail st capture_authority s ->reached Qz1d.entry_call start capture_authority s ->
prep_links s bsR pl rows n bo arr tx log builder msg fence first child ->
Qz7e.entry_call s(strlit "recover_authority")[auth_arg]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->
forall hp r0,heap_ptr_at s hp ->truncate_row s hp r0 ->gas_cell s msg 152=Word(table_address r0) ->unchanged_index_header s z(table_address r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(path_code _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=recovery_body)in Id;subst body1.
assert(Rec:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(split;reflexivity).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM & Links & _).
pose proof RM as(h0 & _ & _ & _ & H0 & _ & Lim & _ & _ & _ & _ & _ & Gbs & _).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(runtime_warm_tables_above_block s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:load_table(memory s)child 168=table_address r0).
{ rewrite(proj1 Links);unfold load_table;unfold gas_cell in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(warm_heap_unique s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi & Wi & Si & Ri).
destruct(reusable_table_contents_segments s hp _ _ _ _ Ri Bi Si(table_address r0)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
destruct Cc as(Lo & Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n sponge_frontier<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(recovery_cell_frame start(set_locals ls1(dec_clock s))c ws M Base Re1
(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw
(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End Qz1ee6.

Module Qz1ee7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz31f Qz46a Qz99a Qz442 Qz6c0 Qzd0f Qzaea Qz9e3 Qz46 Qz4b8 Qza4 Qz39b Qz638.
Import Qzfdb Qz109e Qzfe2 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5fa Qz1a2.
Import Qz10a3 Qz1e0d Qz1e0c Qz1d92 Qze7e Qz866 Qz8c Qz65a Qzfdf Qz659 Qz45b.
Import Qz1da3 Qz1df1 Qz1e12 Qz7 Qz436 Qz435 Qz1da7 Qz1da6 Qz1c93 Qz100d Qz6c4 Qz1dac.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.
Import alignment.
Import Qz31f Qzd0f Qz6c5 Qzfd9 Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz46 Qz46a Qz39b Qz638.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8.
Import Qzc7e Qz10c0 Qz10a2 Qz10b5 Qz10a3 Qz10eb.
Import Qz1e13 Qz1da3.
Import Qz6ca.
Import words alignment.
Import SourceSemantics Parameters.
Import Qzf2e Qzdf8 Qz46 Qzd8a Qz50 Qz1a3 Qz4b Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.
Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18b4 Qzf0b Qz18be Qz1599 Qz67b Qz4c6 Qz4c8 Qz4c9 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz1853 Qz13e7 Qz390 Qz2a5 Qz162 Qzc2d Qzc30 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz18c4 Qz18c7 Qz18c9.
Import Qza4 Qz18bb Qzd68.
Import Base.
Import Qze6 Qz3e.
Import Qz2ff Qz1c92.
Import Qz3a6 Qz248 Qz464 Qz52 Qz63 Qz82e Qz1ad Qzd95 Qz50 Qz22.
Import Qz2a5 Qz3ac Qz1014 Qz684 Qz2a0 Qz2f9.
Import Qz18ca Qz1c93.
Import Qz6b3 Qz6b5.
Import Qzd63 Qz6af Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qz1 Qz63 Qz7f Qz9e6 Qz9e5.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64.
Import Qzd67 Qzc30 Qzd6a.

Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Qzdea Qzd66 Qz183 Qzd68 Qzd6b Qzdb Qz46.
Import Qz1ad2 Qze55 Qze1d Qz15f0 Qzf0a Qz843 Qze5.
Import panSem.
Import Qz1d91 Qzd60 Qzc2d Qz9f7 Qz1853 Qz1d90 Qz6af Qz45b Qze7e Qz866 Qz2f4.
Import Qz5 Qz3 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qz9fd Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz17c2.
Import Qz15f0 Qze55.
Import Qzd63.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import asm.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import list.
Import alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715 Qzd6c.
Import Qz1733 Qz177d Qz177c Qz67b Qz9fd Qz162 Qz11fa Qzdea Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd46 Qz436.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494 Qz19d.
Import Qz13e7 Qz14e8 Qz1550.
Import Qzd5c Qzd57 Qzdd9 Qz2ff Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.
Import Qzd68.



Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz175c Qz19e2 Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.
Import Qzc2d.
Import Qz19b6.
Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1d91 Qz1dce Qz1d90 Qz31f Qz100d Qz1dc8 Qz974 Qz45b Qz2a5 Qz5c9 Qz5c7 Qz12 Qz2b8 Qz66d Qz1a62 Qz1d ProtectedGlobal Qz3a5 Qz1a2 Qz654 Qz1853 Qz98d Qz161.
Import Qz1e5c Qz1a0e.
Import Qz1a0c.


Import Qz5 Qz3 Qz1 Qz49 Qz4d Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz63 Qz17 Qz14f Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz7e Qz684 Qz50.
Import Qz63c Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1424 Qz1a3.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e Qz51.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qz67b Qz9fd Qzd6c Qz162 Qz9f7 Qzd60 Qzd66 Qz889 Qz4b.
Import Qz1edd Qz11fa Qzdea Qzf0b.
Import Qzefa Qz6b0 Qz9fa.
Import Qz1e47 Qz1ede Qz1758 Qz1915 Qz1ad2 Qze1d Qz1eda.
Import Qz1e15 Qz1ee4 Qz18ca Qz1e13.
Open Scope N_scope.

Example witness_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 14)witness_optional)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

(* ws_get_account_optional keeps the block, transaction, account-list and builder-index globals. *)
Lemma witness_names_kept {F}(e t:state 64 F)o:
code e=guest_table ->evaluate(witness_optional,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(full_globals_sound key _(preserves_key_sound key 14)witness_optional Check e t o C Run).
Qed.
End Qz1ee7.

Module Qz1ee8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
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
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.

Import Qz43b.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import Qz2f5 Qz319.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import Qz5e2 Qz6c5 Qz46a.
Import Qz6ca Qz6a3 Qz6a2 Qz3fa Qz3fc Qz39b Qz7 Qz484 Qz481 Qz482 Qz45b.
Import list.
Import extra.
Import Qz6cb Qzd0e Qz4d6 Qz3a5 Qz1a2 Qzdb Qz6cc Qz461.
Import panSem panProps.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz1d Qz1a3 Qz17 Qz4b8 Qz3a5 Qz1 Qza4 Qz39b Qz638.
Import Qz4b Qzd10 Qz2f0 Qz975 Qz60f Qz5f2 Qz977 Qz97e Qz63b Qz6c5.
Import Qz6de Qzd13 Qz5e9 Qz461 Qz6cc Qz4d6 Qz2a3 Qz22 Qzd14 Qz4c6 Qz5f Qz46 Qz162 Qz437.
Import SourceSemantics.
Import Qz6ba Qz5e9 Qz6cc Qz461 Qz2f5 Qz322 Qzdb Qz45b Qz4c9 Qz6cf Qz484 Qz2ff.
Import Qz9b7 Qzd15 Qz62f Qz63b.
Import Qz3 Qz5 Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz975 Qz4cb Qz63 Qz162 Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.
Import Qz1d92 Qz10b5 Qzd13 Qzd10 Qz2f0 Qz65a Qz39b Qz10b4 Qz10a4 Qz19b Qzfdf.
Import Qz1e13 Qz5f Qz97e Qz97b Qz977 Qzfd8 Qz31f Qz4b Qz6ca Qz2c8 Qz6c5.
Import Qz7e.
Import words alignment.
Import SourceSemantics Parameters.
Import Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz12c7 Qz352 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz1957 Qz18b7 Qz175c Qz18b4 Qze01 Qz1757 Qz18a4 Qz18a9 Qzf0b Qz1e17 Qz1e19 Qz18be Qzd62 Qz1822 Qz1599 Qz9e0 Qz9df Qze89 Qze7d Qzebc Qz390 Qze7c Qzd8e Qz322 Qz38f Qz2a3 Qz4b9 Qzdf8 Qz1c8 Qz1e18 Qz2a5.
Import Qz18c6 Qz18c7 Qz1e27 Qzdd2.
Import Qz1e20.
Import Qz1e26 Qz1e29 Qz972 Qz18c5 Qz18d3 Qz1830 Qz1502 Qz1e2a Qz18e6 Qzd8a Qz1e2b Qze9f Qz1e2c Qz18ca Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e2d Qz1e35 Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz461 Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8.
Import Qz1dc8 Qz1da9 Qz1da6 Qz6c4 Qze7a Qz45f Qz152.
Import Qz1e41 Qz1e45 Qz1dc9.
Import Qz6c6 Qz2b8.
Import Qz1e44.


Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qzb34 Qzb1e.
Import Qz19d Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz4b8 Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6.
Import Qz99a Qz99c Qz5f2 Qz9b3 Qz7.
Import Qz1a3 Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz316.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6b1 Qz6b0 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5.
Import Qz9ec Qzc2f.
Import Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qz889 Qz5c4.
Import Qzd61.
Import Qzd67.

Import Qzd77.
Import Qzd78.
Import Qzde9.
Import Qz183 Qzd68.

Import Qze90.
Import Qz66e Qz9fc Qz66d.
Import Qzd64 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6.

Import Qz1d91 Qzd60 Qzc2d Qz9f7 Qz1853 Qz1d90 Qz6af Qz45b Qze7e Qz866.
Import Qz5 Qz3 Qz4b Qz17 Qz51 Qz50 Qz7e Qz177a Qz17c6 Qzefd Qz9fd Qz1250 Qz2a0 Qzfb8 Qzdb Qz1 Qz17c2.
Import Qz15f0 Qze55.
Import Qzd63.
Import Qz9fa.
Import Qz843 Qze15 Qze1d Qze14 Qzc30 Qzd6b Qzd6c Qz162 Qz46 Qz51f.
Import Qzefb Qze58 Qze57 Qze5e Qzdea Qz67b.
Import Qzefc Qze5.
Import Qz1ad1 Qzefa Qzf0a Qzf1e Qzf42.
Import Qz1ded Qz17c7 Qz1ad2.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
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
Import finite_map alist.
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

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.

Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1722 Qz1715 Qzd6c.
Import Qz1733 Qz177d Qz177c Qz67b Qz9fd Qz162 Qz11fa Qzdea Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.
Import ffi.
Import Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51.
Import Qzd62.
Import Qz1435 Qzc2d Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz942 Qz992.
Import Qz151c Qz14f2 Qz1441 Qz13e7.
Import Qz15c6 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd78 Qz9f7 Qz14ec Qz9fc Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz14f7 Qzd46.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494.
Import Qz14e8 Qz1550.
Import Qzd5c Qzd57 Qzdd9 Qzf17 Qzddf.

Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.




Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz19e2 Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.


Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1de6 Qz1dd0 Qz1dce Qz1dc8 Qz12 Qz1a62 Qz654 Qz98d.
Import Qz1a0e.
Import Qz1a0c.


Import Qzd77.
Import Qz1e5c Qz1e46 Qz1e50 Qz19b6.
Import Qz1e61 Qz1ed9 Qze89.
Import Qzf0a Qz843.
Import Qzf2e Qzd8a Qz4bd Qz6c1 Qz38f Qz4b5 Qz461 Qz6cc Qz4ab Qz2cb Qz70 Qz152.
Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18be Qz1599 Qz4c6 Qz4c8 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz13e7 Qz390 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz18c4 Qz18c7 Qz18c9.
Import Qz18bb Qzd68.
Import Qze6.
Import Qz191 Qz1c92.
Import Qz3a6 ProtectedGlobal Qz3a5 Qz248 Qz82e Qzd95.
Import Qz2a5 Qz1014.
Import Qz18ca.
Import Qz49 Qz172 Qz64 Qzd8.
Import Qz95b Qza18 Qz14f Qz3c.
Import Qz10a5.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz7f.
Import Qzfe4.
Import Qz63c Qz15f.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz1424.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzdf9 Qz9ec Qza4.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzd6c Qzd66.
Import Qz11fa Qzdea Qzf0b.
Import Qzefa Qz9fa.
Import Qz1e47 Qz1758 Qz1915 Qz1ad2 Qz1eda.
Import Qz993 Qz52c.
Import Qz655 Qz5c5 Qz525 Qz5ce Qz64b Qz649.
Import Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz562.
Import Qz684 Qz2a0 Qz3a7 Qz163 Qz5c7.
Import Qz974.
Import Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz69e.
Import Qz17c Qz161 Qz67d Qz186 Qz183.

Import Qz9fc.
Import Qz9f2 Qz6b0 Qz681.

Import Qz1ede Qz1edd Qz1e44.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz16e9 Qz17f5 Qz437.
Import Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.
Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz50 Qzdf8.
Import Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz2bf Qz4c7.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e0e Qz1e07 Qz1e08 Qz1e0a Qz5dd.
Import Qz1e0c.
Import Qz8c Qz1ad Qz3ac Qz2f9 Qz7 Qz4bf Qz1804.
Import Qz10f1 Qz4be Qz16d2.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz46b Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812.
Import Qz180b Qz180c.
Import Qz1e0f Qz1e10 Qz1813 Qz16d7 Qz16d0 Qz180e Qz5ea Qz5eb Qz5f7 Qz16c7 Qz3ff Qzee6 Qz1250 Qz1918 Qz484 Qz482.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz1247 Qz1 Qzdb.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Import Qz466 Qz1233 Qz195d Qz51 Qz45b Qz45f Qz1e03 Qz1e04 Qz1df0 Qz1df1 Qz93f Qz2b8.
Import Qz1e12 Qz1e11 Qz1e05 Qz1e06.

Import Qz1dfb Qzee6 Qz1dff Qz1e02 Qz1dfe Qz3b0 Qz1df7 Qz1df9 Qz1c8f Qz1c78 Qz1c77 Qz1c8c.
Import Qzd60 Qz177a Qzfb8 Qze1d Qz6af.
Import Qzefd Qz657 Qz17c2 Qz51 Qzd78 Qz9fa.
Import Qz19f7 Qzd66 Qzc30 Qz183 Qz1627 Qz481 Qz482.
Import Qz319 Qz43b Qz31c Qz1ad Qz431 Qz43c Qz1233.
Import Qz1840 Qz31a Qz316 Qz5dd Qz78e Qz40a.
Import Qz29d Qz99a Qz6b7 Qz634.
Import Qz1da5 Qz1e44 Qz1e60 Qz1d91 Qz1d90 Qz1de8 Qz1e66 Qzdf9 Qzd57 Qzd59 Qz437 Qz22 Qz9ec Qzced Qzdfe Qzd62.
Import Qz1e67.
Import Qzca7 Qz5eb Qz9e6 Qz9e2 Qz2a0.
Import Qz1bf.
Import Qza Qz19 Qz25 Qz26 Qz9 Qz4 Qz18.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import Qz35 Qz36.
Import Qz1e50 Qz1e47 Qze5 Qz1e61 Qz1ed9 Qze89.
Import Qz1e5c Qz1ad2.
Import Qz1edf.
Import Qz1017 Qz126e Qz93e Qz100e Qz101c.
Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz195d.
Import Qz1de5 Qz3c Qz1b Qz1853 Qz486 Qz30c Qz16db Qz2ff Qz50 Qz1c92 Qz66d.
Import Qz1deb Qz1738 Qz1dea.
Import Qz12c7 Qz1250.
Import Qz1ee1 Qz1ee0 Qz1dec Qz17c7 Qz1a0e Qz1a0c.
Import Qzd6c Qzd6b Qz67b Qzf0b Qz9fd Qz889 Qz6b0 Qzdb Qz9f7 Qzd64 Qzd63 Qzd68.
Import Qz1ee3 Qzca8 Qz9ed Qz9e5 Qz5ea Qz1db0 Qz1de6 Qzdea.
Import Qz1ee5 Qz1ede Qz1ee2 Qz1e03 Qz1dcd Qz1b65 Qzc2d Qz1247 Qz1eda Qzf0a Qz843 Qz19b6.
Import Qzfdb Qz109e Qzfe2 ProtectedGlobal Qz5fa Qz1a2.
Import Qz1e0d Qz1e0c Qze7e Qz866 Qz8c Qz65a Qzfdf Qz659 Qz45b.
Import Qz1df1 Qz1e12 Qz5db Qz5d9 Qz1da7 Qz1da6 Qz1c93 Qz100d Qz6c4 Qz1dac.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz5f5.
Import Qz31f Qzd0f Qz6c5 Qzfd9 Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz46 Qz46a Qz39b Qz638.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8.
Import Qzc7e Qz10c0 Qz10a2 Qz10b5 Qz10a3 Qz10eb.


Import Qz1ee4 Qz18ca.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qz99b Qzc97.
Import Qz890 Qzaea.
Import Qzd18 Qz1ee6 Qzcec.
Import Qz1e15 Qz1ee7 Qz1d92 Qz1e13 Qz1da3 Qz6ca Qz9e3.
Import Qzd17 Qz1e14 Qz63b Qz97e.
Open Scope N_scope.

(* The decoder premise of the witness case at a direct witness_optional call: guest arenas at every decode call from the reached call. *)



Import Qz1da3 Qz6ca Qz1e13.
(* The keccak scratch layout at every hash call reached inside a direct witness read. *)
Lemma witness_layout_direct {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start witness_optional en ->
forall v,reached(function_body guestFn_ws_get_account_optional)en account_hash v ->
keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Re v P;exact(proj2(authorization_runtime_layout start v Qz6ca.account_hash M B eq_refl(reached_trans _ _ _ _ _ _ Re P))).
Qed.
End Qz1ee8.

Module Qz1ee9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz975 Qz441 Qz464 Qz1d92 Qz1cc0 Qz1d88 Qz1da1 Qz3 Qz2f5 Qz2f4 Qz1a9d Qz16f9 Qz16f1 Qz436 Qz5db Qz5d9 Qz97e Qz1688 Qzd18 Qz6c0 Qz17 Qz2ff Qz60f Qz62f Qz43c Qz1242 Qz19d Qz63b Qz31f Qz7e Qz9ff Qz51 Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz8b Qz5f Qz4b Qz1e16 Qz1ee8 Qzd10.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=is_call_to(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(excluded_entry leaf_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qz2f5.entry_ok nibble_buffer gs_allow)(functions guestAst)=true /\
Qz2f5.keeps_key nibble_buffer gs_allow witness_optional=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem world_account_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys witness_optional s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(witness_optional,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Arena:guest_arenas s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(paired_source_arena leaf_site start s witness_optional lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(initialized_system_nibble_order input ctxt s0 k sys witness_optional s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached witness_optional s p u ->FLOOKUP(globals u)nibble_buffer=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_same)_ _ _ _ C (proj2 nibble_same)A));exact N. }
assert(Fl:pointer_property(above_floor 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n sponge_frontier<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n heap_limit<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n heap_limit).
{ destruct(sys_key_address input ctxt s0 k sys D Sys)as(b0 & Bg & All).
destruct(All _ _ Path)as(G' & _);rewrite G in G';injection G' as <-.
rewrite Base in Bg;injection Bg as <-;exact BsBound. }
refine(witness_high_cell_frame s t a nib _ 0 C ltac:(lia) ltac:(lia) Top Nib Fl
(witness_layout_direct start s M B Root) _ Run Logic.I).
refine(witness_decoder_high start s a sp M B (installed_root_constants input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(reached_exit_clock _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(paired_source_arena decode_site start u decode_call lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem storage_root_high input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_ws_storage_root_of)s ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals s) ->lower<=clock t ->
evaluate(function_body guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[function_body guestFn_ws_storage_root_of body]in Run.
destruct(lexical_binding_return _ s s t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(witness_optional,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys witness_optional(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity)
y last _ (lreach_code _ _ _ _ C L) Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(world_account_high input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Definition storage_trie_frames {F}(x:state 64 F) sp lower floor:=
forall site y args b ls rt z v,
lreach world_body x site y ->calls_here site(strlit "ws_storage_trie")args ->
Qz7e.entry_call y(strlit "ws_storage_trie")args b ls rt ->
scratch_value sp(globals y) ->lower<=clock z ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Theorem world_state_reads_from_trie input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys world_body x ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
scratch_value sp(globals x) ->lower<=clock t ->
evaluate(world_body,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
storage_trie_frames x sp lower floor ->world_state_reads x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(storage_cursor_at x y world_body sp site Mx Ptr (proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(reached_return_time _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K (N.le_trans _ _ _ Time T) Body)].
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ (proj1 Mx)At) En Fn)as ->.
intros a A;exact(storage_root_high input ctxt s0 k sys _ z sp lower val base D M B Sys
(reached_trans _ _ _ _ _ _ Path Call) U P Base Limit K (N.le_trans _ _ _ Time T) Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End Qz1ee9.

Module Qz1eea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz441 Qz1d88 Qz1d8b Qz3 Qz2f4 Qz1688 Qz17 Qz2ff Qz60f Qz62f Qz43c Qz1242 Qz7e Qz1a3 Qz5 Qz100d Qz1d Qz13d8 Qz1d85 Qz162 Qz5f Qzc31 Qz119b Qz1ee9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.

Definition sload_writers {F}(h:state 64 F)(rec:word 64)lower:=
forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
storage_trie_frames x sp lower (w2n rec).

Example trie_entry_excluded:
forallb(excluded_entry cache_entry_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry cache_entry_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition cache_at_sload {F}(h:state 64 F) lower:=
forall en z v,reached(function_body guestFn_op_sload)h cache_body en ->
evaluate(cache_body,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
exists hp ws item,heap_ptr_at en hp /\sourceBase<=w2n ws /\witness_storage_cache en hp ws item.

Theorem sload_writers_from_cache {F}(start h:state 64 F) rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(function_body guestFn_op_sload)h ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
cache_at_sload h lower ->sload_writers h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp & ws & item & Heap & Low & Ready).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(storage_trie_high e z hp fp sp ws item v (path_mapped _ _ _ _ M Path)
Pt O Low Ready Body a (N.le_trans _ _ _ Bound High)).
Qed.
End Qz1eea.

Module Qz1eeb.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.

Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5.
Import Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Import Qzd0e Qz9b7 Qz634 Qz4ce Qz5db Qz5d9 Qz5f9 Qz94 Qz49 Qz4a Qz2f9.
Import Qz356 Qz72 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359 Qz38b Qz7a.
Import Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b Qz387 Qz8c Qz249 Qzd7.
Import Qze6 Qz3b6 Qz3e Qz60 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz7f.
Import Qz4c Qze5 Qza4 Qz3b8 Qz3b9 Qz123 Qz1b Qz7 Qz31 Qz29f Qz3bb.
Import Qz3ae Qz51 Qz33d Qz64 Qz46 Qzca Qz3bc Qz75 Qz3bd Qz3bf Qz3be.
Import Qz3c0 Qz3c1 Qz3c2 Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f Qz3d1.
Import Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7 Qz427 Qz431 Qz436 Qz435 Qz400.
Import Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317 Qz318 Qz43b Qz31f Qz31c Qz319.
Import Qz31a Qz43d Qz43c Qz2b7 Qz2b8 Qz2f5 Qz31b Qz31d Qz31e Qz5d4 Qz5d5 Qz5e0.
Import Qz5dd Qz5df Qz5d3 Qz5e2 Qz5e3 Qz4c6 Qz5e5 Qz6c5 Qz46a Qz6a3 Qz6a2 Qz3fa.
Import Qz3fc Qz39b Qz484 Qz481 Qz482 Qz45b Qz6cb Qz4d6 Qz1a2 Qzdb Qz6cc Qz461.
Import Qz99a Qz442 Qz6c0 Qzd0f Qzaea Qz9e3 Qz4b8 Qz638 Qzd10 Qz2f0 Qzd13 Qz60f.
Import Qz977 Qz97e Qz63b Qz6de Qz5e9 Qz2a3 Qzd14 Qz6ba.
Import Qz322 Qz4c9 Qz6cf Qz2ff Qz62f Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz50 Qz183.
Import Qz67b Qz67d Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz186 Qz64b Qz649 Qz5c4 Qz17c.
Import Qz161 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7 Qz562 Qz684 Qz2a0 Qz3a7 Qz163.
Import Qz994 Qz66d Qz974 Qz4d2 Qz4be Qz9b6 Qz9b8 Qz4d1 Qz889 Qz4b3 Qz52.
Import Qz464 Qz9c3 Qz466 Qz4c1 Qz5eb Qz5ec Qz43e Qz6b5 Qz196 Qz6b6 Qz6bf.
Import Qz4c8 Qz6b7 Qzd0c Qzafd Qz9e2 Qz6b8 Qzea5 Qz12ff Qz12f9 Qzc31 Qz9ae.
Import Qzc77 Qz40a Qz9e4 Qz891 Qzc61 Qzea7 Qz18d0 Qzd63 Qzdfd Qzd6b Qz9ff Qza15.
Import Qzb33 Qzb34 Qzb1e Qz5fa Qz5f8 Qz630 Qz5f6 Qz99c Qz9b3 Qz516 Qz9b4 Qz9bf.
Import Qz9c8 Qz4da Qz4d9 Qz4bf Qz19b Qz9cc Qz6b1 Qz9b5 Qz9c4 Qz9e6 Qz9e5.
Import Qz9ed Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57 Qzc2d Qzd60 Qz9f7 Qz66e Qz9fc.
Import Qzd64 Qzd65 Qzd66 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad Qzd0d Qzd19 Qzd18.
Import Qzde7 Qzd77 Qzdea Qzd6c Qz1445 Qze55 Qze1d Qze58 Qz1446 Qz1455 Qz1454 Qz1453.
Import Qz13d7 Qzcfa Qz1456 Qzf80 Qz145a Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452.
Import Qzfdf Qz65a Qz5f7 Qz654 Qzefd Qz0 Qz63d Qz15d Qz70 Qz159.
Import Qz1c8 Qz63a Qz63c Qz650 Qz651 Qz652 Qz653 Qz5c6 Qz656 Qz657.
Import Qz5d0 Qz658 Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e Qz15c.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680.
Import Qz98f Qz69b Qz679 Qz67c Qz990 Qz69e.
Import Qzcd7 Qz3a8 Qz5d1 Qza6 Qzcd8 Qzcd9 Qz6ae Qz5c3.
Import Qz1436 Qz143f Qz1227 Qz13e7 Qz1441 Qz9fa Qzd78 Qz14ed Qz1519 Qz195 Qz15f Qz885.
Import Qz13da Qz131 Qz6f Qz13db Qz154 Qz13de Qz13df Qz172 Qz95b Qz10a8 Qz13e1 Qzc2c.
Import Qz13e2 Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz13e5 Qz47b Qz1457 Qz13e6 Qz14a2.
Import Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458 Qz68d Qzdd5 Qz145c Qzcf7 Qze20.
Import Qze57 Qz5dc Qz5d6 Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz3d Qz5a Qz12 Qz10.
Import Qzd8 Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c.
Import Qz141d Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65.
Import Qza1 Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65b Qz660 Qz685 Qz661.
Import Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b Qz5a8.
Import Qz68b Qz68c Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6.
Import Qzefa Qz1444 Qz1654 Qz160 Qz17b Qz170 Qz7d Qz107 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz184 Qz185 Qz517 Qz518 Qz16f Qz520.
Import Qz51e Qz16e Qz524 Qz523 Qz16d Qz52b Qz16c Qz533 Qz51c Qz9fb Qz9f8 Qz9f9.
Import Qz9fe Qzdee Qz599 Qze04 Qzded Qzd7b Qz543 Qz564 Qze05 Qze06 Qze07.
Import Qze09 Qz544 Qz328 Qzdeb Qze0f Qze10 Qze17 Qze14 Qze0a Qze18 Qze19 Qze1a.
Import Qze15 Qze1e Qze3d Qze39 Qze3c Qze44 Qze48 Qze1f Qz98d Qze49.
Import Qze4c Qze50 Qze4d Qz992 Qz995 Qz18 Qz155 Qz14e.
Import Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537 Qz831 Qz83b Qz83a.
Import Qz838 Qz83c Qz83d Qz83e Qz840 Qz534 Qz83f.
Import Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849 Qz842 Qzd7a Qzd7c.
Import Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qz58e Qz589 Qze0b Qze0d Qze0e.
Import Qzda9 Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz34b.
Import Qz2f7 Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655 Qz1657.
Import Qz1659 Qz165b Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323 Qz324 Qz325 Qz326.
Import Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qzc99 Qzdf8 Qzc95 Qzc62 Qzea6.
Import Qz165e Qz1d85 Qzc60 Qzbff Qz165a Qzb38 Qz154a.
Import Qz29e Qz14ce Qz15e7 Qz15ea Qz15eb Qz15ec Qz15ed Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef.
Import Qz68e Qz15e8 Qz14c9 Qz14ad Qz69a Qz5bb Qz15e9 Qz141f Qz1523.
Import Qz15f0 Qzfb8 Qz15f5 Qz15f6 Qz15f7 Qz15f9 Qz519 Qz51a.
Import Qz546 Qz547 Qz54d Qz553 Qz561 Qz545 Qz91 Qzd2 Qz5b8 Qz529 Qz53f.
Import Qz548 Qz563 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz56f Qz570.
Import Qz5a9 Qz59f Qz5ad Qz583 Qze22 Qze23 Qz5ae Qz526 Qz568 Qz5b1 Qz5b7.
Import Qz5b6 Qze2f Qze21 Qze30 Qze32 Qz5b9 Qze33 Qz52a Qz569.
Import Qze31 Qze34 Qze25 Qze26 Qze2d Qze2e Qze35 Qz5ba Qz5bd.
Import Qze36 Qze37 Qze38 Qz58a Qz179 Qz2b.
Import Qz554 Qz187 Qz24 Qze3a Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7.
Import Qz53b Qz15e3 Qze3b Qz15e0 Qz15de Qz15df Qz1648 Qz69c Qz69d.
Import Qz682 Qz1649 Qz164a Qz683 Qz699 Qz666 Qz164b Qz1420 Qz1424 Qz635 Qz963.
Import Qz2ae Qz2a6 Qz164c Qz164d Qz1426 Qz1427 Qz4d0 Qz130 Qz164e.
Import Qz3a3 Qz3a4 Qz4cc Qz4cd Qz321 Qz4cf Qz2b2 Qz4b9 Qz45 Qz48 Qz164f Qz1650.
Import Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz1656 Qz1660 Qz165f Qz1661 Qz1662.
Import Qz1663 Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668.
Import Qz1669.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_free_names:=Eval vm_compute in grow_preparation 18
(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition cache_free_member f:=existsb(fun k=>bool_decide(f=k))cache_free_names.
Example cache_free_checked:
forallb(excluded_entry cache_entry_mark cache_free_member)(functions guestAst)=true /\cache_entry_mark cache_body=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Code whose calls stay inside the closure above never enters ws_storage_trie. *)
Lemma no_cache_reach {F}p(s u:state 64 F):
code s=guest_table ->excludes_site cache_entry_mark cache_free_member p=true ->reached p s cache_body u ->False.
Proof.
intros C X R;pose proof(excluded_reach cache_entry_mark cache_free_member(proj1 cache_free_checked)p s cache_body u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.

Lemma skipped_return_state {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply child_exit_clock;eassumption]]. Qed.

Local Lemma storage_get_binding:after_storage_mark=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

(* Entries: from the read-mark state, the witness storage cache instance reaches every
   ws_storage_trie entry unchanged, with the heap pointer there. *)
Theorem storage_cache_entries input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark before ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->
heap_ptr_at before h ->w2n h<=w2n heap_limit ->witness_storage_cache before h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,before))) ->
reached after_storage_mark before cache_body cache ->
exists h',heap_ptr_at cache h' /\witness_storage_cache cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:Qz7e.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _) end.
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=guest_table)by exact Cb.
unfold cache_reader_body in Tail,R1;cbn[function_body guestFn_ws_get_storage body]in Tail,R1.
(* the ws_storage_root_of binding *)
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T1);
first[exact C1|match goal with Enter:Qz7e.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A) end]].
match goal with
| Enter:Qz7e.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(function_body guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(function_body guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(witness_cache_frame_eq before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=guest_table)by exact(proj1(mapped_preserved _ _ _ _ RootRun Me0)).
(* the memeq binding *)
destruct(reach_first _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:Qz7e.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A) end]].
match goal with
| Enter:Qz7e.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP guest_table(strlit "memeq")=Some(ps,(function_body guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:state_frame z2=state_frame e1)by exact(comparison_preserves_frame e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=guest_table).
{ change(code(state_frame u2)=guest_table);change(code(state_frame z2)=guest_table);rewrite EqFr;exact Cu1. }
(* the empty-root test *)
destruct(reach_first _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(skipped_return_state _ _ _ _ Skip)as Same;subst w end.
(* the ws_storage_trie binding *)
destruct(reach_first _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(no_cache_reach _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:Qz7e.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:cache_free_member f=true)by(vm_compute;reflexivity);
exact(excluded_body _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A) end]].
match goal with Enter:Qz7e.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,state_frame x=state_frame u2 ->state_frame x=state_frame z0).
{ intros x Ex;rewrite Ex;change(state_frame z2=state_frame z0);rewrite EqFr;reflexivity. }
destruct(reach_first _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,heap_ptr_at ?c _ /\_=>
assert(F0:state_frame c=state_frame z0)by(apply Fr;reflexivity);
exists stop;split;[change(heap_ptr_at(state_frame c)stop);rewrite F0;exact Hz|exact(witness_cache_frame_eq z0 c stop ws item F0 Wz)] end.
- exfalso;unfold cache_body in E5;cbn[function_body guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(no_cache_reach _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=guest_table=>change(code z=guest_table);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

(* joint_index_step with the Entries premise discharged by storage_cache_entries. *)
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
End Qz1eeb.

Module Qz1eec.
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
Import Qz31f Qz1a2 Qz2f4 Qz13d7 Qz13d8 Qz1d85.

Definition cache_guard (p:prog 64):=
cache_entry_mark p ||
match p with
| panLang.Call _ f _ | DecCall _ _ f _ _ =>
bool_decide(f=strlit "ws_get_storage") && negb(bool_decide(p=after_storage_mark))
| _=>false end.
Definition outside_trie f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition before_trie:=excludes_site cache_guard outside_trie.
Definition checked_reader (d:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst d=strlit "ws_get_storage")||excluded_entry cache_guard outside_trie d.
Example checked_reader_table:forallb checked_reader(functions guestAst)=true.
Proof. vm_compute;match goal with |-context[?d (?a = ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.

Lemma checked_reader_lookup fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb checked_reader fs=true ->
f<>strlit "ws_get_storage" ->outside_trie f=true ->before_trie b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold checked_reader,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.

Lemma reader_or_guard {F} p(s:state 64 F) f args b ls rt:
code s=guest_table ->Qz7e.entry_call s f args b ls rt ->calls_here p f args ->
negb(cache_guard p)=true ->outside_trie f=true ->before_trie b=true \/p=after_storage_mark.
Proof.
intros C (vs & _ & L & _) Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;
rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_reader_lookup _ _ _ _ _ D checked_reader_table N A).
Qed.

Lemma trie_edge {F} p (s:state 64 F) q u:code s=guest_table ->
child_run p s q u ->before_trie p=true ->before_trie q=true \/p=after_storage_mark.
Proof.
intros C Step;destruct Step;unfold before_trie;cbn [excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as [Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(reader_or_guard (panLang.Call kind f args) _ _ _ _ _ _ C H (conj eq_refl eq_refl) Good).
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(reader_or_guard (DecCall key sh f args q) _ _ _ _ _ _ C H (conj eq_refl eq_refl) Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem sload_cache_origin {F}(h en:state 64 F):
code h=guest_table ->reached(function_body guestFn_op_sload)h cache_body en ->
exists before,reached(function_body guestFn_op_sload)h after_storage_mark before /\
reached after_storage_mark before cache_body en.
Proof.
intros C R;assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->
before_trie p=true \/exists before,reached(function_body guestFn_op_sload)h after_storage_mark before /\
reached after_storage_mark before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v & At & Within)].
- destruct(trie_edge _ _ _ _ (path_code _ _ C _ _ Site) H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.

Import SourceSemantics Parameters.
Import Qz1eea Qz1eeb Qz12f9 Qz17 Qz1d Qz60f Qz2ff Qz162 Qz4b Qzc31 Qz436 Qz9ff Qz1a3.

Definition sload_before_world {F}(start h:state 64 F):=
forall before,reached(function_body guestFn_op_sload)h after_storage_mark before ->
exists hp ws item,heap_ptr_at before hp /\w2n hp<=w2n heap_limit /\
witness_cache_after_workspaces start ws /\witness_storage_cache before hp ws item.

Theorem sload_cache_from_mark input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
sload_before_world start h -> cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(sload_cache_origin h en (path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Sys At)) Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(storage_cache_entries input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End Qz1eec.

Module Qz1eed.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz2bf Qz31f Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz1bca Qz4c1 Qz100d Qzd8a.
Import Qz1bcb Qz1d84 Qz1d81 Qz1a3.
Import Qz16f1 Qz1c84 Qz13d7 Qz1cc2 Qz1247 Qz1688 Qz1cba Qz1eec Qz1cc3 Qz12f9 Qz6b7 Qz9ec Qzdfe Qz17 Qzc31.

Definition world_mark:=is_call_to(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees read_storage_body).
Definition read_member:=member_name read_helpers.
Definition other_sload_helpers:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(function_body guestFn_op_sload))).
Definition other_member:=member_name other_sload_helpers.
Example storage_scope_checks:
forallb(excluded_entry world_mark read_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)read_member)(functions guestAst)=true /\
excludes_site(fun _=>false)read_member read_storage_body=true /\
forallb(excluded_entry world_mark other_member)(functions guestAst)=true /\
forallb(fun f=>bool_decide(f=strlit "get_storage")||other_member f)(callees(function_body guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem sload_world_origin {F}(h y:state 64 F):
code h=guest_table ->reached(function_body guestFn_op_sload)h after_storage_mark y ->
exists site x args ls rt,lreach(function_body guestFn_op_sload)h site x /\
calls_here site(strlit "get_storage")args /\
Qz7e.entry_call x(strlit "get_storage")args read_storage_body ls rt /\
lreach read_storage_body(set_locals ls(dec_clock x))after_storage_mark y.
Proof.
intros C At.
destruct storage_scope_checks as(M & G & B & Outside & All).
destruct(first_called_scope _ _ _ _ At)as[L|(site & x & f & args & b & ls & rt & L & Here & En & Rest)].
{ exfalso;refine(ncall_reach _ _ _ _ (strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")] _ L (conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(lreach_code _ _ _ _ C L)as Cx.
pose proof(calls_callees _ _ _ _ (Qz1247.lreach_sub _ _ _ _ L) Here)as In.
pose proof(proj1(forallb_forall _ _) All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(reached_mark_is_lexical _ _ _ (set_locals ls(dec_clock x)) _ _ M G B Cx Rest eq_refl).
- pose proof(excluded_body _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(excluded_reach _ _ Outside _ (set_locals ls(dec_clock x)) _ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.

Import Qz1eea Qz60f Qz2ff Qz1d.
Import SourceSemantics Parameters.

Definition sload_get_entry {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
forall site x args ls rt,
lreach(function_body guestFn_op_sload)h site x ->
calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args read_storage_body ls rt ->
FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) /\
exists ws item,witness_cache_after_workspaces start ws /\cache_key_apart ws item bs /\
cached_layout ws item (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.

Theorem sload_world_from_get {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped h ->storage_key_order bs tx ->
sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first ->
sload_before_world start h.
Proof.
intros M Order Get y At.
destruct(sload_world_origin h y (proj1 M) At)as(site & x & args & ls & rt & L & Call & En & Inside).
destruct(Get site x args ls rt L Call En)as(Sk & ws & item & Work & Key & Layout).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
destruct(cache_at_world_call (set_locals ls(dec_clock x)) y ws item bs pl rows n bo arr tx log builder msg fence first
after_storage_mark [Var Local(strlit "addr");Var Local(strlit "key")] Mx Key Layout Sk Order Inside (conj eq_refl eq_refl))
as(hp & Heap & _ & Limit & _ & Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.

Theorem cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->
reached main sys(function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
storage_key_order bs tx ->sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first ->
cache_at_sload h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(sload_cache_from_mark input ctxt s0 k sys h lower D M Sys At Time U P
(sload_world_from_get start h bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)) Order Get)).
Qed.
End Qz1eed.

Module Qz1eee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qz993 Qz1aa9 Qz2a0 Qz9b7 Qzd62 Qz3 Qz1 Qz436 Qz22 Qz116e Qz1158 Qzea5 Qz17 Qz946 Qz1195 Qz1aa8 Qz1aa4 Qze93 Qz1aab Qz1aaa Qz1aa7 Qz1aad Qz2ff Qz60f Qzcfa Qz7e Qz12f9 Qzf17 Qz50 Qz1a3 Qzdea Qzd6c Qzf0b Qz1183 Qz1d Qz6b0 Qz162 Qzde9 Qz1cb2.
Open Scope N_scope.



(* Cache records can precede bs. Use the end of the workspace instead of
   the block record as the lower bound in the owned-cell argument. *)
Section AccountWatch.
Variable base : word 64.
Theorem cache_tri_block_lookup_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(owning_state_frame s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(owning_state_frame s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked /\RO marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(owning_high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(owning_heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(owning_block_read_mark_owned mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz & TzO).
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(owning_state_frame marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd & WdO & WdF).
exact(conj(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(owning_state_frame done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=after_account_mark(function_body guestFn_get_account_optional).
Theorem cache_tri_optional_account_tables {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail_t s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(owning_account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(frozen_owned owns base s0 s u(owning_transaction_read_mark_owned s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(owning_state_frame u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(owning_state_frame u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
destruct(owning_account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(RmarkO & _).
pose proof(frozen_owned owns base s0 mark marked(owning_transaction_read_mark_owned mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
destruct(cache_tri_block_lookup_tables root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)as(Lm & Lo & Lf).
exact(conj(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(owning_state_frame last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.

Lemma cache_tracked_below {F}(u:state 64 F) bs tx msg fence first owns hp a:
runtime_tables_owning u bs tx msg fence first owns ->heap_ptr_at u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) Hp(_ & b & len & O & C1 & C2).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_ & _ & E);lia.
Qed.

(* The witness read in a get_account run keeps the tracked cells too. *)
Lemma cache_witness_tri input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
witness_cache_after_workspaces start base ->owns base 40 ->
w2n sponge_frontier<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
returning_witness_tables(function_body guestFn_get_account)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz) Read.
destruct(witness_dual input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia) H Al ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

(* get_account keeps the message tables, the arbitrary-owns tables and every tracked cell. *)


End AccountWatch.
End Qz1eee.

Module Qz1eef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz1cc3 Qz1cba Qz1cc4 Qzdb Qz3 Qz2f5 Qz1 Qz2f4 Qz17 Qzded Qz1aa7 Qzf0b Qz5 Qz67b Qz9fd Qz9ae Qz6b0 Qzf80 Qz162 Qz9f7 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import alignment.



Definition cache_ownership ws item bs pl rows n bo arr tx log builder fence first b len :=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ cache_regions ws item b len.

Lemma cache_owns {F}(s:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h & Ptr & _ & _ & Low & C) & _ & _ & hp & old & fresh & warm &
(H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Sep).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Old|New] Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len [Old|New];[exact(Bounds b len Old)|exact(cache_regions_fit s hp ws item Low C b len New)].
Qed.

Lemma cache_owned_return {F}(s:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
live_cache s ws item ->cache_key_apart ws item bs ->
(forall b len,cache_regions ws item b len ->segment_apart b len kb 32) ->
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K (hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH &
Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+ intros q I;destruct(Items q I)as(R & Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _ (or_introl Old) Seg).
+ intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I) _ _ _ _ (or_intror New) Seg).
Qed.

Local Example setter_ws:keeps_key(strlit "ws")outside_state_init (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem cache_supported_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop & target & Ptr & (Grow & Cap) & _ & _ & _ & Post & Keep).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold heap_ptr_at in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ D B _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 M) setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Qz1eef.

Module Qz1ef0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz1cb5 Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qzd62 Qz3 Qz2f5 Qz1 Qz436 Qz1cb4 Qz22 Qz17 Qz1aa8 Qz1aa4 Qz1aab Qz1aaa Qz1aa7 Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qzf17 Qz1a3 Qzdea Qzd6c Qzf0b Qz5 Qz1d Qz162 Qzde9 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Lemma tracked_account (base:word 64) input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>runtime_tables_owning u bs tx msg fence first owns in
reached Qz1d.entry_call start root scope ->
reached root scope(function_body guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(returning_account_frame_k input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(runtime_msg_state_frame u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(owning_state_frame u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C) Fr;split;[exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(owning_heap_frame u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(cache_tracked_below base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C) Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(account_block_key_frame_k s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(cache_tri_optional_account_tables base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem get_account_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(cache_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz1ef0.

Module Qz1ef1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzedd Qzed7 Qz1cba Qz1cc4 Qzd62 Qzdff Qz2a5 Qze5 Qz45f Qz11fa Qz17 Qz90 Qzed6 Qz2ff Qzef9 Qz7e Qz51 Qz5 Qz67b Qz9fd Qze5f Qz13e9 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stack_ws_kept {F} stmt(s t:state 64 F)fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Kx).
Qed.

Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma cache_prefix_data (s t:state 64 F):
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep ((h & H & A & Cap & Low & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
assert(Ptr:forall p,heap_ptr_at s p ->heap_ptr_at t p)by(intros p P;unfold heap_ptr_at;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(cache_regions_frame s t h h ws item R (N.le_refl _) Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(cache_regions_fit s h ws item Low R c len Seg)as(_ & _ & End).
change(w2n heap_limit)with scratchStart in Cap;unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Max & _).
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout (Ptr hp P) Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply Keep.
exact(N.le_trans _ _ _ (lookup_layout_below s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.

Lemma cache_stack_phrase stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_prefix_data s t _ (stack_ws_kept stmt s t fuel r Check M Run Flow) D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End Qz1ef1.

Module Qz1ef2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz1cce Qz1ef0 Qz1ef1 Qz1cc4 Qzdb Qz3 Qz1cad Qz436 Qz22 Qz11f8 Qz1192 Qz45b Qz1c9a Qzf1e Qzf23 Qz11da Qz17 Qzdfe Qz13a3 Qz11d3 Qz2ff Qz60f Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz1d6a Qz1cd1 Qz1d Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.


Lemma cache_frame_eq {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal (@globals 64 _) Eq:globals y=globals x);reflexivity.
- rewrite(f_equal (@globals 64 _) Eq:globals y=globals x);reflexivity.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- intros a _;rewrite(f_equal (@memory 64 _) Eq:memory y=memory x);reflexivity.
Qed.

Theorem selfbalance_cache input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1d.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\ rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Cc & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Cc & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Cc & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qz1ef2.

Module Qz1ef3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import Qz1d6e Qzd62 Qz3 Qz2f5 Qz1 Qz2df Qzef8 Qz2d9 Qz1a85 Qz1bf Qze5 Qzd57 Qz45b Qz260 Qz17 Qz13a3 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz5 Qz9fd Qz1cd2 Qze5f Qzc Qz162.
Import Qz13e7.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Definition dispatch_return_frame {F}(x y:state 64 F):Prop:=
state_frame y=state_frame x \/
(mapped x /\memaddrs y=memaddrs x /\be y=be x /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
FLOOKUP(globals y)(builder_index_name true)=FLOOKUP(globals x)(builder_index_name true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P := (fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma rows_dispatch_words (s t:state 64 F) stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(rows_heap_step s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem rows_dispatch_call (Q:state 64 F->Prop)
(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)
(s t:state 64 F)(op:word 64) ev rec:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->P z /\Q z /\startup_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->P t /\Q t /\startup_stack t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & Qz & St).
split;[|exact(conj (Keep z (set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl) Qz)(startup_stack_data z (set_locals(locals s)z) ev rec eq_refl St))].
exact(rows_frame_step z (set_locals(locals s)z) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Qz & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+ right;destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(conj Mz(conj (eq_trans (f_equal (@memaddrs 64 _) End) D)(conj (eq_trans (f_equal (@be 64 _) End) B) _))).
rewrite(f_equal (@globals 64 _) End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);vm_compute;reflexivity.
+ intros a LowA;rewrite (f_equal (@memory 64 _) End:memory t=memory u);apply Words;lia.
- exact(startup_stack_data u t ev rec (f_equal (@memory_globals _) End)
(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(rows_frame_step u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(rows_dispatch_words entry u exception_fn _ (rows_frame_step z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End RowsDispatch.

Lemma placed_rows_dispatch {F} (Q:state 64 F->Prop)
(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y) main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
P y /\Q y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out /\Q out /\startup_stack out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(rows_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->P x /\Q x /\startup_stack x ev rec ->P y /\Q y /\startup_stack y ev rec).
{ intros x y SF (I & Qx & St);split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y (or_introl SF) _ Qx);intros;rewrite (f_equal (@memory 64 _) SF:memory y=memory x);reflexivity|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w op)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.

Lemma simple_rows_dispatch {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack ((ev,rec)::tail) ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
P y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
intros P Body Call.
refine(proj1(placed_rows_dispatch (fun _=>True) (fun _ _ _ _ I=>I) main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R & St);exact(conj R(conj Logic.I St)).
Qed.
End Qz1ef3.

Module Qz1ef4.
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

Import Parameters.
Import alignment.

Import Qzdb Qz3 Qz1 Qz161 Qzf7e Qz561 Qzf7d Qze1a Qz1162 Qzf7c Qze15 Qze1f Qz17 Qze39 Qze3d Qz9f8 Qz1168 Qz1a5a Qz9fa Qzd6c Qz5 Qz562 Qz9fd Qz162 Qz9f7 Qze1d Qz4b.
Import Qz116a Qz1163 Qzf11.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* A reusable layout with a null free-list head has the stronger
   allocation invariant required at the four read-mark fields. *)
Lemma null_pool {F}(s:state 64 F)tab nodes next live slots:
gas_cell s tab 72=Word(n2w 0) ->free_node_pool s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_ & Cell) & _ & Valid & _).
destruct slots as[|a rest];[reflexivity|].
change(gas_cell s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as <-.
inversion Valid as[|? ? ((Lo & _) & _) _];change(0<0)in Lo;lia.
Qed.

Lemma fresh_of_null {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->gas_cell s(table_address r)72=Word(n2w 0) ->
instance_ready s hp r.
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & pos & next & live & slots &
Lay & Head & Pool & Bal & Bound & Idx & Shape) Zero.
rewrite(null_pool _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> & Empty & _)|(Pos & root & tag & Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+ split;[exact(conj Lay Head)|exists root,live,tag;auto].
+ split;[exact Bound|].
unfold pool_balance in Bal;rewrite (proj2(N.eqb_neq (w2n pos) 0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.

Lemma fresh_linked_frontier {F}(s:state 64 F)hp r:
instance_ready s hp r ->linked_or_empty s r ->
root_known_empty s(table_address r) \/linked_fresh_frontier s r.
Proof.
intros(_ & _ & _ & C)[E|(pos & next & live & tag & slots & root & Pos & Row)];[now left|right].
pose proof Row as(_ & _ & Pool & _).
rewrite(null_pool _ _ _ _ _ _ (table_contents_free_head _ _ _ _ _ _ C) Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.




(* Follow the same setter execution independently of the catalog proof.
   The header address survives relocation, so no array identification is needed. *)
Theorem resident_read_null {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_read_key hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t(table_address r)72=Word(n2w 0).
Proof.
intros Fresh (Ready & Linked) Hp Al Lim Query M T K V Run.
destruct(fresh_linked_frontier s hp r Fresh Linked)as[Empty|Front].
- destruct(fresh_first_linked_set s t r hp value ret (proj2(proj2(proj2 Fresh))) Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)).
- destruct(public_set_preserves_resident_frontier s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)
as[(_ & pos & next & live & tag & root & _ & _ & _ & Pool & _)|
(nodes & order & stop & _ & _ & _ & pos & next & live & tag & root & _ & _ & _ & Pool & _)];
exact(proj2(proj1 Pool)).
Qed.

Theorem high_read_null {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key -> w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh (Ready & Shape) Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qz9fd.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qz9fd.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:separated_query tab(array_order a)(array_capacity a)key size)by(left;unfold key_above_table;exact(N.le_trans _ _ _ End0 (N.le_trans _ _ _ Lim High))).
destruct(fresh_linked_frontier s hp r Fresh Shape)as[Empty|(pos & frontier & live & tag & root & Pos & Row)].
{ destruct(fresh_first_linked_set s t r hp value ret (proj2(proj2(proj2 Fresh))) Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)). }
set(cap:=array_capacity a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base & Width & Wide & Min & Ak & An & Ao & End & Rep).
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(external_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qz9fd.table_stride r)(table_lanes r)cap frontier value key ret Rdy (proj1 Nx) AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)
as[Same|(ns & ord & New & _)].
+ exact(proj2(proj2(proj1 Same)72 _ (or_introl eq_refl))).
+ exact(proj2(proj2(proj1 New)72 _ (or_introl eq_refl))).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier [] cap).
{ intros _;unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag [] root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+ exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End Qz1ef4.

Module Qz1ef5.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz14be Qz66d Qz1ef4 Qz1a77 Qz14f1 Qz14d5 Qzdb Qz3 Qz1 Qz14e7 Qz15c1 Qz17 Qz18e8 Qz67e Qzefa Qzd6c Qz67b Qz9fd Qz162 Qz9f7 Qze1d Qz4b.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Definition mark_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\read_query hp r key.
Lemma mark_key_at {F}(s:state 64 F)dst key hp r:
mark_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\read_query hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Lemma mark_null {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
gas_cell t(table_address r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim [(Hi & Fit)|Q] M T K V Run.
- exact(high_read_null s t hp r key (Word value) ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(resident_read_null s t hp r key (Word value) ret Fresh Row H Al Lim Q M T K V Run).
Qed.

(* A linked read mark can use the general query proof. For a table
   outside rollback we can also use its fresh layout and a key stored
   entirely in an owned region. This includes the tx+24 storage mark. *)
Definition mark_support {F}(s:state 64 F)hp owns r key:Prop:=
(truncate_row s hp r /\read_query hp r key) \/
(instance_ready s hp r /\owned_query (table_bytes r) owns key).

Definition supported_mark {F}(s:state 64 F)owns dst key:Prop:=
forall hp r,heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
mark_support s hp owns r key.

Lemma linked_mark_support {F}(s:state 64 F)owns dst key:
mark_key s dst key ->supported_mark s owns dst key.
Proof. intros Mk h r H T R;left;exact(mark_key_at s dst key h r Mk H T R). Qed.

Lemma widen_mark {F}(s:state 64 F)hp (small large:word 64->N->Prop) r key:
(forall b n,small b n ->large b n) ->mark_support s hp small r key ->mark_support s hp large r key.
Proof.
intros Inc [L|(Strong & Fit & Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b & n & O & C);exists b,n;auto.
Qed.

Theorem mark_group_insert {F}(s t:state 64 F)hp owns r rows key value ret:
mark_support s hp owns r key ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros [ (R & J) | (R & Fit & Owned) ] G Ne Bounds H A Max M T K V Run.
- destruct(read_group_insert s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,query_words key(table_bytes r)x ->exists b n,other_segments owns rows b n /\contained_word b n x).
{ intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C). }
destruct(insert_block_row_with_reusable_peers s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.

Theorem mark_directory_insert {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
mark_support s hp owns dst key ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_ready s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_ready t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M T K V [(R & J)|(_ & Fit & Owned)] Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(read_directory_insert s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)
as(top & arrays & P & A & Span & _ & Final & Growth & New & Gr & Away & Words & Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(fresh_of_null t top _ (proj1 New)(mark_null s t hp dst key value rv Strong R (proj1 Dir) Al Limit J M T K V Run)).
- refine(mixed_insert_preserves_directory s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C).
Qed.
End Qz1ef5.

Module Qz1ef6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz6b5 Qzdb Qz3 Qzc30 Qz9fd Qz6b0 Qzd66 Qz889.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

(* Both marks update one row of the concatenated block and transaction
   tables. Describe the partition once, independently of array growth. *)
Definition mark_slot {F}(s:state 64 F)bs tx dst:Prop:=
gas_cell s bs 72=Word dst \/
exists spec,List.In spec tx_rows /\List.In(record_offset spec)[8;24;40;56] /\
gas_cell s tx(record_offset spec)=Word dst.

Lemma split_mark {F}(s:state 64 F)bs tx dst old fresh:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->mark_slot s bs tx dst ->
exists front item post,old++fresh=front++item::post /\table_address item=dst /\
(List.In item old \/exists i,List.In i[8;24;40;56] /\gas_cell s tx i=Word(table_address item)) /\
forall a,exists old' fresh',old'++fresh'=front++replace_arrays item a::post /\
(forall t:state 64 F,
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t tx)tx_rows fresh ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old' /\
List.Forall2(represents_block_row t tx)tx_rows fresh') /\
(forall r,List.In r old' ->r=replace_arrays item a \/List.In r old).
Proof.
intros Block Tx [D|(spec & Tin & Mut & D)].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & rest & E & ((_ & Slot) & _)).
change(gas_cell s bs 72=Word(table_address item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ left;rewrite E;apply in_elt.
+ intro a;exists(pre++replace_arrays item a::rest),fresh;split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[apply updated_row_bindings;now rewrite <-E|exact T].
* intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & rest & E & ((_ & Slot) & _)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ right;exists(record_offset spec);auto.
+ intro a;exists old,(pre++replace_arrays item a::rest);split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[exact B|apply updated_row_bindings;now rewrite <-E].
* auto.
Qed.
End Qz1ef6.

Module Qz1ef7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1ef4 Qz1a77 Qz6b5 Qz18ac Qz6b3 Qzdb Qz3 Qz1 Qz17 Qz15c4 Qzc30 Qzefa Qz1553 Qzd6c Qzf0b Qz67b Qz9fd Qzd65 Qz6b0 Qz162 Qzd66 Qz889 Qze1d Qz4b.
Import Qz1ef6.
Import Qz1ef5.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem mark_tables {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Supported ArgD Key Val Run.
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & target & post & Rows & Di & _ & Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence) Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(mark_group_insert s t hp owns target (front++tail) key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
destruct(Replace arrays)as(os & fs & New & Bind & _).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(os++fs)++warm=front++replace_arrays target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz1ef7.

Module Qz1ef8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1ef4 Qz1a77 Qz1ef5 Qz1ef7 Qz1a42 Qz6b5 Qz18ac Qz13e7 Qzd62 Qz14f1 Qz14f3 Qz1550 Qz1514 Qz6b3 Qzdb Qz3 Qz2a5 Qz1 Qzd68 Qz46 Qzd64 Qz17 Qz15c4 Qzc30 Qzd63 Qzefa Qz1553 Qzd6c Qz67b Qz9fd Qzd65 Qz6b0 Qz162 Qz9f7 Qzd66 Qz889 Qz1444.
Import Qz1ef6.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem mark_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(mark_tables s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(widen_mark s hp owns extended item key (fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence) RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(mark_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit (Strong item Item WhichItem)
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End Qz1ef8.

Module Qz1ef9.
Import Qz1a4b Qz1a4a Qz1a49 Qz436.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import Qz993 Qzd6b Qz1a55 Qz1a77 Qz1ef8 Qz1ef5 Qz1ef7 Qz1a6b Qzd62 Qzdb Qz3 Qz1 Qzd68 Qz46 Qzd64 Qz183 Qz17 Qz19a2 Qz1aa4 Qzd63 Qz50 Qz5 Qz67b Qz9fd Qz1a40 Qz6b0 Qz1599 Qz162 Qz1175 Qz889 Qze1d.
Import Qz1ef6 Qz994 Qz1aa8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_read_set_supported {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
mark_slot s bs tx tab ->
supported_mark s (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(mark_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns
(fun b len O=>O) M Pair Slot Target T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.


Theorem beacon_read_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
mark_slot s bs tx tab ->
mark_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(beacon_read_set_supported head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot (linked_mark_support s _ tab key Mark)).
Qed.

Lemma tx_read_target {F}phase(s:state 64 F)tx key hp:
heap_ptr_at s hp ->aligned 3 hp ->account_key_phase phase s tx key ->
exists tab,leaf_table_slot s tx 8 tab /\mark_key s tab key.
Proof.
intros Hp Al [((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(table_address r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exact(read_query_phase phase s hp r key R Al Q).
Qed.

Theorem beacon_account_mark {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_key_phase phase s tx key ->has_word s(strlit name)key ->
evaluate(mark_read_call 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(tx_read_target phase s tx key hp H A Ready)as(tab & Slot & Target).
destruct(returning_mark_read s t 8 name tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 8=Word tab)by(change(gas_cell(state_frame en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_intror(ex_intro _ (Build_record_table 8 20 24 32)(conj (or_introl eq_refl)(conj (or_introl eq_refl) SlotE)))) TargetE T Key V Body).
Qed.

Lemma block_read_target {F}(s:state 64 F)bs key hp:
heap_ptr_at s hp ->aligned 3 hp ->account_block_key s bs key ->
exists tab,leaf_table_slot s bs 72 tab /\mark_key s tab key.
Proof.
intros Hp Al [((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(table_address r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exact(read_query_phase true s hp r key R Al Q).
Qed.

Theorem beacon_block_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_introl SlotE) TargetE T Key V Body).
Qed.
End Qz1ef9.

Module Qz1efa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import Qz993 Qz1a55 Qz1a77 Qz1ef5 Qz1ef7 Qz1a6b Qz1ef9 Qzdb Qz1 Qz1155 Qz17 Qz50 Qz5 Qz9fd Qz6b0 Qz162 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_code_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->linked_code_cache s tx key ->has_word s(strlit "k")key ->
evaluate(mark_read_call 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before (h & item & P & Slot & Tr & Width & Bound) K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst h.
set(tab:=table_address item)in *.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(read_query_phase true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(returning_mark_read s t 40 "k" tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 40=Word tab)by(change(gas_cell(state_frame en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & Ptr & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_intror(ex_intro _ (Build_record_table 40 52 56 8)(conj (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj (or_intror(or_intror(or_introl eq_refl))) SlotE)))) TargetE T Key V Body).
Qed.
End Qz1efa.

Module Qz1efb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz993 Qzd6b Qz1a92 Qz1a87 Qzd62 Qzdb Qz3 Qz1 Qz16f4 Qz46 Qz17 Qz1aa4 Qzf17 Qz50 Qzd6c Qz5 Qz67b Qz6b0 Qz162 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(message_table_regions bs pl rows n bo arr tx log builder fence first).

Definition query_effect (s t:state 64 F):Prop:=
RM t /\memaddrs t=memaddrs s /\be t=be s /\
(forall off,List.In off [16;32;48;64] ->gas_cell t tx off=gas_cell s tx off) /\
forall hp,heap_ptr_at s hp ->mutable_cells s t tx hp.

Lemma query_trans (s u t:state 64 F):query_effect s u ->query_effect u t ->query_effect s t.
Proof.
intros(R & D & B & Slots & P)(T & Dt & Bt & St & Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj (fun i I=>eq_trans(St i I)(Slots i I)) _)))).
pose proof R as(h & _ & _ & _ & H & _).
intros hp Ptr;exact(mutable_append s u t bs pl rows n bo arr tx log builder msg fence first hp h (P hp Ptr)D B Slots R H (Q h H)).
Qed.

Lemma query_frame (s t:state 64 F):RM s ->state_frame t=state_frame s ->query_effect s t.
Proof.
intros R E.
refine(conj(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)
(conj(f_equal (@memaddrs 64 F)E)(conj(f_equal (@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>gas_cell x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma query_from_words (s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall hp,heap_ptr_at s hp ->mutable_cells s t tx hp) ->query_effect s t.
Proof.
intros(h & _ & _ & _ & _ & _ & _ & _ & F0 & F1 & F2 & F3 & _) R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold gas_cell;apply Keep;unfold contained_word.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
Qed.

Lemma query_heap_words (s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->query_effect s t.
Proof.
intros R T H D B Keep.
apply(query_from_words s t R T D B).
- destruct R as(q & _ & _ & _ & P & _ & _ & A & C & E & G & J & _).
pose proof(heap_fold s hp q H P)as Eq;subst q.
intros a L;unfold contained_word in L;apply Keep;lia.
- intros q P;pose proof(heap_fold s hp q H P)as Eq;subst q.
exact(mutable_heap_words s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.

Lemma query_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
query_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[apply(query_from_words s t R T D B)|exact K].
- intro addr;exact(owning_transaction_read_mark_owned s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run tx 72 addr (or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(tx_mark_mutable s t bs tx msg fence first owns hp (Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run (or_introl eq_refl)).
Qed.

Lemma query_block_mark (s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
query_effect s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(query_from_words s t R T D B).
- intro addr;exact(owning_block_read_mark_owned s t bs tx msg fence first owns ret R M Run tx 72 addr
(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(block_mark_mutable s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End Qz1efb.

Module Qz1efc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz993 Qz2a0 Qz1a55 Qz1efb Qz1a6b Qz1ef9 Qz9b7 Qzd62 Qz3 Qz1 Qz17 Qz1aa8 Qz1aa4 Qze93 Qz1aaa Qz2ff Qzcfa Qz7e Qz50 Qzd6c Qzf0b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first.
Lemma mark_message (s:state 64 F):G s ->RM s.
Proof.
intros A;exact(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 A))).
Qed.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.

Lemma catalog_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->G s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(beacon_block_mark head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value
Mm Start (account_block_key_frame_k s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit (Witness before done_ ret AtWitness (Move marked before Next W) Read)).
Qed.

Lemma catalog_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->G s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(mark_message s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
pose proof(beacon_account_mark true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(mark_message mark B)as Rm.
pose proof(beacon_account_mark false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) AddrM MarkM)as C.
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(catalog_block marked last key value AtBlock C BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End Qz1efc.

Module Qz1efd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz993 Qzdf9 Qz464 Qz2a0 Qz1efa Qz1a86 Qz1d6f Qz1efc Qz1a55 Qz1a6b Qzdb Qz3 Qz1 Qz159 Qz17e Qz46 Qzdf8 Qzcfe Qz1155 Qz17 Qz19b1 Qz4d0 Qz19a2 Qza4 Qz63 Qz2ff Qz196 Qz51 Qze6e Qzcfd Qz5 Qz9ec Qz1175 Qz1a2 Qz4b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=block_key_address bs.

Lemma key_catalog (s t:state 64 F):
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(beacon_key_buffer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52
M Pair RM Low ltac:(lia) L ltac:(lia) ltac:(right;lia) _ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply W;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.

Lemma catalog_operand (s t:state 64 F):mapped s ->operand_heap s t ->G s ->G t.
Proof.
intros M (Eq & D & B & W).
apply(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B);
[intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.

Theorem beacon_code_getter(s t:state 64 F)ret:
G s ->linked_code_cache s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(catalog_operand s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(catalog_operand s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))))). }
assert(Ce:linked_code_cache en tx kb)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(storage_key_range entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(key_catalog entry z Me (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre) PL Lo Hi After O BA Low Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx kb)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx kb)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(beacon_code_mark head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck) Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(catalog_operand mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End Qz1efd.

Module Qz1efe.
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
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Theorem journal_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log journal_bytes)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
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
End Qz1efe.

Module Qz1eff.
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
Import Qzc2d Qz1a42 Qz6b5 Qz13e7 Qz6b3 Qzd57 Qzdd9 Qz1efe Qz17 Qzefa Qz18a1 Qzdea Qzd6c Qz67b Qz9fd Qz1a40 Qz162 Qz9f7 Qzd66 Qz889 Qz1444 Qz4b.
Open Scope N_scope.

Import alignment.
Theorem beacon_journal_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->owns log journal_bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(reserved_tables_across_journal s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0 & old & fresh & warm & H0 & _ & _ & _ & TxFit & FM & MF & FH & _ & _ & B & T & _ & Gr & _).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as <-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as <-.
split;[exact(journal_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor (w2n fence) hp top M Cat Ptr Stop
(proj1 Span) ltac:(lia) Before After IdxLo FloorLo Accounts (Names false) Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:instance_ready t top st).
{ destruct Rst as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live (proj1 Span) W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp st b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(runtime_group_data_frame s t hp top owns _ Gr (proj1 Span) Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r b len a I Seg [L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(reusable_rows_unique t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(reusable_rows_unique t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End Qz1eff.
