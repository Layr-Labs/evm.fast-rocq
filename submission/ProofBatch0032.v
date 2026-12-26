From Candidate Require Import ProofBatch0004 ProofBatch0005 ProofBatch0000 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0029 ProofBatch0016 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0018 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0001 ProofBatch0015 ProofBatch0019 ProofBatch0022 ProofBatch0024 ProofBatch0011 ProofBatch0012 ProofBatch0013 ProofBatch0025.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz400.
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
Import Qz3fb Qz3fc Qz3fe.
Import Qz3ff Qzb1 Qz22.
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
End Qz400.

Module Qz401.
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
End Qz401.

Module Qz402.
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
End Qz402.

Module Qz403.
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
Import Qz401 Qz402.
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
End Qz403.

Module Qz404.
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
Import Qz3e2.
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
End Qz404.

Module Qz405.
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
End Qz405.

Module Qz406.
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
End Qz406.

Module Qz407.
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
End Qz407.

Module Qz408.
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
End Qz408.

Module Qz409.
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
Import Qz2c1 Qz3d4 Qz9c Qz3e2 Qz9d.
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
End Qz409.

Module Qz40a.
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
Import Qz407 Qz3d4 Qz409.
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
End Qz40a.

Module Qz40b.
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
End Qz40b.

Module Qz40c.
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
Import Qz3e9 Qz3df Qz3e3 Qz400.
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
End Qz40c.

Module Qz40d.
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
Import Qz3e9 Qz3df Qz3e3 Qz400.
Import Qz40c Qz3ec Qz3e6.
Theorem measured_leaf_payload {F} (s t:state 64 F) node clen cf value vlen vf:
code s=guest_table ->has_word s(strlit "k")(n2w 1) ->has_word s(strlit "node")node ->
has_word s(strlit "clen")clen ->eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->
eval s leaf_value_ptr=Some(ValWord value) ->eval s leaf_value_length=Some(ValWord vlen) ->first_at s value vlen vf ->
evaluate(measure_compact_tail,s)=(None,t) ->
has_word t payload_key(n2w(string_width clen cf+string_width vlen vf)) /\memory_globals t=memory_globals s.
Proof.
intros C K Node Len First P V Read Run.
split;[|exact(measure_tail_readonly s t None C Run)].
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & A & L & Call & Store & ->).
cbn [extra.OPT_MMAP] in A;rewrite First in A;change(eval s (Var Local(strlit "clen"))=Some(ValWord clen)) in Len;
rewrite Len in A;injection A as <-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh))) in L.
rewrite C in L;pose proof(bytes_measure_readonly _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Call) as Data.
pose proof(f_equal fst Data) as Mem;change(memory z=memory s) in Mem.
pose proof(evaluate_invariants _ _ _ _ Call) as (Dom & _ & Endian & _).
destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ measured_lookup_1 L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Binds:has_word entry(strlit "first_byte")cf /\has_word entry(strlit "n")clen).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(exact_bytes_measure entry z clen cf val C (proj2 Binds)(proj1 Binds) Call) as ->.
destruct(seq_done _ _ _ _ Store) as (assigned & Assign & Arm).
destruct(assignment_state _ _ _ _ Assign) as (v & Ev & ->).
cbn [eval set_var set_locals locals] in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as <-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st) in Arm end.
assert(Keys:has_word cur(strlit "k")(n2w 1) /\has_word cur(strlit "node")node /\has_word cur payload_key(n2w(string_width clen cf))).
{ unfold cur,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Kind & Nd & Payload).
rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Kind in Arm;change(evaluate(leaf_value_sum,cur)=(None,last)) in Arm.
assert(Fld:forall i,eval cur(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s cur node _ Node Nd Dom);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at cur value vlen vf) by(apply(first_at_frame s cur _ _ _ Dom Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact Read]).
apply leave_word;[discriminate|exact(exact_leaf_value_sum cur last _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C)
Payload (eq_trans(Fld 48) P) (eq_trans(Fld 56) V) Fir Arm)].
Qed.
End Qz40d.

Module Qz40e.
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
Import Qz3e9 Qz3df Qz3e3 Qz400.
Import Qz40c Qz3ec Qz3e6.
Theorem measured_extension_payload {F} (s t:state 64 F) clen cf:
code s=guest_table ->has_word s(strlit "k")(n2w 2) ->has_word s(strlit "clen")clen ->
eval s(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord cf) ->
evaluate(measure_compact_tail,s)=(None,t) ->
has_word t payload_key(n2w(string_width clen cf)) /\memory_globals t=memory_globals s.
Proof.
intros C K Len First Run.
split;[|exact(measure_tail_readonly s t None C Run)].
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & A & L & Call & Store & ->).
cbn [extra.OPT_MMAP] in A;rewrite First in A;change(eval s (Var Local(strlit "clen"))=Some(ValWord clen)) in Len;
rewrite Len in A;injection A as <-.
change(lookup_code(code s)(strlit "rlp_bytes_encoded_len")[ValWord cf;ValWord clen]=Some(pc,(ls,sh))) in L.
rewrite C in L;pose proof(bytes_measure_readonly _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Call) as Data.
pose proof(f_equal fst Data) as Mem;change(memory z=memory s) in Mem.
pose proof(evaluate_invariants _ _ _ _ Call) as (Dom & _ & Endian & _).
destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ measured_lookup_1 L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Binds:has_word entry(strlit "first_byte")cf /\has_word entry(strlit "n")clen).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
pose proof(exact_bytes_measure entry z clen cf val C (proj2 Binds)(proj1 Binds) Call) as ->.
destruct(seq_done _ _ _ _ Store) as (assigned & Assign & Arm).
destruct(assignment_state _ _ _ _ Assign) as (v & Ev & ->).
cbn [eval set_var set_locals locals] in Ev;rewrite FLOOKUP_UPDATE in Ev;injection Ev as <-.
lazymatch type of Arm with evaluate(_,?st)=_=>set(cur:=st) in Arm end.
assert(Keys:has_word cur(strlit "k")(n2w 2) /\has_word cur payload_key(n2w(string_width clen cf))).
{ unfold cur,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Kind & Payload).
rewrite evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite Kind in Arm;change(evaluate(panLang.Skip,cur)=(None,last)) in Arm.
rewrite evaluate_eqn in Arm;injection Arm as <-;apply leave_word;[discriminate|exact Payload].
Qed.
End Qz40e.

Module Qz40f.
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
Import Qz3e9 Qz3df Qz3e3 Qz400.
Import Qz40c Qz3e6.
Import Qz3ec Qz3ea Qz40d Qz40e.
Definition observed_first (n raw:word64):word64:=if (n2w 0<+n)%w then raw else n2w 0.
Lemma observed_width n raw:string_width n(observed_first n raw)=string_width n raw.
Proof.
unfold observed_first;destruct((n2w 0<+n)%w) eqn:Pos;[reflexivity|].
unfold string_width,bare_octet;destruct(bool_decide(n=n2w 1)) eqn:IsOne;[apply bool_decide_spec in IsOne;subst;discriminate|reflexivity].
Qed.
Theorem compact_pair_observations {F} (s t:state 64 F) dst n:
mapped s ->has_word s(strlit "cbuf")dst ->has_word s(strlit "nlen")n ->
w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(compact_length_pair,s)=(None,t) ->
exists mid clen raw,evaluate(compact_encode_call,s)=(None,mid) /\evaluate(measure_compact_tail,mid)=(None,t) /\
has_word mid(strlit "clen")clen /\w2n clen<=heapEnd+2 /\eval mid(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\
unchanged_around_bytes s mid(w2n dst)(w2n n/2+2) /\ first_at mid dst clen(observed_first clen raw).
Proof.
intros M Buf Len Fit Space E;destruct(seq_done _ _ _ _ E) as (mid & Compact & Tail).
destruct(compact_sets_length _ _ _ M Compact) as (clen & Cl & Bound).
assert(B:has_word mid(strlit "cbuf")dst) by(unfold has_word;rewrite(framed_sound(strlit "cbuf") compact_encode_call eq_refl _ _ _ Compact Logic.I);exact Buf).
pose proof Tail as Tmp;destruct(normal_bind _ _ _ _ _ _ _ Tmp) as (vs & pc & ls & rt & val & z & fin & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval mid(LoadByte(Var Local(strlit "cbuf")))) as [v|] eqn:Read;[|discriminate].
cbn [eval] in Read;rewrite B in Read;cbn [ValWord] in Read;destruct(mem_load_byte _ _ _ _) as [b|] eqn:Byte;[|discriminate];injection Read as <-.
exists mid,clen,(w2w b);split;[exact Compact|split;[exact Tail|split;[exact Cl|split;[exact Bound|split]]]].
- cbn [eval];rewrite B;cbn [ValWord];rewrite Byte;reflexivity.
- split;[exact(compact_call_range s mid dst n (proj1 M) Buf Len Fit Space Compact)|].
unfold first_at,observed_first;destruct((n2w 0<+clen)%w);[cbn [eval ValWord];rewrite Byte|];reflexivity.
Qed.
End Qz40f.

Module Qz410.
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
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Theorem prepared_compact_measure {F} (s t:state 64 F) hp node kind:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")kind ->evaluate(extend_prepare,s)=(None,t) ->
exists (enc last:state 64 F) clen raw, mapped enc /\has_word enc(strlit "node")node /\has_word enc(strlit "k")kind /\
has_word enc(strlit "clen")clen /\eval enc(LoadByte(Var Local(strlit "cbuf")))=Some(ValWord raw) /\
evaluate(measure_compact_tail,enc)=(None,last) /\
(forall a,outside_compact_heap hp a ->memory enc a=memory s a) /\be enc=be s /\
has_word t(strlit "cbuf")hp /\has_word t(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
first_at t hp clen(observed_first clen raw) /\forall val,has_word last payload_key val ->has_word t payload_key val.
Proof.
intros Map Hp Fit Node Kind Run;pose proof(proj1 Map) as Code.
destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
destruct(scalar_load_word _ _ _ Read) as (nw & ->).
destruct(seq_done _ _ _ _ R1) as (allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(reserve_compact,entry)=(None,allocated)) in Alloc.
assert(Nlen:has_word entry(strlit "nlen")nw) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(reserved_compact entry allocated hp nw Code Hp Fit Nlen Alloc) as (Buf & Same & Space & Nfit).
destruct(normal_decl _ _ _ _ _ _ R2) as (leaf & last & _ & R3 & ->).
destruct(seq_done _ _ _ _ R3) as (mid & Mark & Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st) in *;set(mark:=p) in * end.
assert(CodeA:code allocated=guest_table) by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc) Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst (read_only_sound _ Qza2.no_reads_sound mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark) CodeA).
assert(Bm:has_word mid(strlit "cbuf")hp).
{ unfold has_word;rewrite(framed_sound(strlit "cbuf") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:has_word mid(strlit "nlen")nw).
{ unfold has_word;rewrite(framed_sound(strlit "nlen") mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(framed_sound(strlit "nlen") reserve_compact eq_refl _ _ _ Alloc I);exact Nlen. }
assert(Am:mapped allocated) by(exact(mapped_preserved _ entry allocated _ Alloc Map)).
assert(Mm:mapped mid) by(exact(mapped_preserved _ flag_entry mid _ Mark Am)).
destruct(compact_pair_observations mid last hp nw Mm Bm Nm Nfit ltac:(pose proof(w2n_lt heap_limit);lia) Pair) as
(encoded & clen & raw & Compact & Measure & Cl & Bound & Byte & Range & Obs).
assert(Me:mapped encoded) by(exact(mapped_preserved _ _ _ _ Compact Mm)).
assert(Keep:forall key w, key<>strlit "isl" ->key<>strlit "nlen" ->framed key reserve_compact=true ->framed key mark=true ->framed key compact_encode_call=true ->has_word s key w ->has_word encoded key w).
{ intros key w I N A B C H;unfold has_word;rewrite(framed_sound key _ C _ _ _ Compact Logic.I),(framed_sound key _ B _ _ _ Mark Logic.I).
unfold flag_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite(framed_sound key _ A _ _ _ Alloc Logic.I);unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Benc:has_word encoded(strlit "cbuf")hp) by(unfold has_word;rewrite(framed_sound(strlit "cbuf") compact_encode_call eq_refl _ _ _ Compact Logic.I);exact Bm).
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE1 & _);pose proof(evaluate_invariants _ _ _ _ Mark) as (_ & _ & BE2 & _);
pose proof(evaluate_invariants _ _ _ _ Compact) as (_ & _ & BE3 & _);change(be allocated=be s) in BE1;change(be mid=be allocated) in BE2.
pose proof(evaluate_invariants _ _ _ _ Measure) as (Dlast & _ & BElast & _).
pose proof(f_equal fst(measure_tail_readonly encoded last None (proj1 Me) Measure)) as Data;change(memory last=memory encoded) in Data.
exists encoded,last,clen,raw;split;[exact Me|split;[exact(Keep (strlit "node") node ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl eq_refl Node)|split;[exact(Keep (strlit "k") kind ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl eq_refl Kind)|]]].
split;[exact Cl|split;[exact Byte|split;[exact Measure|split]]].
- intros a Outside;rewrite Range;[rewrite Mem;exact(f_equal(fun m=>m a)Same)|unfold outside_compact_heap in Outside;lia].
- split;[congruence|split].
+ do 2 (apply leave_word;[discriminate|]);unfold has_word;rewrite(framed_sound(strlit "cbuf") measure_compact_tail eq_refl _ _ _ Measure Logic.I);exact Benc.
+ split;[do 2 (apply leave_word;[discriminate|]);unfold has_word;rewrite(framed_sound(strlit "clen") measure_compact_tail eq_refl _ _ _ Measure Logic.I);exact Cl|split;[exact Bound|split]].
* apply(first_at_frame encoded last _ _ _ Dlast BElast);[rewrite Data;reflexivity|exact Obs].
* intros val H;do 2(apply leave_word;[discriminate|]);exact H.
Qed.
End Qz410.

Module Qz411.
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
Import Qz3e9 Qz3df Qz3e3 Qz400.
Import Qz40c.
Import Qz3ec Qz3ea Qz40d Qz40e.
Import Qz3e0 Qz3e7 Qz3e6 Qz3e5.
Theorem begin_compact_path {F} (s t:state 64 F) fr node kind ret:
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord kind) ->
(kind=n2w 1 \/kind=n2w 2) ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists entry mid last:state 64 F,evaluate(extend_prepare,entry)=(None,mid) /\evaluate(begin_stores,mid)=(Some(panSem.Return ret),last) /\
memory t=memory last /\memory entry=memory s /\globals entry=globals s /\memaddrs entry=memaddrs s /\be entry=be s /\code entry=code s /\
has_word entry(strlit "node")node /\has_word entry(strlit "k")kind /\has_word mid(strlit "fr")fr /\globals t=globals last.
Proof.
intros Fr Node Tag Which E;destruct(returned_decl _ _ _ _ _ _ _ E) as (tag & u & Read & A & ->).
change(eval s begin_tag=Some tag) in Read;rewrite Tag in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ A) as (x & v & [= <-] & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (y & z & [= <-] & C & ->).
destruct(returned_decl _ _ _ _ _ _ _ C) as (zz & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry(strlit "k")kind) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).

lazymatch type of Run with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after p _ _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Run) as (mid & Prepare & Stores) end.
assert(Frame:has_word entry(strlit "fr")fr) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr).
assert(Fm:has_word mid(strlit "fr")fr) by(unfold has_word;lazymatch type of Prepare with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "fr") p eq_refl _ _ _ Prepare I);exact Frame end).
rewrite evaluate_eqn in Prepare;cbn [evaluate_body eval] in Prepare;rewrite K in Prepare.
assert(Prep:evaluate(extend_prepare,entry)=(None,mid)) by(destruct Which as [->| ->];exact Prepare).
exists entry,mid,last;split;[exact Prep|split;[exact Stores|]];repeat split;try reflexivity;try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node.
Qed.
End Qz411.

Module Qz412.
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
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Theorem prepared_extension_width {F} (s t:state 64 F) hp node:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->evaluate(extend_prepare,s)=(None,t) ->
exists clen cf,has_word t(strlit "cbuf")hp /\has_word t(strlit "clen")clen /\
w2n clen<=heapEnd+2 /\first_at t hp clen cf /\has_word t payload_key(n2w(string_width clen cf)).
Proof.
intros M Hp Fit Node K Run;destruct(prepared_compact_measure s t hp node _ M Hp Fit Node K Run) as
(enc & last & clen & raw & Me & Ne & Ke & Cl & Byte & Tail & Keep & BE & Buf & Len & Bound & First & Payload).
exists clen,(observed_first clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite observed_width;exact(proj1(measured_extension_payload enc last clen raw (proj1 Me) Ke Cl Byte Tail)).
Qed.
Theorem prepared_leaf_width {F} (s t:state 64 F) hp node value vlen vf:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->eval s(leaf_field 48)=Some(ValWord value) ->
eval s(leaf_field 56)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall a,In a [(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->outside_compact_heap hp a) ->
evaluate(extend_prepare,s)=(None,t) ->
exists clen cf,has_word t(strlit "cbuf")hp /\has_word t(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
first_at t hp clen cf /\has_word t payload_key(n2w(string_width clen cf+string_width vlen vf)).
Proof.
intros M Hp Fit Node K V L Vf Sep Run;destruct(prepared_compact_measure s t hp node _ M Hp Fit Node K Run) as
(enc & last & clen & raw & Me & Ne & Ke & Cl & Byte & Tail & Keep & BE & Buf & Len & Bound & First & Payload).
assert(D:memaddrs enc=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,In i [48;56] ->eval enc(leaf_field i)=eval s(leaf_field i)).
{ intros i H;apply(leaf_field_frame s enc node i Node Ne D);apply Keep,Sep;left;destruct H as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at enc value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Positive;[|unfold first_at in *;rewrite Positive in *;exact Vf].
apply(first_at_frame s enc _ _ _ D BE);[apply Keep,Sep;right;auto|exact Vf]. }
exists clen,(observed_first clen raw);split;[exact Buf|split;[exact Len|split;[exact Bound|split;[exact First|]]]].
apply Payload;rewrite observed_width;exact(proj1(measured_leaf_payload enc last node clen raw value vlen vf (proj1 Me) Ke Ne Cl Byte (eq_trans(Field 48 ltac:(cbn;auto)) V)(eq_trans(Field 56 ltac:(cbn;auto)) L) Fir Tail)).
Qed.
End Qz412.

Module Qz413.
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
Import Qz3df Qzc4 Qz136 Qzd5.
Import Qz3e0 Qz9c Qzb4.
Theorem measured_frame_stores {F} (s t:state 64 F) fr compact clen payload ret:
has_word s(strlit "fr")fr ->has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->has_word s payload_key payload ->
evaluate(begin_stores,s)=(Some(panSem.Return ret),t) ->
memory t(fr+n2w 24)%w=panSem.Word compact /\memory t(fr+n2w 32)%w=panSem.Word clen /\memory t(fr+n2w 40)%w=panSem.Word payload /\
forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E.
destruct(return_after_store _ _ _ _ _ _ E) as (u & A & E1).
destruct(return_after_store _ _ _ _ _ _ E1) as (v & B & E2).
destruct(return_after_store _ _ _ _ _ _ E2) as (z & C & Ret).
pose proof(return_zero_state _ _ _ Ret) as ->.
assert(Lu:locals u=locals s) by(lazymatch type of A with evaluate(?p,_)=_=>apply fmap_eq_flookup;intro k;exact(framed_sound k p eq_refl s u None A I) end).
assert(Lv:locals v=locals s) by(lazymatch type of B with evaluate(?p,_)=_=>rewrite <-Lu;apply fmap_eq_flookup;intro k;exact(framed_sound k p eq_refl u v None B I) end).
assert(Fu:has_word u(strlit "fr")fr) by(unfold has_word;rewrite Lu;exact Fr).
assert(Fv:has_word v(strlit "fr")fr) by(unfold has_word;rewrite Lv;exact Fr).
assert(L:has_word u(strlit "clen")clen) by(unfold has_word;rewrite Lu;exact Len).
assert(P:has_word v payload_key payload) by(unfold has_word;rewrite Lv;exact Pay).
destruct(stored_word s u _ (Var Local(strlit "cbuf")) _ compact (increment_eval s _ fr (n2w 24) Fr) Buf A) as (_ & CA & OtherA).
destruct(stored_word u v _ (Var Local(strlit "clen")) _ clen (increment_eval u _ fr (n2w 32) Fu) L B) as (_ & CB & OtherB).
destruct(stored_word v z _ (Var Local(strlit "payload")) _ payload (increment_eval v _ fr (n2w 40) Fv) P C) as (_ & Cell & OtherC).
change(memory (empty_locals z)) with(memory z).
assert(D:forall i j,i<64 ->j<64 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J Ne Same;apply Ne;eapply offset_equal;[change(dimword 64) with 18446744073709551616;lia|change(dimword 64) with 18446744073709551616;lia|exact Same]. }
split;[rewrite OtherC,OtherB by(apply D;lia);exact CA|split;[rewrite OtherC by(apply D;lia);exact CB|split;[exact Cell|]]].
intros a D1 D2 D3;rewrite OtherC,OtherB,OtherA by assumption;reflexivity.
Qed.
End Qz413.

Module Qz414.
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
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413 Qz3e0.
Definition initial_value_width {F} (s:state 64 F) (kind node hp:word64)(extra:N):=
(kind=n2w 2 /\extra=0) \/(kind=n2w 1 /\exists value vlen vf,
eval s(leaf_field 48)=Some(ValWord value) /\eval s(leaf_field 56)=Some(ValWord vlen) /\first_at s value vlen vf /\
(forall a,In a [(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->outside_compact_heap hp a) /\extra=string_width vlen vf).
Theorem initialize_measured_node {F} (s t:state 64 F) fr node hp kind extra ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord kind) ->
initial_value_width s kind node hp extra ->
(forall i,In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w) ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists clen cf,memory t(fr+n2w 24)%w=panSem.Word hp /\memory t(fr+n2w 32)%w=panSem.Word clen /\
memory t(fr+n2w 40)%w=panSem.Word(n2w(string_width clen cf+extra)) /\w2n clen<=heapEnd+2 /\first_at t hp clen cf /\
forall a,outside_compact_heap hp a ->(forall i,In i[24;32;40] ->a<>(fr+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr Node Tag Src Sep Run.
assert(Which:kind=n2w 1 \/kind=n2w 2) by(destruct Src as [[? _]|[? _]];auto).
destruct(begin_compact_path s t fr node kind ret Fr Node Tag Which Run) as (entry & mid & last & Prepare & Stores & Out & Mem & G & D & BE & C & N & K & Fm & Gout).
assert(Me:mapped entry) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(rewrite G;exact Hp).
assert(W:exists clen cf,has_word mid(strlit "cbuf")hp /\has_word mid(strlit "clen")clen /\w2n clen<=heapEnd+2 /\
first_at mid hp clen cf /\has_word mid payload_key(n2w(string_width clen cf+extra))).
{ destruct Src as [[-> ->]|[-> (value & vl & vf & Ptr & Len & First & Away & ->)]].
- destruct(prepared_extension_width entry mid hp node Me He Fit N K Prepare) as (cl & fb & A & B & H & Fi & P).
exists cl,fb;rewrite N.add_0_r;auto 6.
- assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node _ Node N D);rewrite Mem;reflexivity).
assert(Fir:first_at entry value vl vf) by(apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
exact(prepared_leaf_width entry mid hp node value vl vf Me He Fit N K (eq_trans(Field 48)Ptr)(eq_trans(Field 56)Len) Fir Away Prepare). }
destruct W as (clen & cf & Buf & Cl & Bound & First & Payload).
destruct(measured_frame_stores mid last fr hp clen _ ret Fm Buf Cl Payload Stores) as (StoreBuf & StoreLen & StorePay & Other).
exists clen,cf;rewrite Out;split;[exact StoreBuf|split;[exact StoreLen|split;[exact StorePay|split;[exact Bound|split]]]].
- pose proof(evaluate_invariants _ _ _ _ Run) as (Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Prepare) as (Dm & _ & Bm & _).
apply(first_at_frame mid t _ _ _ ltac:(congruence) ltac:(congruence));[rewrite Out;apply Other;apply Sep;cbn;auto|exact First].
- intros a Away Sites;rewrite Other by(apply Sites;cbn;auto);rewrite(prepared_key_footprint entry mid hp (proj1 Me) He Fit Prepare a Away),Mem;reflexivity.
Qed.
End Qz414.

Module Qz415.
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
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz112 Qzd7 ProtectedGlobal.
Definition after_compact_reservation:=match extend_prepare with Dec _ _ _ (Seq _ p)=>p|_=>panLang.Skip end.
Example after_reserve_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)after_compact_reservation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma compact_reservation_frontier {F} (s t:state 64 F) hp fp sp n:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "nlen")n ->
evaluate(reserve_compact,s)=(None,t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n heap_limit.
Proof.
intros C P Ord Nn E;destruct(assignment_call _ _ _ _ _ E) as (vs & b & ls & rt & val & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
change(lookup_code(code s)(strlit "alloc")[ValWord(compact_size_word n)]=Some(b,(ls,rt))) in L.
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ C P Ord L Run) as (-> & Room & Ptrs & Ordered & _).
set(next:=Qz9b.heap_next hp(compact_size_word n)) in *;exists next;split;[exact(proj1 Ptrs)|].
destruct Ord as (_ & _ & _ & _ & _ & Ah & _);destruct Ordered as (_ & High & _ & _ & _ & An & _).
apply aligned_iff in Ah,An;change(w2n hp mod 8=0) in Ah;change(w2n next mod 8=0) in An.
rewrite compact_size_nat in Room;change(w2n heap_limit) with scratchStart;lia.
Qed.
Theorem prepared_heap_frontier {F} (s t:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->evaluate(extend_prepare,s)=(None,t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n heap_limit.
Proof.
intros M P Ord Run;destruct(normal_decl _ _ _ _ _ _ Run) as (n & u & Read & R1 & ->).
destruct(scalar_load_word _ _ _ Read) as (nw & ->).
destruct(seq_done _ _ _ _ R1) as (allocated & Alloc & R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Nlen:has_word entry(strlit "nlen")nw) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(compact_reservation_frontier entry allocated hp fp sp nw (proj1 M) P Ord Nlen Alloc) as (next & G & Bounds).
exists next;split;[|exact Bounds].
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord next)).
rewrite(full_globals_sound _ _ (preserves_key_sound _ 16) after_compact_reservation after_reserve_heap allocated u None
(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)) R2);exact G.
Qed.
End Qz415.

Module Qz416.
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
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz112 Qzd7 ProtectedGlobal.
Import Qz411 Qz414 Qz415 Qz3e0.
Example begin_stores_keep_hp:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")0)begin_stores=true.
Proof. reflexivity. Qed.
Theorem initialized_compact_frontier {F} (s t:state 64 F) fr node hp fp sp kind ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
eval s begin_tag=Some(ValWord kind) ->(kind=n2w 1 \/kind=n2w 2) ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp+8<=w2n next<=w2n heap_limit.
Proof.
intros M P Ord Fr Node Tag Which Run;destruct(begin_compact_path s t fr node kind ret Fr Node Tag Which Run) as
(entry & mid & last & Prep & Stores & Out & Mem & G & D & BE & C & Ne & K & Fm & Go).
assert(Me:mapped entry) by(split;[rewrite C;apply M|rewrite D;apply M]).
destruct(prepared_heap_frontier entry mid hp fp sp Me ltac:(unfold arena_pointers;rewrite G;exact P) Ord Prep) as (next & Next & Bounds).
exists next;split;[rewrite Go;rewrite(full_globals_sound _ _ (preserves_key_sound _ 0) begin_stores begin_stores_keep_hp mid last _ (eq_trans(evaluate_code_invariant _ _ _ _ Prep)(proj1 Me)) Stores);exact Next|exact Bounds].
Qed.
End Qz416.

Module Qz417.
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
Theorem allocated_leaf_packet {F} (s t:state 64 F) node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=string_width clen cf+string_width vlen vf ->
evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Hl Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E bytes.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Map),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
pose proof(evaluate_invariants _ _ _ _ Alloc) as (D & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Map) as Mz.
apply(heap_alloc_return _ _ (n2w bytes) _) in Alloc;[|exact(proj1 Map)|reflexivity].
destruct Alloc as (base & Gp & Space & Limit & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Space Fit);assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "buf")hp /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & Ke & Buf & He & Pa & Co & Le).
assert(Fir:forall ptr n f,first_at s ptr n f ->first_at entry ptr n f).
{ intros;apply(first_at_frame s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(B:w2n hp+bytes<=w2n heap_limit) by lia.
assert(Room:w2n hp+header_width payload+string_width clen cf+128<dimword 64).
{ change(w2n heap_limit) with 2952790016 in B;change(dimword 64) with 18446744073709551616;unfold bytes in B;lia. }
destruct(leaf_buffer_effect entry fin node hp payload compact clen cf value vlen vf ret Mz Ne Ke Buf He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48) Ptr) (eq_trans(Field 56) Size) Sep CS VS Room Run)
as (-> & Cache & Count & Away).
assert(Eq:header_width payload+string_width clen cf+string_width vlen vf=bytes) by(unfold bytes;lia).
rewrite Eq in Count;split;[reflexivity|split;[exact Cache|split;[exact Count|split;[exact B|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away.
- exact(f_equal(fun m=>m a)Mem).
- intro Same;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
- intro Same;subst a;rewrite frame_slot_offset in High by(pose proof(w2n_lt hp);lia);lia.
- right;unfold bytes in B;lia.
Qed.
End Qz417.

Module Qz418.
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
Import Qz417 Qz3f2 Qz3df Qz2e9 Qz3fc Qz163.
Theorem measured_leaf_packet {F} (s t:state 64 F) node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->
has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=string_width clen cf+string_width vlen vf ->
evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node K Pay Comp Cl CF VF Ptr Size Sep Before CS VS PS Sum E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & Ke & He & Pa & Co & Le).
assert(Fir:forall ptr n f,first_at s ptr n f ->first_at entry ptr n f).
{ intros;apply(first_at_frame s entry _ _ _ D BE);[exact(f_equal(fun m=>m(byte_align ptr))Mem)|assumption]. }
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node _ Node Ne D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(globals entry) with(globals z);rewrite Gl;exact Hp).
destruct(allocated_leaf_packet entry fin node hp payload compact clen cf value vlen vf ret Mz H Fit Ne Ke He Pa Co Le
(Fir _ _ _ CF) (Fir _ _ _ VF) (eq_trans(Field 48) Ptr) (eq_trans(Field 56) Size) Sep Before CS VS PS Sum Run)
as (Zero & Cache & Count & Bound & Away).
split;[exact Zero|split;[exact Cache|split;[exact Count|split;[exact Bound|]]]].
intros a High;change(memory fin a=memory s a);rewrite Away by exact High;exact(f_equal(fun m=>m a) Mem).
Qed.
End Qz418.

Module Qz419.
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
Import Qz417 Qz3f2 Qz3df Qz2e9 Qz3fc Qz163.
Import Qz418 Qz3e5 Qz3e1 Qz3e3 Qz2fc.
Lemma actual_frame_value {F} (s:state 64 F) key base slot w v:
has_word s key base ->memory s(base+n2w slot)%w=panSem.Word w ->
eval s(panLang.Load One(increment key(n2w slot)))=Some v ->v=ValWord w.
Proof.
intros P M Read;destruct(scalar_load_word _ _ _ Read) as (got & ->).
rewrite(finish_field_word _ _ _ _ _ _ P M Read);reflexivity.
Qed.
Lemma skip_leaf_measure {F} (s t:state 64 F) tag p:tag=2 \/tag=3 ->has_word s(strlit "k")(n2w 1) ->
evaluate(when_tag tag p,s)=(None,t) ->t=s.
Proof.
intros Tag K Run;rewrite evaluate_eqn in Run;cbn [when_tag evaluate_body eval] in Run;rewrite K in Run.
destruct Tag as [->| ->];change(evaluate(panLang.Skip,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.
Theorem finish_leaf_frame {F} (s t:state 64 F) fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=string_width clen cf+string_width vlen vf ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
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
exact(measured_leaf_packet entry last node hp payload compact clen cf value vlen vf ret Map Hp Fit Ne K Pa Co Cl CF VF
(eq_trans(Fi 48) Ptr) (eq_trans(Fi 56) Size) Sep Before CS VS PS Sum Header).
Qed.
End Qz419.

Module Qz41a.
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
Definition fill_finish_call:=match fill_pop_arm with Seq p _=>p|_=>panLang.Skip end.
Example scratch_after_finish:call_global_check (strlit "scratch_ptr")(preserves_key (strlit "scratch_ptr") 16) fill_finish_call=true.
Proof. vm_compute;reflexivity. Qed.
Lemma packed_links_after_pop m m' low q rest:
packed_rlp_links m low(q::rest) ->(forall p,In p (q::rest) ->m' p=m p) ->
m' q=panSem.Word(parent_of rest) /\packed_rlp_links m' low rest.
Proof.
intros(Base & NZ & Link & Tail) Same;split;[rewrite Same by(left;reflexivity);exact Link|].
assert(Keep:forall chain bound,packed_rlp_links m bound chain ->(forall p,In p chain ->m' p=m p) ->
packed_rlp_links m' bound chain).
{ induction chain as [|h tl IH];intros bound H Stable;[exact H|];destruct H as (Lo & Valid & Parent & Rem).
split;[exact Lo|split;[exact Valid|split;[rewrite Stable by(left;reflexivity);exact Parent|]]].
apply(IH _ Rem);intros;apply Stable;right;assumption. }
assert(Saved:packed_rlp_links m' (w2n q+48) rest) by(apply(Keep _ _ Tail);intros;apply Same;right;assumption).
eapply(packed_link_frame m' m' rest (w2n q+48) low ltac:(lia) Saved);auto.
Qed.
Lemma packed_pop_result {F} (s t:state 64 F) sp q rest:
code s=guest_table ->packed_walk s sp (q::rest) ->
(forall mid,evaluate(fill_finish_call,s)=(None,mid) ->forall p, In p(q::rest) ->memory mid p=memory s p) ->
evaluate(fill_pop_arm,s)=(None,t) -> packed_walk t sp rest /\push_or_pop sp sp (q::rest) rest.
Proof.
intros C (Sp & Low & Top & Links) Protect Run;destruct(seq_done _ _ _ _ Run) as (mid & Finish & Pop).
change(evaluate(fill_finish_call,s)=(None,mid)) in Finish.
pose proof(full_globals_sound (strlit "scratch_ptr") _ (preserves_key_sound _ 16) fill_finish_call scratch_after_finish s mid _ C Finish) as Scratch.
destruct(packed_links_after_pop _ _ _ _ _ Links (Protect _ Finish)) as (Parent & Saved).
assert(Tm:has_word mid top_key q) by(unfold has_word;rewrite(framed_sound top_key fill_finish_call eq_refl _ _ _ Finish Logic.I);exact Top).
destruct(assignment_state _ _ _ _ Pop) as (value & Read & ->).
assert(V:value=ValWord(parent_of rest)).
{ change(eval mid (panLang.Load One (Op asm.Add [Var Local(strlit "top");panLang.Const(n2w 0)]))=Some value) in Read.
apply(frame_load_value mid q 0 (parent_of rest) value Tm);[rewrite(proj1 WORD_ADD_0);exact Parent|exact Read]. }
subst value;split;[split;[rewrite <-Sp;exact Scratch|split;[exact Low|split;[unfold top_key,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Saved]]]|right;exists q;split;[reflexivity|lia]].
Qed.
End Qz41a.

Module Qz41b.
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
Import Qz417 Qz3f2 Qz3df Qz2e9 Qz3fc Qz163.
Import Qz418 Qz3e5 Qz3e1 Qz3e3 Qz2fc.
Import Qz419 Qz41a Qz3f0 Qz3f4 Qzf5 Qz3aa.
Lemma member_above_scratch m low frames:packed_rlp_links m low frames ->
forall a,In a frames ->low<=w2n a.
Proof.
revert low;induction frames as [|p rest IH];intros low Links a Member;[contradiction|].
destruct Links as (Base & _ & _ & Tail);destruct Member as [<-|InTail];[exact Base|specialize(IH _ Tail a InTail);lia].
Qed.
Definition finish_leaf_data {F} (s:state 64 F) fr node:=exists hp payload compact clen cf value vlen vf,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n heap_limit /\memory s node=panSem.Word(n2w 1) /\
memory s(fr+n2w 40)%w=panSem.Word payload /\memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
first_at s compact clen cf /\first_at s value vlen vf /\memory s(node+n2w 48)%w=panSem.Word value /\
memory s(node+n2w 56)%w=panSem.Word vlen /\ memaddrs s(node+n2w 48)%w /\memaddrs s(node+n2w 56)%w /\
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) /\w2n node+24<=w2n hp /\
w2n clen+9<dimword 64 /\w2n vlen+9<dimword 64 /\w2n payload+9<dimword 64 /\w2n payload=string_width clen cf+string_width vlen vf.
Theorem leaf_finish_links {F} (s t:state 64 F) sp fr rest node:mapped s ->
packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->finish_leaf_data s fr node ->
evaluate(fill_finish_call,s)=(None,t) ->forall p,In p(fr::rest) ->memory t p=memory s p.
Proof.
intros Map (_ & Low & Top & Links) Nd (hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl &
CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum) Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite(proj1 Map),finish_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "fr")fr /\has_word entry(strlit "node")node) by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ _ (proj2 Keys)).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _) as [Yes|No];[rewrite Cell;reflexivity|contradiction]. }
destruct(finish_leaf_frame entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit (proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF (Field 48 value Ptr Pm) (Field 56 vlen Len Lm) Sep Before CS VS PS Sum Run)
as (_ & _ & _ & _ & Away).
intros p InP;apply Away;pose proof(member_above_scratch _ _ _ Links p InP);change(w2n heap_limit) with scratchStart;lia.
Qed.
End Qz41b.

Module Qz41c.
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
Import Qz40c Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413 Qz3e0.
Import Qz414 Qz416 Qz41b.
Lemma width_room len first:string_width len first<=w2n len+9.
Proof. unfold string_width;destruct(bare_octet len first);pose proof(header_width_bounds len);lia. Qed.
Theorem begin_installs_leaf_data {F} (s t:state 64 F) fr node hp fp sp value vlen vf ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->eval s begin_tag=Some(ValWord(n2w 1)) ->
memory s node=panSem.Word(n2w 1) ->w2n node+64<=w2n hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
memory s(node+n2w 48)%w=panSem.Word value ->memory s(node+n2w 56)%w=panSem.Word vlen ->
memaddrs s(node+n2w 48)%w ->memaddrs s(node+n2w 56)%w ->first_at s value vlen vf ->
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) ->w2n vlen<=heapEnd ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->finish_leaf_data t fr node.
Proof.
intros M P Ord Fr Node Tag Kind Before Low High Ptr Len Pd Ld First ValueBelow Vsize Run.
destruct(initialized_compact_frontier s t fr node hp fp sp _ ret M P Ord Fr Node Tag (or_introl eq_refl) Run) as (next & Next & Adv & Fit).
assert(Base:w2n hp<=w2n heap_limit) by lia.
assert(R:w2n fr+48<=dimword 64) by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(A:w2n(byte_align hp)<=w2n hp) by(unfold byte_align;rewrite w2n_align;change(w2n hp/8*8<=w2n hp);lia).
assert(Apart:forall a,w2n a<w2n heap_limit ->forall i,In i[24;32;40] ->a<>(fr+n2w i)%w).
{ intros a Lo i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;change(w2n heap_limit) with scratchStart in Lo;lia. }
assert(Addr:forall i,i<=56 ->w2n(node+n2w i)%w=w2n node+i).
{ intros;apply frame_slot_offset;pose proof(w2n_lt hp);lia. }
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w V D;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite V;reflexivity|contradiction]. }
assert(Leaves:forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->w2n a+8<=w2n hp).
{ intros a [[<-|[<-|[]]]|[Pos ->]];[rewrite Addr by lia;lia|rewrite Addr by lia;lia|apply ValueBelow;exact Pos]. }
assert(Src:initial_value_width s(n2w 1)node hp (string_width vlen vf)).
{ right;split;[reflexivity|exists value,vlen,vf;split;[apply Field;assumption|split;[apply Field;assumption|split;[exact First|split;[intros a Live;left;exact(Leaves _ Live)|reflexivity]]]]]. }
destruct(initialize_measured_node s t fr node hp (n2w 1) _ ret M (proj1 P) Base Fr Node Tag Src (Apart (byte_align hp) ltac:(lia)) Run)
as (clen & cf & Buf & Cl & Pay & Clsize & CF & Keep).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a) by(intros a Below;apply Keep;[left;exact Below|apply Apart;lia]).
pose proof(evaluate_invariants _ _ _ _ Run) as (D & _ & BE & _).
assert(VF:first_at t value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ D BE);[apply Old,ValueBelow;reflexivity|exact First]. }
set(count:=string_width clen cf+string_width vlen vf).
assert(Small:count+9<dimword 64).
{ unfold count;pose proof(width_room clen cf);pose proof(width_room vlen vf);change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64) with 18446744073709551616;lia. }
assert(Count:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
exists next,(n2w count),hp,clen,cf,value,vlen,vf;split;[exact Next|split;[exact Fit|split;[rewrite Old by lia;exact Kind|]]].
split;[exact Pay|split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact VF|]]]]].
split;[rewrite Old by(rewrite Addr by lia;lia);exact Ptr|split;[rewrite Old by(rewrite Addr by lia;lia);exact Len|]].
split;[rewrite D;exact Pd|split;[rewrite D;exact Ld|split]].
- intros a [Fields|[[Pos ->]|V]];[specialize(Leaves a(or_introl Fields));lia|lia|specialize(Leaves a(or_intror V));lia].
- rewrite Count;change heapEnd with 33806089704 in Clsize,Vsize;change(dimword 64) with 18446744073709551616 in *;unfold count in *;repeat split;lia.
Qed.
End Qz41c.

Module Qz41d.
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
Import Qz41a Qz3f3 Qzaf.
Example scan_preserves_pointer key:In key [strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
call_global_check key (preserves_key key 4) scan_choices=true.
Proof. intros [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Theorem packed_scan {F} (s t:state 64 F) sp q rest:
code s=guest_table ->packed_walk s sp (q::rest) ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp (q::rest).
Proof.
intros C (Sp & Low & Top & Links) E.
pose proof(packed_rlp_space _ _ _ Links) as Bound.
destruct Links as (Base & NZ & Link & Tail).
pose proof(packed_rlp_space _ _ _ Tail) as Room.
assert(End:w2n q+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
assert(Index:w2n(q+n2w 16)%w=w2n q+16) by(apply frame_slot_offset;lia).
split;[rewrite <-Sp;apply(full_globals_sound _ _ (preserves_key_sound _ 4) _ (scan_preserves_pointer _ ltac:(cbn;auto)) _ _ _ C E)|].
split;[exact Low|split;[unfold has_word;rewrite(framed_sound top_key scan_choices eq_refl _ _ _ E Logic.I);exact Top|]].
split;[exact Base|split;[exact NZ|split]].
- rewrite(scan_frame_cell s t q q C Top);[exact Link|intro Eq;apply(f_equal w2n) in Eq;lia|exact E].
- apply(packed_link_frame (memory s)(memory t) rest (w2n q+48) (w2n q+48) (N.le_refl _) Tail).
intros a Above;apply(scan_frame_cell s t q a C Top);[intro Eq;subst a;lia|exact E].
Qed.

Theorem packed_scan_decision {F} (s u t:state 64 F) hp fp sp q rest:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
packed_walk s sp(q::rest) ->has_word s(strlit "child")(n2w 0) ->
evaluate(scan_choices,s)=(None,u) ->
(forall mid,evaluate(fill_finish_call,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p) ->
evaluate(If fill_decision fill_push_arm fill_pop_arm,u)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next (q::rest) after.
Proof.
intros C (Hp & Fp & Sp) (_ & Fit & Low & Order & High & _) Stack Init Scan Protect Choice.
pose proof(packed_scan s u sp q rest C Stack Scan) as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) as Cu.
destruct(if_normal_side _ _ _ _ _ Choice) as [Push|Pop].
- destruct(surviving_scalar s u scan_choices _ _ eq_refl Init Scan) as (node & Child).
assert(Keep:forall key,In key [strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(full_globals_sound _ _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer key K) s u None C Scan). }
destruct Packed as (Su & _ & Top & Links).
destruct(packed_child_push u t sp fp hp node (q::rest) Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia) Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp) Fit Low Push)
as (new & Above & Drop & _ & New & _).
exists new,(new::q::rest);split;[exact New|left;exists new;auto].
- exists sp,rest;exact(packed_pop_result u t sp q rest Cu Packed Protect Pop).
Qed.
End Qz41d.

Module Qz41e.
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
Import Qz41d Qz41a Qz3f3 Qzaf.
Definition walk_choice:=If fill_decision fill_push_arm fill_pop_arm.
Definition preserved_finish_links {F} root (start:state 64 F):=
forall u sp q rest,reached root start walk_choice u ->packed_walk u sp(q::rest) ->
forall mid,evaluate(fill_finish_call,u)=(None,mid) ->forall p,In p(q::rest) ->memory mid p=memory u p.
Lemma packed_leave {F} (s t:state 64 F) key sp frames:key<>top_key ->
packed_walk t sp frames ->packed_walk (leave_local s t key) sp frames.
Proof. intros N (G & L & T & M);split;[exact G|split;[exact L|split;[apply leave_word;assumption|exact M]]]. Qed.

Theorem packed_walk_iteration {F} root (start s t:state 64 F) sp q rest:
reached root start rlp_walk s ->code s=guest_table ->guest_arenas s ->packed_walk s sp (q::rest) ->
preserved_finish_links root start ->evaluate(rlp_walk,s)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next (q::rest) after.
Proof.
intros Here C (hp & fp & ptr & (Hp & Fp & Sp) & Ordered) Packed Protect Run.
destruct Packed as (G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(normal_decl _ _ _ _ _ _ Run) as (nd & a & Read & A & ->).
destruct(scalar_load_word _ _ _ Read) as (node & ->).
destruct(normal_decl _ _ _ _ _ _ A) as (kind & b & Tag & B & ->).
destruct(scalar_load_word _ _ _ Tag) as (k & ->).
destruct(normal_decl _ _ _ _ _ _ B) as (child & c & [= <-] & D & ->).
destruct(normal_decl _ _ _ _ _ _ D) as (found & last & [= <-] & E & ->).
destruct(seq_done _ _ _ _ E) as (mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry top_key q /\has_word entry(strlit "child")(n2w 0)).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:packed_walk entry sp(q::rest)) by(exact(conj G(conj Low(conj(proj1 K) Links)))).
assert(Site:reached root start walk_choice mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ Here
(dec_run (strlit "nd") One _ p s _ Read eq_refl)) as H1 end.
lazymatch type of B with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H1
(dec_run (strlit "k") One _ p _ _ Tag eq_refl)) as H2 end.
lazymatch type of D with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H2
(dec_run (strlit "child") One (panLang.Const(n2w 0)) p _ (ValWord(n2w 0)) eq_refl eq_refl)) as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(packed_scan entry mid sp q rest C Initial Scan) as Mid.
destruct(packed_scan_decision entry mid last hp fp sp q rest C (conj Hp(conj Fp G)) Ordered Initial
(proj2 K) Scan (Protect mid sp q rest Site Mid) Choice) as (next & after & Final & Move).
exists next,after;split;[repeat (apply packed_leave;[discriminate|]);exact Final|exact Move].
Qed.
End Qz41e.

Module Qz41f.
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
Definition leaf_input {F} (s:state 64 F) (hp node:word64):=exists value vlen vf,
memory s node=panSem.Word(n2w 1) /\w2n node+64<=w2n hp /\
memory s(node+n2w 48)%w=panSem.Word value /\memory s(node+n2w 56)%w=panSem.Word vlen /\
memaddrs s(node+n2w 48)%w /\memaddrs s(node+n2w 56)%w /\first_at s value vlen vf /\
((n2w 0<+vlen)%w=true ->w2n(byte_align value)+8<=w2n hp) /\w2n vlen<=heapEnd.
Lemma leaf_input_frame {F} (s t:state 64 F) hp node:
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
leaf_input s hp node ->leaf_input t hp node.
Proof.
intros D BE Same (v & n & f & Kind & Before & V & L & VD & LD & First & Sep & Bound).
assert(Field:forall i,i<=56 ->memory t(node+n2w i)%w=memory s(node+n2w i)%w).
{ intros;apply Same;rewrite frame_slot_offset;[lia|pose proof(w2n_lt hp);lia]. }
exists v,n,f;rewrite Same by lia;rewrite(Field 48 ltac:(lia)),(Field 56 ltac:(lia)),D.
split;[exact Kind|split;[exact Before|split;[exact V|split;[exact L|split;[exact VD|split;[exact LD|split;[|auto]]]]]]].
destruct((n2w 0<+n)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ D BE);[apply Same,Sep;reflexivity|exact First].
Qed.
End Qz41f.
