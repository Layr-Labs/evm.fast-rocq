From Candidate Require Import ProofBatch0050 ProofBatch0045 ProofBatch0037 ProofBatch0003 ProofBatch0000 ProofBatch0005 ProofBatch0002 ProofBatch0013 ProofBatch0012 ProofBatch0029 ProofBatch0049 ProofBatch0044 ProofBatch0028 ProofBatch0026 ProofBatch0020 ProofBatch0035 ProofBatch0021 ProofBatch0040 ProofBatch0041 ProofBatch0001 ProofBatch0010 ProofBatch0004 ProofBatch0046 ProofBatch0011 ProofBatch0043 ProofBatch0032 ProofBatch0023 ProofBatch0042 ProofBatch0025 ProofBatch0022 ProofBatch0018 ProofBatch0006 ProofBatch0007 ProofBatch0033 ProofBatch0036 ProofBatch0038 ProofBatch0024 ProofBatch0039 ProofBatch0048 ProofBatch0030 ProofBatch0014 ProofBatch0031 ProofBatch0009 ProofBatch0017 ProofBatch0008 ProofBatch0027 ProofBatch0047 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require rich_list list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Parameters SourceSemantics.

Module Qzc00.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbff Qz975 Qz977 Qz97b Qz50f Qz63 Qz1 Qza8 Qz4b Qz1a2 Qz196 Qz3ac Qz3 Qz5 Qz50.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_leaf_value present ptr len:panSem.v 64:=
panSem.RStruct[ValWord present;ValWord ptr;ValWord len].
Definition missing_account_guard:exp 64:=Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)).
Definition optional_account_tail:prog 64:=Seq(If missing_account_guard(panLang.Return(Const(n2w 1)))Skip)decode_bind.
Local Example optional_account_binding:optional_account_body=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]optional_account_tail.
Proof. reflexivity. Qed.

Local Lemma account_leaf_binding_shape {F}(s t z:state 64 F) out args p ls rt rv:
evaluate(optional_account_body,s)=(Some(panSem.Return out),t) ->
OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "ws_account_leaf")args=Some(p,(ls,rt)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists present ptr len,rv=witness_leaf_value present ptr len.
Proof.
intros Run Args Look Exec;rewrite optional_account_binding,evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Args,Look in Run;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Exec in Run.
destruct(_&&_)%bool eqn:Shape in Run;[|discriminate Run].
apply Bool.andb_true_iff in Shape as(Typed & _);apply bool_decide_spec in Typed.
destruct rv as[scalar|fields|tag fields];try discriminate Typed.
destruct fields as[|a[|b[|c[|d more]]]];try discriminate Typed.
cbn[shape_of]in Typed;injection Typed as X Y Z.
destruct(shaped_one a X)as(present & ->);destruct(shaped_one b Y)as(ptr & ->);destruct(shaped_one c Z)as(len & ->).
exists present,ptr,len;reflexivity.
Qed.

Local Lemma optional_guard_return {F}(s t:state 64 F) present ptr len out:
FLOOKUP(locals s)(strlit "leaf")=Some(witness_leaf_value present ptr len) ->
evaluate(optional_account_tail,s)=(Some(panSem.Return out),t) ->
present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory s \/
present<>n2w 0 /\evaluate(decode_bind,s)=(Some(panSem.Return out),t).
Proof.
intros Leaf E.
assert(G:eval s missing_account_guard=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold missing_account_guard;cbn[eval];rewrite Leaf;reflexivity. }
unfold optional_account_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E;destruct(bool_decide(present=n2w 0))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;[|discriminate E].
injection E as <- <-;left;exact(conj C(conj eq_refl eq_refl)).
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact E].
Qed.

Local Transparent guest_table.
Local Example account_leaf_lookup:FLOOKUP guest_table(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(leaf_heap_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_optional_account_uses_leaf {F}(s t:state 64 F)out:
code s=guest_table ->
evaluate(optional_account_body,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F) present ptr len,
state_frame entry=state_frame s /\
evaluate(leaf_heap_body,entry)=(Some(panSem.Return(witness_leaf_value present ptr len)),done) /\
(present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory done \/
present<>n2w 0 /\exists (cut last:state 64 F),
FLOOKUP(locals cut)(strlit "leaf")=Some(witness_leaf_value present ptr len) /\
state_frame cut=state_frame done /\
evaluate(decode_bind,cut)=(Some(panSem.Return out),last) /\memory t=memory last).
Proof.
intros C E;pose proof E as Run;rewrite optional_account_binding in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(account_leaf_binding_shape s _ done out args body ls rt val Run Args Look Exec)as(present & ptr & len & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C account_leaf_lookup Look)as ->.
set(cut:=set_var(strlit "leaf")(witness_leaf_value present ptr len)(set_locals(locals s)done))in Next.
assert(L:FLOOKUP(locals cut)(strlit "leaf")=Some(witness_leaf_value present ptr len))
by(unfold cut;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(optional_guard_return cut last present ptr len out L Next)as[Missing|(Present & Rest)].
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;exact(conj eq_refl(conj Exec(or_introl Missing))).
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;split;[reflexivity|split;[exact Exec|right;split;[exact Present|]]].
exists cut,last;exact(conj L(conj eq_refl(conj Rest eq_refl))).
Qed.

Theorem returning_decode_bound_leaf {F}(s t:state 64 F) present ptr len out:
code s=guest_table ->
FLOOKUP(locals s)(strlit "leaf")=Some(witness_leaf_value present ptr len) ->
evaluate(decode_bind,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F) dst value,
out=ValWord dst /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst) /\
globals entry=globals s |+ (strlit "heap_ptr",ValWord(heap_next dst(n2w 56))) /\
memory entry=memory s /\code entry=guest_table /\memaddrs entry=memaddrs s /\
(w2n dst<=w2n heap_limit ->w2n dst+56<=w2n(heap_next dst(n2w 56))) /\
w2n(heap_next dst(n2w 56))<=w2n heap_limit /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\has_word entry account_output_key dst /\
evaluate(decoder_body,entry)=(Some(panSem.Return value),done) /\memory t=memory done.
Proof.
intros C Leaf Bind;unfold decode_bind in Bind.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)
as(args & body & ls & rt & val & after & last & Args & Look & Alloc & Next & ->).
change(Some[ValWord(n2w 56:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocate_entry:=u)in Alloc end.
destruct(heap_alloc_return allocate_entry after (n2w 56) val C eq_refl Alloc)as(dst & Hp & Room & Limit & -> & Mem & G).
set(at_call:=set_var(strlit "a")(ValWord dst)(set_locals(locals s)after))in Next.
assert(Ca:code at_call=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
assert(A:has_word at_call(strlit "a")dst)
by(unfold at_call,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:FLOOKUP(locals at_call)(strlit "leaf")=Some(witness_leaf_value present ptr len))
by(unfold at_call;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
unfold decode_seq,decode_call in Next.
destruct(call_then_return _ _ _ _ _ _ Next)
as(vals & dec & env & sh & value & done & Vals & Lookup & Run & Return).
unfold decode_args in Vals;cbn[extra.OPT_MMAP eval]in Vals;rewrite L,A in Vals;
change(Some[ValWord ptr;ValWord len;ValWord dst]=Some vals)in Vals;injection Vals as <-.
unfold lookup_code in Lookup;rewrite Ca,decoder_code in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
assert(Keep:has_word(set_locals(locals at_call)done)(strlit "a")dst)by exact A.
destruct(encoding_return _ _ (Var Local(strlit "a")) dst out Keep Return)as(-> & ->).
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in * end.
set(fields:=FEMPTY |+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len)
|+ (account_output_key,ValWord dst)).
assert(Env:locals entry=fields)by reflexivity.
assert(P:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry(strlit "n")len)
by(unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(D:has_word entry account_output_key dst)
by(unfold has_word;rewrite Env;unfold fields;rewrite FLOOKUP_UPDATE;reflexivity).
assert(Domain:memaddrs entry=memaddrs s)
by exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
exists entry,done,dst,value.
exact(conj eq_refl (conj Hp (conj G (conj Mem (conj Ca (conj Domain (conj Room (conj Limit (conj P (conj N (conj D (conj Run eq_refl)))))))))))).
Qed.
End Qzc00.

Module Qzc01.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00 Qz3 Qz5 Qz1.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition trie_witness_span lo hi off (ptr len:word 64):Prop:=
off=160 /\len=n2w 0 \/lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition witness_value_slices (lo hi:N)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;
holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
trie_witness_span lo hi off (theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' Keep H n off In At.
rewrite(Keep(n+n2w off)%w),(Keep(n+n2w(off+8))%w).
- exact(H n off In At).
- exists n,off;exact(conj In(conj At(or_intror eq_refl))).
- exists n,off;exact(conj In(conj At(or_introl eq_refl))).
Defined.

Definition trie_node_address off:exp 64:=Op Add[Var Local(strlit "node");Const(n2w off)].
Definition trie_node_read off:=panLang.Load One(trie_node_address off).
Definition trie_leaf_result:exp 64:=panLang.RStruct[Const(n2w 1);trie_node_read 48;trie_node_read 56].
Definition trie_branch_result:exp 64:=panLang.RStruct[Const(n2w 1);trie_node_read 160;Var Local(strlit "vl")].
Definition trie_miss_result:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].


Definition trie_walk_body:=function_body guestFn_trie_walk.




Local Lemma node_read_from_heap {F}(s:state 64 F) n off w:
has_word s(strlit "node")n ->
eval s(trie_node_read off)=Some(ValWord w) ->
memory s(n+n2w off)%w=panSem.Word w.
Proof.
intros LocalNode Read;destruct(loaded_value_address _ _ _ Read)as(addr & Value & _ & Word).
assert(A:eval s(trie_node_address off)=Some(ValWord(n+n2w off)%w)).
{ unfold trie_node_address;cbn[eval extra.OPT_MMAP];rewrite LocalNode.
change(Some(ValWord(n+(n2w off+n2w 0))%w)=Some(ValWord(n+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite A in Value;injection Value as <-;exact Word.
Qed.

Lemma trie_value_matches_heap {F}(s:state 64 F)lo hi kinds live n off ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->trie_value_offset(kinds n)=Some off ->has_word s(strlit "node")n ->
eval s(trie_node_read off)=Some(ValWord ptr) ->
eval s(trie_node_read(off+8))=Some(ValWord len) ->
(off<>160 \/len<>n2w 0) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L At N Key Len Nonempty;pose proof(Own n off L At)as Span.
change(trie_witness_span lo hi off (theWord(memory s(n+n2w off)%w))
(theWord(memory s(n+n2w(off+8))%w)))in Span.
rewrite(node_read_from_heap s n off ptr N Key),(node_read_from_heap s n (off+8) len N Len)in Span.
cbn[theWord]in Span.
destruct Span as[(Bad & Zero)|Fit];[tauto|exact Fit].
Qed.

Lemma evaluated_trie_value {F}(s:state 64 F) x y present ptr len:
eval s(panLang.RStruct[Const(n2w 1);x;y])=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\eval s x=Some(ValWord ptr) /\eval s y=Some(ValWord len).
Proof.
intro E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s x)as[a|]eqn:X;[|discriminate E].
destruct(eval s y)as[b|]eqn:Y;[|discriminate E].
change(Some(panSem.RStruct[ValWord(n2w 1);a;b])=Some(witness_leaf_value present ptr len))in E.
injection E as Tag P N;subst;repeat split;reflexivity.
Qed.

Theorem returned_trie_leaf_value {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->kinds n=leaf_block ->has_word s(strlit "node")n ->
eval s trie_leaf_result=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N Read.
destruct(evaluated_trie_value s (trie_node_read 48) (trie_node_read 56) present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:trie_value_offset(kinds n)=Some 48)by(rewrite Kind;reflexivity).
assert(Nonempty:48<>160 \/len<>n2w 0)by(left;discriminate).
split;[exact Tag|].
exact(trie_value_matches_heap s lo hi kinds live n 48 ptr len Own L Offset N Ptr Len Nonempty).
Qed.

Theorem returned_trie_branch_value {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->kinds n=branch_block ->has_word s(strlit "node")n ->
eval s(trie_node_read 168)=eval s(Var Local(strlit "vl")) ->len<>n2w 0 ->
eval s trie_branch_result=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N LenCell Nonzero Read.
destruct(evaluated_trie_value s (trie_node_read 160) (Var Local(strlit "vl")) present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:trie_value_offset(kinds n)=Some 160)by(rewrite Kind;reflexivity).
split;[exact Tag|].
exact(trie_value_matches_heap s lo hi kinds live n 160 ptr len Own L Offset N Ptr
(eq_trans LenCell Len) (or_intror Nonzero)).
Qed.
End Qzc01.

Module Qzc02.
Import Base.
Import words.
Import extra.
Import panLang.
Import panSem panProps.
Import Qz7e Qz2b8 Qz1a3.

Open Scope N_scope.
Local Opaque evaluate.

Fixpoint records_lexical_returns(p:prog 64):bool:=
match p with
| Seq x y|If _ x y=>records_lexical_returns x&&records_lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>records_lexical_returns q
| Skip|Assign _ _ _|Store _ _|panLang.Return _|Call(Some(None,None)) _ _=>true
| _=>false
end.

Fixpoint lexical_returns(p:prog 64):list(exp 64):=
match p with
| Seq x y|If _ x y=>lexical_returns x++lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>lexical_returns q
| panLang.Return e=>[e]
| _=>[]
end.

Theorem reaches_lexical_return {F}(p:prog 64)(s t:state 64 F)out:
records_lexical_returns p=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns p) /\
reached p s (panLang.Return e) current /\eval current e=Some out.
Proof.
revert t out;change (forall t out,records_lexical_returns(fst(p,s))=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns(fst(p,s))) /\
reached(fst(p,s))(snd(p,s))(panLang.Return e)current /\eval current e=Some out).
pattern(p,s);apply(well_founded_induction eval_lt_wf).
clear p s;intros[p s] IH t out Check Run;cbn[fst snd]in *.
assert(Desc:forall q en,child_run p s q en ->records_lexical_returns q=true ->
(forall e,List.In e(lexical_returns q) ->List.In e(lexical_returns p)) ->
forall last,evaluate(q,en)=(Some(panSem.Return out),last) ->
exists e current,List.In e(lexical_returns p) /\
reached p s (panLang.Return e) current /\eval current e=Some out).
{ intros q en Step C In last E.
destruct(IH(q,en)(child_decreases _ _ _ _ Step)last out C E)as(e & current & Member & At & Value).
exists e,current;split;[exact(In e Member)|split;[|exact Value]].
eapply reached_trans;[exact(reached_child _ _ _ _ _ _ (reached_root p s) Step)|exact At]. }
clear IH;destruct p;cbn[records_lexical_returns]in Check;try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval s e)as[val|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate Run].
lazymatch type of Run with context[evaluate(p,?u)]=>set(entry:=u)in Run end.
destruct(evaluate(p,entry))as[r u]eqn:Tail;injection Run as Code _.
rewrite Code in Tail.
eapply Desc;[exact(dec_run _ _ _ _ _ _ V S)|exact Check|simpl;auto|exact Tail].
- destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| |]|],(eval s e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Check as[A B].
destruct(evaluate(p1,s))as[[code|]u]eqn:L.
+ injection Run as Code _;rewrite Code in L.
eapply Desc;[exact(seq_left_run p1 p2 s)|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact L].
+ eapply Desc;[exact(seq_right_run _ _ _ _ L)|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- apply Bool.andb_true_iff in Check as[A B].
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run e p1 p2 s w V)as Step.
destruct(negb _).
+ eapply Desc;[exact Step|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact Run].
+ eapply Desc;[exact Step|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
destruct(negb _)eqn:Z;[|discriminate Run].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
destruct(evaluate(p,dec_clock s))as[[code|]u]eqn:B.
+ destruct code;try discriminate Run.
* eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
* injection Run as <- _.
eapply Desc;[exact(while_body_run _ _ _ _ V Nz Clock)|exact Check|simpl;auto|exact B].
+ eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
- destruct o as[[[dest|][handler|]]|];try discriminate Check.
destruct(OPT_MMAP _ _);[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u];[destruct code|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
- destruct(OPT_MMAP _ _)as[args|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u]eqn:B;[destruct code|];try discriminate Run.
destruct(_&&_)%bool eqn:S;[|discriminate Run].
apply Bool.andb_true_iff in S as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(p,_))as[o next]eqn:Tail;injection Run as -> _.
eapply Desc;[eapply continuation_run;[exists args;eauto|exact B|exact X|exact Y]|exact Check|simpl;auto|exact Tail].
- destruct(eval s e)as[val|]eqn:E;[|discriminate Run].
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-.
exists e,s;split;[simpl;auto|split;[apply reached_root|exact E]].
Qed.
End Qzc02.

Module Qzc03.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63 Qza1 Qz65 Qz346 Qzc01 Qzc00 Qz68d Qz689 Qz50.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bounded_witness_rows {F}(s:state 64 F) arr (count lo hi:N):Prop:=
forall i,i<count ->exists ptr len,descriptor s arr(n2w i)ptr len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition witness_database_rows {F}(s:state 64 F) db arr count lo hi :=
outer_values s db (fun row=>exists i,i<count /\row=slice_address arr(n2w i)) /\
bounded_witness_rows s arr count lo hi.

Local Lemma return_expression_value {F}(s t:state 64 F)e out:
evaluate(panLang.Return e,s)=(Some(panSem.Return out),t) ->eval s e=Some out.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|]eqn:E;[|discriminate].
destruct(_<=?_);[intros [= <- _];reflexivity|discriminate].
Qed.

Local Example database_get_decl:
FLOOKUP guest_table(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],
(function_body guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_database_hit {F}(s t:state 64 F) db hash arr count lo hi ptr len:
code s=guest_table ->has_word s(strlit "db")db ->has_word s(strlit "hash")hash ->
witness_database_rows s db arr count lo hi ->
evaluate(function_body guestFn_nodedb_lookup,s)=
(Some(panSem.Return(witness_leaf_value(n2w 1)ptr len)),t) ->
exists i,i<count /\descriptor s arr (n2w i) ptr len /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C DB Hash [Values Rows] Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & result & found & final & Args & Code & Get & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite DB,Hash in Args;injection Args as <-.
unfold lookup_code in Code;rewrite C,database_get_decl in Code.
destruct(_ && _)%bool;[injection Code as <- <- <-|discriminate Code].
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(get_return_frame entry found result C Get)as Frame.
destruct(lookup_return_value entry found result Get)
as[Miss|(at_hit & value & _ & _ & Hit)].
{ subst result.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail.
rewrite FLOOKUP_UPDATE in Tail.
change(evaluate(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]),
set_var(strlit "r")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals s)found))=
(Some(panSem.Return(witness_leaf_value(n2w 1)ptr len)),final))in Tail.
pose proof(return_expression_value _ _ _ _ Tail)as Read;discriminate Read. }
subst result.
apply return_path_split in Tail;[|reflexivity];destruct Tail as[NoneFound|Yes].
{ pose proof(return_expression_value _ _ _ _ NoneFound)as Read;discriminate Read. }
lazymatch type of Yes with evaluate(_,?st)=_=>set(current:=st) in * end.
pose proof(return_expression_value _ _ _ _ Yes)as Read.
destruct(evaluated_trie_value current _ _ _ _ _ Read)as(_ & P & N).
destruct(loaded_value_address _ _ _ P)as(row & Address & _ & WordP).
assert(Binding:FLOOKUP(locals current)(strlit "r")=
Some(panSem.RStruct[ValWord(n2w 1);value]))by
(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in Address;rewrite Binding in Address;injection Address as Pointer;subst value.
destruct(loaded_value_address _ _ _ N)as(pos & AddrN & _ & WordN).
cbn[eval extra.OPT_MMAP]in AddrN;rewrite Binding in AddrN.
change(Some(ValWord(row+(n2w 8+n2w 0))%w)=Some(ValWord pos))in AddrN.
rewrite(proj1 WORD_ADD_0)in AddrN;injection AddrN as LenCell;subst pos.
assert(Own:outer_values entry db(fun address=>exists i,i<count /\address=slice_address arr(n2w i)))by exact Values.
destruct(outer_hit_owned entry found db hash row _ C eq_refl eq_refl Own Get)as(i & I & ->).
destruct(Rows i I)as(p0 & n0 & [P0 N0] & Low & High).
change(memory(state_frame found)(slice_address arr(n2w i))=panSem.Word ptr)in WordP.
change(memory(state_frame found)(slice_address arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
rewrite Frame in WordP,WordN.
change(memory s(slice_address arr(n2w i))=panSem.Word ptr)in WordP.
change(memory s(slice_address arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
change(memory s(slice_address arr(n2w i))=panSem.Word p0)in P0.
change(memory s(slice_address arr(n2w i)+n2w 8)%w=panSem.Word n0)in N0.
rewrite WordP in P0;rewrite WordN in N0;injection P0 as <-;injection N0 as <-.
exists i;repeat split;assumption.
Qed.

Import Qzc02.
Local Definition database_miss:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition database_hit:exp 64:=panLang.RStruct[Const(n2w 1);
panLang.Load One(RField 1(Var Local(strlit "r")));
panLang.Load One(Op asm.Add[RField 1(Var Local(strlit "r"));Const(n2w 8)])].

Lemma witness_database_result_shape {F}(s t:state 64 F) out:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=witness_leaf_value(n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=panSem.RStruct[ValWord(n2w 1);p;n].
Proof.
intro Run.
destruct(reaches_lexical_return (function_body guestFn_nodedb_lookup) s t out eq_refl Run)
as(e & entry & In & _ & Value).
change(List.In e[database_miss;database_hit])in In.
destruct In as[<-|[<-|[]]].
- left;injection Value as <-;reflexivity.
- right;unfold database_hit in Value.
lazymatch type of Value with eval _ (panLang.RStruct[_;?p;?n])=_=>
remember p as ptr_expr in Value;remember n as len_expr in Value end.
cbn[eval extra.OPT_MMAP]in Value.
destruct(eval entry ptr_expr)as[p|],(eval entry len_expr)as[n|];try discriminate Value.
exists p,n;injection Value as <-;reflexivity.
Qed.
End Qzc03.

Module Qzc04.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc03 Qz65 Qz46.

Open Scope N_scope.

Local Lemma descriptor_cells_before_slot {F}(s t:state 64 F) arr count lo hi slot:
w2n arr+16*count<=w2n slot ->
bounded_witness_rows s arr count lo hi ->
(forall a,a<>slot ->memory t a=memory s a) ->
bounded_witness_rows t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Keep;[exact Cell| |].
- intro E;apply(f_equal w2n)in E.
rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset in E by(pose proof(w2n_lt slot);lia);lia.
- intro E;apply(f_equal w2n)in E.
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset in E by(pose proof(w2n_lt slot);lia);lia.
Qed.

Lemma ssz_pointer_store_keeps_rows {F}(s t:state 64 F) arr i lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
bounded_witness_rows s arr i lo hi ->
(forall a,a<>slice_address arr(n2w i) ->memory t a=memory s a) ->
bounded_witness_rows t arr i lo hi.
Proof.
intros Fit Rows Keep;apply(descriptor_cells_before_slot s t arr i lo hi (slice_address arr(n2w i)));
[|exact Rows|exact Keep].
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by lia;lia.
Qed.

Theorem ssz_close_witness_row {F}(s t:state 64 F) arr p i begin finish lo hi:
w2n arr+16*(i+1)<=dimword 64 ->hi<dimword 64 ->
lo<=w2n p ->begin<=finish ->w2n p+finish<=hi ->
bounded_witness_rows s arr i lo hi ->
memory s(slice_address arr(n2w i))=panSem.Word(p+n2w begin)%w ->
memory t(slice_address arr(n2w i)+n2w 8)%w=panSem.Word(n2w(finish-begin)) ->
(forall a,a<>(slice_address arr(n2w i)+n2w 8)%w ->memory t a=memory s a) ->
bounded_witness_rows t arr(i+1)lo hi.
Proof.
intros Fit Limit L Sorted R Rows Pending Length Keep.
assert(LengthAddress:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by lia;lia. }
assert(Older:bounded_witness_rows t arr i lo hi)
by(apply(descriptor_cells_before_slot s t arr i lo hi (slice_address arr(n2w i)+n2w 8)%w);
[rewrite LengthAddress;lia|exact Rows|exact Keep]).
intros j J;destruct(N.eq_dec j i)as[->|Different];[|apply Older;lia].
exists(p+n2w begin)%w,(n2w(finish-begin));split.
- unfold descriptor;split;[rewrite Keep;[exact Pending|]|exact Length].
intro E;apply(f_equal w2n)in E;rewrite LengthAddress in E.
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset in E by lia;lia.
- rewrite frame_slot_offset,w2n_n2w,N.mod_small by lia;lia.
Qed.

Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.

Import Qz1 Qz4c Qz758 Qz3d Qz759 Qz75b Qz195.

Definition write_previous_length i finish:prog 64:=
Store(prior_length_address(strlit i))(Op asm.Sub[loc finish;loc "prev"]).




Theorem completing_ssz_descriptor {F}(s t:state 64 F) i_key finish_key arr i data previous limit lo hi:
0<i ->w2n arr+16*i<=dimword 64 ->hi<dimword 64 ->
lo<=w2n data ->w2n previous<=w2n limit ->w2n data+w2n limit<=hi ->
has_word s(strlit "arr")arr ->has_word s(strlit i_key)(n2w i) ->
has_word s(strlit finish_key)limit ->has_word s(strlit "prev")previous ->
bounded_witness_rows s arr(i-1)lo hi ->
memory s(slice_address arr(n2w(i-1)))=panSem.Word(data+previous)%w ->
evaluate(write_previous_length i_key finish_key,s)=(None,t) ->
bounded_witness_rows t arr i lo hi /\
forall a,a<>(slice_address arr(n2w(i-1))+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Positive Fit Limit L Sorted R A I Fin Prev Rows Pending Run.
assert(Addr:eval s(prior_length_address(strlit i_key))=
Some(ValWord(slice_address arr(n2w(i-1))+n2w 8)%w)).
{ rewrite(prior_length_eval s _ _ _ A I),(proj2(descriptor_offset arr(i-1)8)).
assert(Shift:i*16=(i-1)*16+16)by lia.
rewrite Shift,<-!word_add_n2w.
f_equal;f_equal;stack_removeProof.wring. }
assert(Val:eval s(Op asm.Sub[loc finish_key;loc "prev"])=
Some(ValWord(n2w(w2n limit-w2n previous)))).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite Fin,Prev.
change(Some(ValWord(limit-previous)%w)=Some(ValWord(n2w(w2n limit-w2n previous)))).
rewrite <-(n2w_w2n(limit-previous)%w)at 1;rewrite word_sub_w2n by(apply WORD_LS;exact Sorted);reflexivity. }
destruct(stored_word s t _ _ _ _ Addr Val Run)as(_ & Written & Keep).
split;[|exact Keep].
assert(Width:w2n arr+16*(i-1+1)<=dimword 64)by lia.
pose proof(ssz_close_witness_row s t arr data (i-1)(w2n previous)(w2n limit)lo hi
Width Limit L Sorted R Rows ltac:(rewrite n2w_w2n;exact Pending) Written Keep)as After.
replace(i-1+1)with i in After by lia;exact After.
Qed.

Theorem ssz_pointer_store {F}(s t:state 64 F) arr i data offset lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "o")offset ->
bounded_witness_rows s arr i lo hi ->
evaluate(put_split_pointer,s)=(None,t) ->
bounded_witness_rows t arr i lo hi /\
memory t(slice_address arr(n2w i))=panSem.Word(data+offset)%w.
Proof.
intros Fit A I P Off Rows Run.
assert(Addr:eval s(indexed_address(strlit "arr")(strlit "i")16)=
Some(ValWord(slice_address arr(n2w i))))by exact(indexed_eval _ _ _ _ _ _ A I).
assert(Val:eval s(Op asm.Add[loc "p";loc "o"])=Some(ValWord(data+offset)%w)).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite P,Off.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some(ValWord(data+offset)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_word s t _ _ _ _ Addr Val Run)as(_ & Ptr & Keep).
exact(conj(ssz_pointer_store_keeps_rows s t arr i lo hi Fit Rows Keep)Ptr).
Qed.
End Qzc04.

Module Qzc05.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Qz759 Qz75a Qz763 Qzc04 Qzc03 Qz65 Qz5 Qz3 Qz1 Qz3c Qz159 Qz1b Qz4c Qz60 Qz43 Qz46 Qz4d Qz55b Qz195 Qz7 Qza5 Qz31.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition ssz_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Lower(loc "o")(loc "first");Cmp asm.Lower(loc "len")(loc "o");
Cmp asm.Lower(loc "o")(loc "prev")]).

Local Lemma checked_ssz_row_offsets {F}(s t:state 64 F) first last next len:
code s=guest_table ->has_word s(strlit "first")first ->
has_word s(strlit "prev")last ->has_word s(strlit "o")next ->has_word s(strlit "len")len ->
evaluate(split_guard,s)=(None,t) ->
t=s /\w2n first<=w2n next /\w2n next<=w2n len /\w2n last<=w2n next.
Proof.
intros C Fst Prev Next Len Run.
change(evaluate(If ssz_offset_test(discard "ssz_fail"[Const(n2w 23)])panLang.Skip,s)=(None,t))in Run.
pose proof(normal_ssz_failure_guard s t _ _ C Run)as Guard.
rewrite(if_zero _ _ _ _ Guard),evaluate_eqn in Run;injection Run as <-.
split;[reflexivity|].
unfold ssz_offset_test,loc in Guard;cbn[eval extra.OPT_MMAP]in Guard;rewrite Fst,Prev,Next,Len in Guard.
cbn[ValWord asm.word_cmp]in Guard;rewrite !word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n next)(w2n first)),(N.ltb_spec(w2n len)(w2n next)),
(N.ltb_spec(w2n next)(w2n last));try discriminate Guard;lia.
Qed.

Local Lemma ssz_previous_test {F}(s:state 64 F) i:
i<1073741824 ->has_word s(strlit "i")(n2w i) ->
eval s(Cmp asm.Less(Const(n2w 0))(loc "i"))=Some(ValWord(if 0<?i then n2w 1 else n2w 0)).
Proof.
intros Small I;cbn[loc eval];rewrite I;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs.
unfold Zs;change(INT_MIN 64)with 9223372036854775808.
rewrite word_0_n2w,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|].
change((9223372036854775808<=?0)%N)with false.
assert(Same:((Z.of_N 0<?Z.of_N i)%Z)=(0<?i)%N).
{ destruct(Z.ltb_spec(Z.of_N 0)(Z.of_N i)),(N.ltb_spec 0 i);try lia;reflexivity. }
change (Some(ValWord(if (Z.of_N 0 <? Z.of_N i)%Z then (n2w 1:word 64) else n2w 0)) =
Some(ValWord(if (0 <? i)%N then (n2w 1:word 64) else n2w 0))).
rewrite Same;reflexivity.
Qed.

Definition partial_witness_rows {F}(s:state 64 F) arr data i previous lo hi:Prop:=
bounded_witness_rows s arr(i-1)lo hi /\
(i=0 \/memory s(slice_address arr(n2w(i-1)))=panSem.Word(data+previous)%w).

Theorem checked_ssz_row_iteration {F}(s t:state 64 F) arr data len first j previous lo hi:
code s=guest_table ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "i")(n2w j) ->
has_word s(strlit "prev")previous ->partial_witness_rows s arr data j previous lo hi ->
evaluate(split_row,s)=(None,t) ->
exists next,has_word t(strlit "i")(n2w(j+1)) /\has_word t(strlit "prev")next /\
w2n next<=w2n len /\partial_witness_rows t arr data (j+1)next lo hi.
Proof.
intros C Small Fit L R Limit A P Len First I Prev [Rows Pending] Run.
pose proof Run as Whole.
rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & final & Value & Body & ->).
destruct(op_returns_word _ _ _ _ Value)as(next & ->).
set(entry:=set_var(strlit "o")(ValWord next)s)in *.
assert(LoadLocal:forall k w,k<>strlit "o" ->has_word s k w ->has_word entry k w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
assert(Ae:has_word entry(strlit "arr")arr)by(apply LoadLocal;[discriminate|exact A]).
assert(Pe:has_word entry(strlit "p")data)by(apply LoadLocal;[discriminate|exact P]).
assert(Ie:has_word entry(strlit "i")(n2w j))by(apply LoadLocal;[discriminate|exact I]).
assert(Oe:has_word entry(strlit "o")next)by apply bind_same.
destruct(seq_done _ _ _ _ Body)as(checked & Check & Tail).
destruct(checked_ssz_row_offsets entry checked first previous next len C
(LoadLocal (strlit "first") first ltac:(discriminate) First)
(LoadLocal (strlit "prev") previous ltac:(discriminate) Prev)Oe
(LoadLocal (strlit "len") len ltac:(discriminate) Len)Check)as(-> & Starts & Bounds & Increasing).
destruct(seq_done _ _ _ _ Tail)as(mid & Maybe & Rest).
assert(BeforePointer:bounded_witness_rows mid arr j lo hi /\locals mid=locals entry).
{ unfold if_previous in Maybe;rewrite(evaluate_eqn(If _ _ _))in Maybe;cbn[evaluate_body]in Maybe.
rewrite(ssz_previous_test _ _ Small Ie)in Maybe.
destruct(N.ltb_spec 0 j)as[Pos|Zero]in Maybe.
- change(evaluate(previous_length_store,entry)=(None,mid))in Maybe.
split.
+ apply(proj1(completing_ssz_descriptor entry mid "i" "o" arr j data previous next lo hi
Pos ltac:(lia) Limit L Increasing ltac:(lia) Ae Ie Oe
(LoadLocal (strlit "prev") previous ltac:(discriminate) Prev) Rows ltac:(destruct Pending;[lia|assumption]) Maybe)).
+ exact(proj1(store_keeps_bindings _ _ _ _ Maybe)).
- change(evaluate(panLang.Skip,entry)=(None,mid))in Maybe;rewrite evaluate_eqn in Maybe.
injection Maybe as <-;split;[intros i Earlier;lia|reflexivity]. }
destruct BeforePointer as(PreviousRows & Loc).
destruct(seq_done _ _ _ _ Rest)as(u & Put & Advance).
assert(Fixed:forall k w,has_word entry k w ->has_word mid k w)
by(intros k w W;unfold has_word;rewrite Loc;exact W).
destruct(ssz_pointer_store mid u arr j data next lo hi Fit (Fixed _ _ Ae)
(Fixed _ _ Ie)(Fixed _ _ Pe)(Fixed _ _ Oe)PreviousRows Put)as(Completed & Pointer).
destruct(seq_done _ _ _ _ Advance)as(moved & MovePrev & Bump).
destruct(assignment_state _ _ _ _ MovePrev)as(o & Read & ->).
cbn[loc eval]in Read;rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),Loc,Oe in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Bump)as(idx & _ & ->).
exists next;split.
- pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl s _ I)as Step.
rewrite Whole,word_add_n2w in Step;exact Step.
- split.
+ apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]].
+ split;[exact Bounds|split;rewrite N.add_sub;[exact Completed|right;exact Pointer]].
Qed.
End Qzc05.

Module Qzc06.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz759 Qz75a Qz75b Qzc04 Qzc05 Qzc03 Qz65 Qz5 Qz3 Qz1 Qz159 Qz1b Qz4c Qz4d Qz7f Qz49 Qz8c Qz465 Qz3e Qz195.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma split_keeps_witness_inputs k:
List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
Qz3e.framed k split_row=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.

Theorem checked_ssz_rows_loop {F}(s t:state 64 F) arr data len first n i prev lo hi:
code s=guest_table ->n<1073741824 ->i<=n ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "prev")prev ->w2n prev<=w2n len ->
partial_witness_rows s arr data i prev lo hi ->
evaluate(While split_loop_test split_row,s)=(None,t) ->
exists last,has_word t(strlit "prev")last /\w2n last<=w2n len /\partial_witness_rows t arr data n last lo hi.
Proof.
intros C Small Le Fits L R Limit A P Len First Count I Prev PrevLen Rows Run.
revert C i Le A P Len First Count I prev Prev PrevLen Rows Run.
remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Code i Le Arr Data Len First Count I prev Prev PrevLen Rows Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(split_guard_value s i n I Count Le Small)in Run.
destruct(N.ltb_spec i n)as[More|Done]in Run.
2:{ injection Run as <-;assert(Same:i=n)by lia;subst i;exists prev;auto. }
cbn [ValWord negb] in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn [negb] in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[ret|]u]eqn:E in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ E)as Flow.
destruct ret;try exact(ltac:(contradiction)).
all:discriminate Run. }
destruct(checked_ssz_row_iteration (dec_clock s)u arr data len first i prev lo hi Code
ltac:(lia)ltac:(lia) L R Limit Arr Data Len First I Prev Rows E)as(next & Ix & Previous & NextLen & Filled).
assert(Keep:forall k w,List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
has_word s k w ->has_word u k w).
{ intros k w Member Old;unfold has_word;rewrite(Qz3e.framed_sound k split_row
(split_keeps_witness_inputs k Member)(dec_clock s)u None E Logic.I);exact Old. }
pose proof(panSem.evaluate_clock _ _ _ _ E)as Bound;change(clock u<=clock s-1)in Bound.
refine(IH (clock u)ltac:(lia)u eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ E)Code)
(i+1) _ _ _ _ _ _ Ix next Previous NextLen Filled Run).
- lia.
- exact(Keep (strlit "arr") arr ltac:(cbn;auto) Arr).
- exact(Keep (strlit "p") data ltac:(cbn;auto) Data).
- exact(Keep (strlit "len") len ltac:(cbn;auto) Len).
- exact(Keep (strlit "first") first ltac:(cbn;auto) First).
- exact(Keep (strlit "count") (n2w n) ltac:(cbn;auto 8) Count).
Qed.

Theorem returning_ssz_allocated_witness_rows {F}(s t:state 64 F) arr data len first n lo hi ret:
code s=guest_table ->0<n<1073741824 ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n first<=w2n len ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\bounded_witness_rows t arr n lo hi.
Proof.
intros C CountFit Fits L R Limit Range A P Len Fst Count Run.
rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & u & [= <-] & Body & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(value & z & V & Tail & ->).
assert(F0:has_word init(strlit "first")first)by(apply bind_other;[discriminate|exact Fst]).
cbn[loc eval]in V;rewrite F0 in V;injection V as <-.
set(entry:=set_var(strlit "prev")(ValWord first)init)in *.
destruct(Qz8c.seq_return_after (While split_loop_test split_row) _ _ _ _
(fun st fin r E=>byte_flow_sound (While split_loop_test split_row)eq_refl st fin(Some(panSem.Return r))E)
Tail)as(loop_end & Loop & Finish).
assert(Fixed:forall k w,k<>strlit "i" ->k<>strlit "prev" ->has_word s k w ->has_word entry k w).
{ intros k w I Prev W;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]. }
assert(Ae:has_word entry(strlit "arr")arr)by(apply Fixed;[discriminate|discriminate|exact A]).
assert(Le:has_word entry(strlit "len")len)by(apply Fixed;[discriminate|discriminate|exact Len]).
assert(Ce:has_word entry(strlit "count")(n2w n))by(apply Fixed;[discriminate|discriminate|exact Count]).
destruct(checked_ssz_rows_loop entry loop_end arr data len first n 0 first lo hi C
(proj2 CountFit)ltac:(lia)Fits L R Limit Ae
ltac:(apply Fixed;[discriminate|discriminate|exact P])Le
ltac:(apply Fixed;[discriminate|discriminate|exact Fst])Ce
ltac:(apply bind_other;[discriminate|apply bind_same])ltac:(apply bind_same) Range
ltac:(split;[intros j J;lia|auto])Loop)as(last_offset & Saved & Below & [Rows Pending]).
assert(AtEnd:forall key w, Qz3e.framed key (While split_loop_test split_row)=true ->
has_word entry key w ->has_word loop_end key w).
{ intros key w Checked Old;unfold has_word;rewrite(Qz3e.framed_sound key (While split_loop_test split_row)
Checked entry loop_end None Loop Logic.I);exact Old. }
assert(Az:has_word loop_end(strlit "arr")arr)by exact(AtEnd (strlit "arr") arr eq_refl Ae).
assert(Nz:has_word loop_end(strlit "count")(n2w n))by exact(AtEnd (strlit "count") (n2w n) eq_refl Ce).
destruct(return_after_store _ _ _ _ _ _ Finish)as(closed & Store & Exit).
destruct(completing_ssz_descriptor loop_end closed "count" "len" arr n data last_offset len lo hi
(proj1 CountFit)Fits Limit L Below R Az Nz (AtEnd (strlit "len") len eq_refl Le)Saved Rows
ltac:(destruct Pending;[lia|assumption])Store)as(AllRows & _).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & _).
unfold split_result in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body eval extra.OPT_MMAP loc]in Exit.
rewrite Loc,Az,Nz in Exit;cbn [option.OPTION_BIND] in Exit.
destruct(_<=?_)in Exit;[injection Exit as <- <-|discriminate Exit].
exact(conj eq_refl AllRows).
Qed.
End Qzc06.

Module Qzc07.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import Ast.
Import panSem panProps.
Import Qz757 Qz99d Qz759 Qz763 Qz75b Qzc06 Qz758 Qz17 Qzc03 Qz65 Qz5 Qz3 Qz1 Qz63 Qz159 Qz55b Qz2a0 Qza1 Qz195 Qz7 Qz162 Qz4b Qz49.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma return_after_ssz_check {F}(s t:state 64 F) g error next ret:
code s=guest_table ->
evaluate(Seq(If g(discard "ssz_fail"[Const error])panLang.Skip)next,s)=
(Some(panSem.Return ret),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(next,s)=(Some(panSem.Return ret),t).
Proof.
intros C Run.
destruct(returning_sequence (If g(discard "ssz_fail"[Const error])panLang.Skip)next s t ret eq_refl Run)
as(u & Guard & Rest).
pose proof(normal_ssz_failure_guard s u g error C Guard)as No.
rewrite(if_zero _ _ _ _ No),evaluate_eqn in Guard;injection Guard as <-.
exact(conj No Rest).
Qed.

Local Definition first_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Equal(loc "first")(Const(n2w 0));
Cmp asm.NotEqual(Op asm.And[loc "first";Const(n2w 3)])(Const(n2w 0));
Cmp asm.Lower(loc "len")(loc "first")]).

Lemma checked_first_witness_offset {F}(s:state 64 F) first len:
has_word s(strlit "first")first ->has_word s(strlit "len")len ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->
4<=w2n first /\w2n first<=w2n len.
Proof.
intros First Len Check.
unfold first_offset_test,loc in Check;cbn[eval extra.OPT_MMAP]in Check;rewrite First,Len in Check.
cbn[ValWord asm.word_cmp]in Check;rewrite word_lo_w2n in Check.
assert(MaskWord:(first && (n2w 3 && word_1comp(n2w 0)))%w=(first && n2w 3)%w).
{ apply(f_equal(fun x=>word_and first x));vm_compute;reflexivity. }
change(Some(ValWord(if negb(bool_decide((n2w 0:word 64)=
((if bool_decide(first=n2w 0)then n2w 1 else n2w 0) ||
((if negb(bool_decide((first && (n2w 3 && word_1comp(n2w 0)))%w=(n2w 0:word 64)))then n2w 1 else n2w 0) ||
((if w2n len<?w2n first then n2w 1 else n2w 0) || n2w 0)))%w))
then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Check.
rewrite MaskWord in Check.
destruct(bool_decide(first=n2w 0))eqn:Zero,
(bool_decide((first && n2w 3)%w=(n2w 0:word 64)))eqn:Aligned,
(N.ltb_spec(w2n len)(w2n first))as[Large|Fit];try discriminate Check.
assert(Nonzero:first<>n2w 0).
{ intro H;pose proof(proj2(bool_decide_spec _) H)as Eq;congruence. }
apply bool_decide_spec in Aligned.
assert(A:aligned 2 first).
{ apply aligned_bitwise_and;change((first && n2w 3)%w=n2w 0);exact Aligned. }
apply aligned_iff in A;change(w2n first mod 4=0)in A.
split;[|exact Fit].
destruct(N.lt_ge_cases(w2n first)4)as[H|H];[|exact H].
rewrite N.mod_small in A by exact H.
exfalso;apply Nonzero;exact(proj1(w2n_11 first(n2w 0)) A).
Qed.

Local Lemma witness_split_allocation {F}(s t:state 64 F) data len first n lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
0<n<1073741824 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
w2n first<=w2n len ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w n)] /\
bounded_witness_rows t base n lo hi /\below_split_array s t base.
Proof.
intros M Hp Base CountFit L R Limit FirstBound P Len First Count Run.
pose proof(split_allocation_prefix s t ret base n M Hp Base Count (proj2 CountFit) Run)as Keep.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M)
eq_refl Call)as(arr & H & Fit & Frontier & -> & Mem & G)end.
change(heap_ptr_at s arr) in H;unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
assert(Extent:w2n base+16*n<=dimword 64).
{ specialize(Fit(proj2 Base)).
change(w2n base+w2n((n2w n:word 64)*n2w 16)%w<=
w2n(heap_next base((n2w n:word 64)*n2w 16)%w))in Fit.
assert(Bytes:w2n((n2w n:word 64)*n2w 16)%w=16*n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Bytes in Fit.
pose proof(w2n_lt(heap_next base((n2w n:word 64)*n2w 16)%w));lia. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st) in Rest end.
assert(Context:forall key w,key<>strlit "arr" ->has_word s key w ->has_word entry key w).
{ intros key w Different W;apply bind_other;[congruence|exact W]. }
destruct(returning_ssz_allocated_witness_rows entry final base data len first n lo hi ret
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) CountFit Extent L R Limit FirstBound
(bind_same _ _ _)
(Context (strlit "p") data ltac:(discriminate) P)
(Context (strlit "len") len ltac:(discriminate) Len)
(Context (strlit "first") first ltac:(discriminate) First)
(Context (strlit "count") (n2w n) ltac:(discriminate) Count) Rest)as(Result & Rows).
exact(conj Result(conj Rows Keep)).
Qed.

Theorem returning_witness_split {F}(s t:state 64 F) data len lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->
evaluate(witness_split,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\bounded_witness_rows t arr n lo hi /\below_split_array s t base.
Proof.
intros M Hp Base L R Limit P Len Run.
change(evaluate(Seq (If(Cmp asm.Equal(loc "len")(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0)]))panLang.Skip)nonempty_witness,s)=
(Some(panSem.Return ret),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn [evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body eval loc]in Run.
rewrite Len in Run;cbn [ValWord asm.word_cmp]in Run.
destruct(bool_decide(len=n2w 0))eqn:Empty in Run.
{ cbn [ValWord negb] in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn [negb]in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn [evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists(n2w 0),0;split;[reflexivity|split;[lia|split;[intros i Below;lia|intros a _;reflexivity]]]. }
cbn [ValWord negb]in Run.
change(bool_decide((n2w 0:word 64)=n2w 0))with true in Run;cbn [negb]in Run.
rewrite(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq(If(Cmp asm.Lower(loc "len")(Const(n2w 4)))
(discard "ssz_fail"[Const(n2w 20)])panLang.Skip)offset_binding,s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_ssz_check s t _ _ _ _ (proj1 M) Run)as(_ & Offset).
destruct(returned_decl (strlit "first") One offset_read offset_tail s t ret Offset)
as(raw & after_first & Raw & Body & ->).
destruct(installed_split_first F s raw Raw)as(first & -> & Width).
set(first_entry:=set_var(strlit "first")(ValWord first)s)in *.
change(evaluate(Seq(If first_offset_test(discard "ssz_fail"[Const(n2w 21)])panLang.Skip)
count_binding,first_entry)=(Some(panSem.Return ret),after_first))in Body.
destruct(return_after_ssz_check first_entry after_first _ _ _ _ (proj1 M) Body)as(Check & BindCount).
assert(LenFirst:has_word first_entry(strlit "len")len)by(apply bind_other;[discriminate|exact Len]).
destruct(checked_first_witness_offset first_entry first len (bind_same _ _ _) LenFirst Check)
as(FirstMin & FirstBound).
destruct(returned_decl (strlit "count") One count_read count_body first_entry after_first ret BindCount)
as(count & after_count & Read & Tail & ->).
cbn [count_read count_binding nonempty_witness witness_split function_body guestFn_ssz_split_var_list
panLang.body eval]in Read.
unfold first_entry in Read.
rewrite(bind_same s (strlit "first") first)in Read;injection Read as <-.
set(n:=w2n first/4)in *.
assert(CountFit:0<n<1073741824).
{ change(w2n first<4294967296) in Width;unfold n;lia. }
assert(CountWord:word_lsr first 2=n2w n).
{ apply w2n_11;rewrite w2n_lsr,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
change(evaluate(count_body,set_var(strlit "count")(ValWord(word_lsr first 2))first_entry)=
(Some(panSem.Return ret),after_count))in Tail.
rewrite CountWord in Tail.
set(entry:=set_var(strlit "count")(ValWord(n2w n))first_entry)in *.
change(evaluate(Seq(If(Cmp asm.Lower(loc "lim")(loc "count"))
(discard "ssz_fail"[Const(n2w 22)])panLang.Skip)split_array_site,entry)=
(Some(panSem.Return ret),after_count))in Tail.
destruct(return_after_ssz_check entry after_count _ _ _ _ (proj1 M) Tail)as(_ & Alloc).
assert(Context:forall key w,key<>strlit "count" ->key<>strlit "first" ->
has_word s key w ->has_word entry key w).
{ intros key w Count First W;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]. }
destruct(witness_split_allocation entry after_count data len first n lo hi base ret
M Hp Base CountFit L R Limit FirstBound
(Context (strlit "p") data ltac:(discriminate) ltac:(discriminate) P)
(Context (strlit "len") len ltac:(discriminate) ltac:(discriminate) Len)
ltac:(apply bind_other;[discriminate|apply bind_same]) (bind_same _ _ _) Alloc)
as(Result & Rows & Keep).
exists base,n;exact(conj Result(conj (proj2 CountFit)(conj Rows Keep))).
Qed.
End Qzc07.

Module Qzc08.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc07 Qz99e Qzc03 Qz162 Qz758 Qz99d Qz17 Qz5 Qz3 Qz1 Qz159 Qz63 Qz80d Qz464 Qz51 Qz759 Qz4b Qz195 Qz80c Qz80a Qz40a Qz65.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_witness_bytes_list {F}(s t:state 64 F) data len lim lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n len<=2^32 ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->has_word s(strlit "lim")lim ->
evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\bounded_witness_rows t arr n lo hi /\(0<n ->arr=base) /\
allocated_through(w2n arr+16*n)(globals t) /\below_split_array s t base.
Proof.
intros M Hp Base L R Limit Width P Len Lim Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One])(strlit "ssz_split_var_list")
[loc "p";loc "len";loc "lim"]bytes_validation,s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite P,Len,Lim in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Pe:has_word entry(strlit "p")data)
by(unfold has_word,entry;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Le:has_word entry(strlit "len")len)
by(unfold has_word,entry;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returning_witness_split entry u data len lo hi base val M Hp Base L R Limit Pe Le Call)
as(arr & n & Result & Count & Rows & Keep).
lazymatch type of Rest with evaluate(_,?st)=_=>set(tail_entry:=st) in Rest end.
assert(Val:FLOOKUP(locals tail_entry)(strlit "r")=Some val)
by(unfold tail_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(bytes_validation_returns_split tail_entry final val ret Val Rest)as ->.
destruct(installed_split_lengths entry u base data len val M Hp (proj2 Base) Pe Le Width Call)
as(a & cnt & Answer & CntFit & _ & Origin & Allocated).
unfold split_answer in Answer;rewrite Result in Answer.
injection Answer as PtrEq CountEq;subst a.
rewrite !N.mod_small in CountEq by(change(dimword 64)with 18446744073709551616;lia).
subst cnt.
assert(C:code tail_entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3)
bytes_validation eq_refl tail_entry final _ C Rest)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory u)in Mem.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
exists arr,n;split;[exact Result|split;[exact Count|split]].
- change(bounded_witness_rows final arr n lo hi);intros i Below.
destruct(Rows i Below)as(q & sz & Ptr & Size & Bounds).
exists q,sz;unfold descriptor;rewrite Mem;exact(conj Ptr(conj Size Bounds)).
- split;[exact Origin|split].
+ change(allocated_through(w2n arr+16*n)(globals final));rewrite Global;exact Allocated.
+ intros a Before;change(memory final a=memory s a);rewrite Mem;exact(Keep a Before).
Qed.
End Qzc08.

Module Qzc09.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbfd Qzbfc Qzc08 Qzc03 Qz77e Qz777 Qz778 Qz773 Qz774 Qz2a5 Qz40a Qz17 Qz1d Qz7e Qz162 Qz2ff Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz7f Qz4c Qz4d Qz60 Qz65 Qz4b Qz759 Qz356 Qz72.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition witness_later_fields:=match witness_storage_binding with
|DecCall _ _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.

Local Definition witness_pair_store off index:prog 64:=
panLang.Store(increment(strlit "si")(n2w off))(RField index(loc "st0")).

Local Definition witness_storage_puts:prog 64:=
Seq(witness_pair_store 40 0)(Seq(witness_pair_store 48 1)witness_later_fields).

Local Definition witness_db_pointer:=Op Add[loc "wp";loc "w0"].
Local Definition witness_db_size:=Op Sub[loc "w1";loc "w0"].

Local Lemma witness_storage_shape:witness_storage_binding=
DecCall(strlit "st0")(Comb[One;One])(strlit "decode_bytes_list")
[witness_db_pointer;witness_db_size;Const(n2w 9223372036854775807);Const(n2w 1024)]
witness_storage_puts.
Proof. reflexivity. Qed.

Local Lemma witness_later_frame:input_tail_frame 56 [] witness_later_fields.
Proof. verify_input_tail. Qed.

Local Lemma storage_bytes_lookup (data len:word 64) pc ls rt:
lookup_code guest_table(strlit "decode_bytes_list")
[ValWord data;ValWord len;ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_decode_bytes_list /\
ls=(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)
|+ (strlit "lim",ValWord(n2w 9223372036854775807)) |+ (strlit "maxb",ValWord(n2w 1024))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_bytes_list")=Some
([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],
(function_body guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate].
Qed.

Local Lemma written_storage_fields {F}(s t:state 64 F) si arr n:
w2n si+96<dimword 64 ->has_word s(strlit "si")si ->
FLOOKUP(locals s)(strlit "st0")=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]) ->
evaluate(Seq(witness_pair_store 40 0)(witness_pair_store 48 1),s)=(None,t) ->
memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\
locals t=locals s /\globals t=globals s /\
(forall a,a<>(si+n2w 40)%w ->a<>(si+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Fit Si Pair Run;destruct(seq_done _ _ _ _ Run)as(u & Put40 & Put48).
destruct(store_keeps_bindings _ _ _ _ Put40)as(L & G).
destruct(store_keeps_bindings _ _ _ _ Put48)as(L' & G').
assert(V40:eval s(RField 0(loc "st0"))=Some(ValWord arr))
by(cbn [eval loc];rewrite Pair;reflexivity).
assert(V48:eval u(RField 1(loc "st0"))=Some(ValWord(n2w n)))
by(cbn [eval loc];rewrite L,Pair;reflexivity).
assert(Siu:has_word u(strlit "si")si)by(unfold has_word;rewrite L;exact Si).
destruct(stored_word s u _ _ _ _ (increment_eval _ _ _ _ Si)V40 Put40)as(_ & A & Frame1).
destruct(stored_word u t _ _ _ _ (increment_eval _ _ _ _ Siu)V48 Put48)as(_ & B & Frame2).
split.
{ rewrite Frame2;[exact A|].
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[exact B|split;[congruence|split;[congruence|]]].
intros a N1 N2;rewrite Frame2,Frame1 by assumption;reflexivity.
Qed.

Theorem returned_witness_database_fields {F}(start s t:state 64 F) (wp wlen w1 si hp scratch:word 64) lo hi ret:
mapped start ->reached Qz1d.entry_call start witness_storage_binding s ->
heap_ptr_at s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n wp ->w2n wp+w2n wlen<=hi ->hi<=2^32 ->12<=w2n w1<=w2n wlen ->
has_word s(strlit "wp")wp ->has_word s(strlit "w0")(n2w 12) ->has_word s(strlit "w1")w1 ->
has_word s(strlit "si")si ->
evaluate(witness_storage_binding,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Order Wp W0 W1 Si Run.
rewrite witness_storage_shape in At,Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Call & _ & StoresAt & Stores & ->).
set(p:=(wp+n2w 12)%w);set(len:=(w1-n2w 12)%w).
cbn [extra.OPT_MMAP witness_db_pointer witness_db_size loc eval]in Args;rewrite Wp,W0,W1 in Args.
change(Some[ValWord(wp+(n2w 12+n2w 0))%w;ValWord len;
ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some args)in Args.
rewrite(proj1 WORD_ADD_0)in Args;change(wp+n2w 12)%w with p in Args;injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite(proj1 Ms)in Look.
destruct(storage_bytes_lookup _ _ _ _ _ Look)as[-> ->].
assert(Limit64:hi<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Limit;lia).
destruct(witness_subrange wp wlen (n2w 12) w1 lo hi L R Limit64 (proj1 Order)(proj2 Order))as(Plo & Phi).
change(lo<=w2n p)in Plo;change(w2n p+w2n len<=hi)in Phi.
assert(LenFit:w2n len<=2^32)by(pose proof(N.le_0_l(w2n p));lia).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(returning_witness_bytes_list entry u p len (n2w 9223372036854775807) lo hi hp val
Ms Hp ltac:(lia) Plo Phi Limit64 LenFit ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Call)
as(arr & n & -> & Count & Rows & Origin & Allocated & _).
assert(HPu:allocated_through(w2n hp)(globals u)).
{ exact(Qz774.decoder_heap_sound (w2n hp)(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look (dec_clock s)u _ Ms ltac:(exists hp;split;[exact Hp|lia]) Call). }
pose proof(preserves_key_sound(strlit "ssz_offs")6(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look entry u _ (proj1 Ms) Call)as Scu.
lazymatch type of Stores with evaluate(_,?st)=_=>set(put_entry:=st) in * end.
assert(Sie:has_word put_entry(strlit "si")si)by(apply bind_other;[discriminate|exact Si]).
assert(Pair:FLOOKUP(locals put_entry)(strlit "st0")=
Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))
by(unfold put_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold witness_storage_puts in Stores,StoresAt.
destruct(return_after_store _ _ _ _ _ _ Stores)as(half & S40 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(done & S48 & Tail).
assert(Both:evaluate(Seq(witness_pair_store 40 0)(witness_pair_store 48 1),put_entry)=(None,done))
by(unfold witness_pair_store;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,S40;exact S48).
destruct(written_storage_fields put_entry done si arr n ltac:(pose proof(w2n_lt hp);lia) Sie Pair Both)as(A & B & Loc & G & Keep).
assert(Done:reached Qz1d.entry_call start witness_later_fields done).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ S48)].
eapply reached_child;[exact StoresAt|exact(seq_right_run _ _ _ _ S40)]. }
assert(Frame:forall a,w2n scratch+40<=w2n a ->
(w2n a<w2n si+56 \/w2n si+96<=w2n a) ->
allocated_through(w2n a+8)(globals u) ->memory final a=memory done a).
{ intros a Low Sep H.
apply(witness_later_frame F start done final si a scratch ret M Done);[|pose proof(w2n_lt hp);lia|exact Low|exact Sep|exact Tail].
split;[unfold has_word;rewrite Loc;exact Sie|split;[intros k sh Bad;discriminate Bad|]].
rewrite G;split;[exact(eq_trans Scu Sc)|exact H]. }
assert(Fields:forall off,40<=off<=48 ->memory final(si+n2w off)%w=memory done(si+n2w off)%w).
{ intros off Bound;apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
- lia.
- left;lia.
- destruct HPu as(h & H & Range);exists h;split;[exact H|lia]. }
exists arr,n;split;[exact Count|split].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Fields by lia;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Fields by lia;exact B.
+ split;[|split;[exact Origin|]].
2:{ change(allocated_through(w2n arr+16*n)(globals final)).
exact(credit_check_sound _ (unrelated_heap_floor(w2n arr+16*n)) _
(Qz774.decoder_heap_sound(w2n arr+16*n)) witness_later_fields
ltac:(vm_compute;reflexivity) done final _ (path_mapped _ _ _ _ M Done)
ltac:(rewrite G;exact Allocated) Tail Logic.I). }
change(bounded_witness_rows final arr n lo hi).
intros i Below;destruct(Rows i Below)as(q & sz & (Cell & Size) & Lower & Upper).
specialize(Origin ltac:(lia));subst arr.
destruct Allocated as(frontier & HFront & Range).
assert(CellFrame:forall k,k+8<=16 ->
memory final(hp+n2w(i*16+k))%w=memory u(hp+n2w(i*16+k))%w).
{ intros k K;rewrite Frame.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt frontier);pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
- exists frontier;split;[exact HFront|rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia]. }
exists q,sz;split;[|auto].
unfold descriptor;rewrite(proj2(descriptor_offset hp i 8)),(proj1(descriptor_offset hp i 8)).
replace(i*16)with(i*16+0)at 1 by lia.
rewrite !CellFrame by lia.
rewrite N.add_0_r;rewrite(proj1(descriptor_offset hp i 8))in Cell.
rewrite(proj2(descriptor_offset hp i 8))in Size;exact(conj Cell Size).
Qed.
End Qzc09.

Module Qzc0a.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzbfe Qzc09 Qzc03 Qz77e Qz162 Qz40a Qz17 Qz1d Qz7e Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz2ff Qz4b Qz65.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem decoded_input_witness_rows {F}(start s t:state 64 F) data bytes offset si hp scratch lo hi ret:
mapped start ->reached Qz1d.entry_call start input_witness_fields s ->
heap_ptr_at s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
has_word s(strlit "o_wit")offset ->has_word s(strlit "si")si ->
evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Offset P Len Wit Rec Run.
assert(Fit:hi<dimword 64).
{ change(2^32)with 4294967296 in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(returning_witness_storage_entry s t data bytes offset scratch hp lo hi ret
(proj1(path_mapped _ _ _ _ M At))Sc ltac:(lia)L R Fit Offset P Len Wit Run)
as(wp & wlen & w1 & w2 & entry & final & Wp & Wlen & W0 & W1 & W2 & O1 & O2 & O3 &
Lo & Hi & Keeps & G & C & Call & Mem & GEnd & Reaches).
assert(Si:has_word entry(strlit "si")si).
{ apply Keeps;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|exact Rec]. }
destruct(returned_witness_database_fields start entry final wp wlen w1 si hp scratch lo hi ret M
(Reaches _ _ At) ltac:(unfold heap_ptr_at;rewrite G;exact Hp)ScSi SiHp Heap
ltac:(rewrite G;exact Sc) Lo Hi Limit ltac:(lia) Wp W0 W1 Si Call)
as(arr & n & Count & A & B & Rows & Origin & Extent).
exists arr,n;rewrite <-Mem,<-GEnd;split;[exact Count|split;[exact A|split;[exact B|]]].
split;[unfold bounded_witness_rows,Qz65.descriptor in *;rewrite <-Mem;exact Rows|auto].
Qed.
End Qzc0a.

Module Qzc0b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz794 Qz8dd Qz76e Qz76d Qz77e Qzc0a Qzc03 Qz65 Qz1d Qz76f Qz46 Qz2ff Qz162 Qz191 Qz321 Qz2c8 Qz248 Qz5 Qz3 Qz1 Qz159 Qz1b Qz4c Qz195 Qz17 Qz774 Qz356 Qz40a Qz72 Qz2a5 Qz4b Qz63 Qz778 Qz51 Qz7e Qz243 Qzd7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition input_record_tail:=match input_record_allocation with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Local Definition witness_begin(p:prog 64):bool:=match p with
|Dec k _ _ _=>bool_decide(k=strlit "wp")|_=>false end.

Local Definition witness_input_slots:=List.map strlit["p";"len";"o_wit";"si"].

Local Lemma allocated_witness_input_rows {F}(start s t:state 64 F)
(data bytes offset si scratch:word 64) lo hi ret:
mapped start ->reached Qz1d.entry_call start input_record_allocation s ->
heap_ptr_at s si ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->has_word s(strlit "o_wit")offset ->
evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->w2n si+96<=w2n arr) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi Heap Sc L R Limit Offset P Len Wit Run.
change(reached Qz1d.entry_call start
(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]input_record_tail)s)in At.
change(evaluate(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]input_record_tail,s)=
(Some(panSem.Return ret),t))in Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Alloc & _ & BodyAt & Body & ->).
injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold lookup_code in Look;rewrite(proj1 Ms),alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 96) val
(proj1 Ms) eq_refl Alloc)as(ptr & H & Room & Top & -> & _ & G)end.
change(heap_ptr_at s ptr)in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Si:has_word entry(strlit "si")si)by apply bind_same.
assert(Initial:forall key w,key<>strlit "si" ->has_word s key w ->has_word entry key w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
assert(Site:prefix_target witness_begin witness_input_slots input_record_tail=Some input_witness_fields)
by reflexivity.
destruct(checked_prefix_path _ _ _ _ Site _ _ _ _ _ BodyAt Body)
as(witness_entry & witness_exit & Path & WitnessAt & Slots & Witness).
assert(Keep:forall k w,List.In k witness_input_slots ->has_word entry k w ->
has_word witness_entry k w)by(intros k w K W;unfold has_word;rewrite(Slots k K);exact W).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Cut & CutState).
pose proof(f_equal snd CutState)as CutGlobals.
assert(Floor:allocated_through(w2n si+96)(globals entry)).
{ exists(heap_next si(n2w 96));change(globals entry)with(globals u);rewrite G,FLOOKUP_UPDATE.
split;[reflexivity|exact(conj (Room Heap) Top)]. }
assert(Mentry:mapped entry)by exact(path_mapped _ _ _ _ M BodyAt).
assert(Extent:allocated_through(w2n si+96)(globals witness_entry)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
exact(credit_check_sound _ (unrelated_heap_floor(w2n si+96)) _
(Qz774.decoder_heap_sound(w2n si+96)) (before_mark witness_begin input_record_tail)
ltac:(vm_compute;reflexivity) entry cut _ Mentry Floor Cut Logic.I). }
assert(ScEnd:FLOOKUP(globals witness_entry)(strlit "ssz_offs")=Some(ValWord scratch)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound(strlit "ssz_offs")6)
(before_mark witness_begin input_record_tail)eq_refl entry cut _ (proj1 Mentry)Cut).
change(FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)).
rewrite G,FLOOKUP_UPDATE;exact Sc. }
destruct Extent as(base & Base & Bounds).
destruct(decoded_input_witness_rows start witness_entry witness_exit data bytes offset si base scratch lo hi ret
M WitnessAt Base ScSi (proj1 Bounds)(proj2 Bounds)ScEnd L R Limit Offset
(Keep (strlit "p") data ltac:(cbn;auto) (Initial (strlit "p") data ltac:(discriminate) P))
(Keep (strlit "len") bytes ltac:(cbn;auto) (Initial (strlit "len") bytes ltac:(discriminate) Len))
(Keep (strlit "o_wit") offset ltac:(cbn;auto 8) (Initial (strlit "o_wit") offset ltac:(discriminate) Wit))
(Keep (strlit "si") si ltac:(cbn;auto 8) Si) Witness)
as(arr & n & Count & A & B & Rows & Origin & Allocated).
assert(Answer:ret=ValWord si).
{ assert(Last:prefix_target return_mark [strlit "si"] input_record_tail=Some(panLang.Return(loc "si")))
by reflexivity.
destruct(checked_prefix _ _ _ _ Last _ _ _ _ _ BodyAt Body)as(last & r & _ & RSlots & Return).
apply returned_expression in Return;change(FLOOKUP(locals last)(strlit "si")=Some ret)in Return.
rewrite(RSlots _ (or_introl eq_refl)),Si in Return;congruence. }
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Witness)as(exit & Return & Data).
rewrite Body in Return;injection Return as <-.
pose proof(f_equal fst Data)as Mem;change(memory final=memory witness_exit)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals final=globals witness_exit)in Gl.
split;[exact Answer|exists arr,n;split;[exact Count|split]].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Mem;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Mem;exact B.
+ split.
* change(bounded_witness_rows final arr n lo hi);unfold bounded_witness_rows,descriptor in *.
rewrite Mem;exact Rows.
* split;[intros Positive;rewrite(Origin Positive);exact(proj1 Bounds)|].
change(allocated_through(w2n arr+16*n)(globals final));rewrite Gl;exact Allocated.
Qed.

Theorem decoded_stateless_witness_rows {F}(start s t:state 64 F)
(data bytes si scratch limit:word 64) lo ret:
mapped start ->reached Qz1d.entry_call start stateless_decoder_body s ->
heap_ptr_at s si ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=w2n limit ->w2n limit<=2^32 ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo(w2n limit) /\
(0<n ->w2n si+96<=w2n arr) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp Gap Heap Sc Lower Range Limit P Len Run.
destruct(outer_decoder_context start s t scratch data bytes si limit ret M At Sc Hp P Len Range Run)
as(mid & Mid & Tail & G & Ptr & Length & Fit).
destruct(outer_witness_allocation start mid t scratch (data+n2w 2)%w (bytes-n2w 2)%w si limit ret
M Mid ltac:(rewrite G;exact Sc)ltac:(unfold heap_ptr_at;rewrite G;exact Hp)
Ptr Length Gap Heap Fit Tail)
as(u & last & offset & U & Rest & E & GU & P' & _ & O & _ & L' & Upper).
assert(Base:lo<=w2n(data+n2w 2)%w).
{ rewrite frame_slot_offset;[lia|change(2^32)with 4294967296 in Limit;
change(dimword 64)with 18446744073709551616;lia]. }
destruct(allocated_witness_input_rows start u last (data+n2w 2)%w (bytes-n2w 2)%w
offset si scratch lo(w2n limit)ret M U ltac:(unfold heap_ptr_at;rewrite GU,G;exact Hp)
Gap Heap ltac:(rewrite GU,G;exact Sc) Base Fit Limit Upper P' L' O Rest)
as(Out & arr & n & Count & A & B & Rows & Older & Extent).
pose proof(f_equal fst E)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd E)as Gl;change(globals t=globals last)in Gl.
split;[exact Out|exists arr,n;rewrite Mem,Gl;split;[exact Count|split;[exact A|split;[exact B|]]]].
split;[unfold bounded_witness_rows,descriptor;rewrite Mem;exact Rows|auto].
Qed.
End Qzc0b.

Module Qzc0c.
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
Import Qz31 Qze Qz1 Qz85 Qz86 Qz84 Qz64 Qz81 Qz82.
Open Scope N_scope.

Import Qz87 Qz46.
Theorem completed_copy_preserves_older_word input base len addr (s t:state 64 HostMemory) :
w2n addr+8<=w2n base -> w2n base+len+8<=dimword 64 -> inputStart+16+len<=inputEnd ->
forall k old, k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros Below Limit Cap;change (1073741840+len<=1207959552) in Cap;revert s t.
enough (Loop:forall rem k, rem=len+7-k -> forall (s t:state 64 HostMemory) old,
k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) -> memory t addr=memory s addr)
by (intros s t k old;exact (Loop _ k eq_refl s t old)).
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Small:k+8<dimword 64) by (change (k+8<18446744073709551616);lia).
rewrite (copy_guard_test s k len I L ltac:(lia) ltac:(change (len<18446744073709551616);lia)) in Run.
destruct (N.ltb_spec k len) as [More|Done].
2:{ change (negb (bool_decide (n2w 0=(n2w 0:word 64)))) with false in Run.
injection Run as <-;reflexivity. }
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
transitivity(memory mid addr);[|apply Others;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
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
+ exact Run.
Qed.
End Qzc0c.

Module Qzc0d.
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
Import Qze7 Qz83 Qz87 Qze Qz86 Qz1 Qz49 Qz8c Qze6 Qz6f Qz4b Qz3 Qz5 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc0c Qze8.
Lemma input_tail_preserves_older_word input base addr (s t:state 64 HostMemory) ret:
w2n base<=w2n heap_limit -> w2n addr+8<=w2n base -> aligned 3 base=true ->
has_word s(strlit "len")(n2w(LENGTH input)) ->has_word s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros Base Below Al Len Ptr Oracle Host Domain E.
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
assert(Limit:w2n base+guest_input_length input+8<=dimword 64)by(change(w2n base<=2952790016)in Base;change(1073741840+guest_input_length input<=1207959552)in Cap;change(w2n base+guest_input_length input+8<=18446744073709551616);lia).
pose proof(completed_copy_preserves_older_word input base _ addr entry z Below Limit Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain Loop)as Keep.
rewrite evaluate_eqn in End;cbn [evaluate_body copy_ret copy_tail blob function_body guestFn_input_blob body eval extra.OPT_MMAP] in End.
unfold guest_input_length in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn [option.OPTION_BIND Basics.compose] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
exact Keep.
Qed.
Theorem returned_blob_preserves_older_word input base addr (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit -> w2n addr+8<=w2n base -> aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Hp B Below Align Oracle Host Domain E.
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
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
pose proof(alloc_return_ffi entry mid _ C Run) as Ffi.
destruct(evaluate_invariants _ _ _ _ Run) as (_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a) in * end.
change(memory last addr=memory s addr);transitivity(memory cont addr);[|change(memory mid addr=memory s addr);rewrite Mem;reflexivity].
refine(input_tail_preserves_older_word input base addr cont last ret B Below Align _ _ _ _ _ Tail).
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont) with (sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.
End Qzc0d.

Module Qzc0e.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz431 Qz1b Qz3e Qz191 Qz3c Qz465.
Open Scope N_scope.
Local Opaque evaluate.
Section Stores.
Context {F:Type}.
Definition store_audit (p:prog 64)(P Q Safe:state 64 F->Prop):=
(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) /\
(forall s u a e,P s ->reached p s (Store a e) u ->Safe u).
Lemma audit_strengthen p (P Q S P' Q':state 64 F->Prop):
(forall s,P' s ->P s) ->(forall s,Q s ->Q' s) ->store_audit p P Q S ->store_audit p P' Q' S.
Proof. intros A B (Post & Obs);split;intros;eauto. Qed.
Lemma audit_seq a b P I Q S:store_audit a P I S ->store_audit b I Q S ->store_audit(Seq a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;destruct(seq_done _ _ _ _ E)as(u & First & End);eauto.
- intros s u addr e H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Definition branch_pre (g:exp 64)(on:bool)(P:state 64 F->Prop)(s:state 64 F):=
P s /\exists w,eval s g=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=on.
Lemma audit_if g a b P Q S:store_audit a (branch_pre g true P)Q S ->
store_audit b (branch_pre g false P)Q S ->store_audit(If g a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
+ apply(A s t);[split;[exact H|exists w;auto]|exact E].
+ apply(B s t);[split;[exact H|exists w;auto]|exact E].
- intros s u addr e H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;destruct(negb _)eqn:On in Tail.
+ eapply SA;[split;[exact H|eexists;split;eassumption]|exact Tail].
+ eapply SB;[split;[exact H|eexists;split;eassumption]|exact Tail].
Qed.
Lemma audit_while g b (P T Safe:state 64 F->Prop):
(forall s w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->T(dec_clock s)) ->
ordinary_with_bytes b=true ->store_audit b T P Safe ->store_audit(While g b)P P Safe.
Proof.
intros Enter Ordinary (Post & Obs).
assert(All:forall fuel(s:state 64 F),clock s=fuel ->P s ->
(forall t,evaluate(While g b,s)=(None,t) ->P t) /\(forall u a e,reached(While g b)s (Store a e)u ->Safe u)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- H;split.
- intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as <-;exact H].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl].
assert(T0:T(dec_clock s))by(eapply Enter;[exact H|exact G|intro Eq;subst;discriminate On]).
destruct(evaluate(b,dec_clock s))as[[res|]v]eqn:Body;[pose proof(byte_flow_sound b Ordinary _ _ _ Body)as Fw;destruct res;try contradiction;discriminate E|].
apply(proj1(IH(clock v) ltac:(pose proof(evaluate_clock _ _ _ _ Body);cbn [clock dec_clock set_clock]in *;lia) v eq_refl (Post _ _ T0 Body)) t E).
- intros u a e R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ eapply Obs;[eapply Enter;eassumption|exact Tail].
+ match goal with D:_=None \/_=Some panSem.Continue|-_=>destruct D as[->| ->]end.
* match goal with B:evaluate(b,dec_clock s)=(None,?z)|-_=>eapply(proj2(IH(clock z) ltac:(pose proof(evaluate_clock _ _ _ _ B);cbn [clock dec_clock set_clock]in *;lia) z eq_refl (Post _ _ (Enter _ _ H ltac:(eassumption) ltac:(eassumption)) B)));exact Tail end.
* match goal with B:evaluate(b,_)=_|-_=>exact(False_rect _ (byte_flow_sound b Ordinary _ _ _ B))end. }
split;intros;eapply(proj1(All _ _ eq_refl ltac:(eassumption))) || eapply(proj2(All _ _ eq_refl ltac:(eassumption)));eassumption.
Qed.
End Stores.
End Qzc0e.

Module Qzc0f.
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

Import Qz3b.
Import Qzc0e Qz2f4 Qz5 Qz3 Qz7e Qz4bf Qz3e Qz3c Qz431.
Definition word_store_site(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition divider_read_callee(f:mlstring):=bool_decide(f=strlit "nlz32" \/f=strlit "div64by32").
Example divider_reads_closed:forallb(excluded_entry word_store_site divider_read_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Bind.
Context {F:Type}.
Lemma audit_no_store p (P Q S:state 64 F->Prop):excludes_site word_store_site divider_read_callee p=true ->
(forall s,P s ->code s=guest_table) ->(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) ->store_audit p P Q S.
Proof.
intros Ex C H;split;[exact H|intros s t a e Init R;pose proof(excluded_reach _ _ divider_reads_closed _ _ _ _ (C s Init) Ex R);discriminate].
Qed.
Lemma audit_store a e(P Q S:state 64 F->Prop):
(forall s,P s ->S s) ->(forall s t,P s ->evaluate(Store a e,s)=(None,t) ->Q t) ->store_audit(Store a e)P Q S.
Proof.
intros Good Post;split;[exact Post|intros s t x y Init R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(b & u & Edge & _)];[apply Good;exact Init|inversion Edge]].
Qed.
Lemma audit_declaration key sh e b(P T U Q S:state 64 F->Prop):
(forall s v,P s ->eval s e=Some v ->T(set_var key v s)) ->store_audit b T U S ->
(forall s t,P s ->U t ->Q(leave_local s t key)) ->store_audit(Dec key sh e b)P Q S.
Proof.
intros Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(normal_decl _ _ _ _ _ _ E)as(v & u & A & Run & ->);eauto.
- intros s t a rhs H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Lemma audit_binding key sh f args b(P T U Q S:state 64 F->Prop):divider_read_callee f=true ->
(forall s,P s ->code s=guest_table) ->
(forall s vs pc ls rt v z,P s ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->T(set_var key v(set_locals(locals s)z))) ->
store_audit b T U S ->(forall s t,P s ->U t ->Q(leave_local s t key)) ->store_audit(DecCall key sh f args b)P Q S.
Proof.
intros Leaf C Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Run & ->).
apply(Leave s u H);apply(Post _ _ (Enter _ _ _ _ _ _ _ H Look Call) Run).
- intros s t a rhs H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ match goal with A:Qz7e.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ (C s H) A Leaf)as Ex end.
pose proof(excluded_reach _ _ divider_reads_closed _ _ _ _ (child_code _ _ _ _ (C s H) Edge) Ex Tail);discriminate.
+ match goal with A:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct A as(vs & _ & Look & _)end.
eapply Obs;[eapply Enter;eassumption|exact Tail].
Qed.
End Bind.
End Qzc0f.

Module Qzc10.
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
Import Qz78e Qz436 Qz1 Qzaea Qz9e2 Qz4da Qz4d1 Qz4d9.
Import Qz996.
Import Qz9cc Qz9cd.
Import Qz9bc.
Import Qz2b8 Qz46 Qz789 Qz788 Qz18b Qz4c5 Qz3c3 Qzc0f Qz4c4 Qz7f.
Definition precheck_children f:=precheck_allowed f && negb(bool_decide(f=strlit "precheck_host_ssz_header")).
Definition scratch_slot (a:exp 64):option(word 64):=match a with
|Var Global k=>if bool_decide(k=strlit "ssz_offs") then Some(n2w 0) else None
|Op Add [Var Global k;Const n]=>if bool_decide(k=strlit "ssz_offs") then Some n else None
|_=>None end.
Lemma scratch_slot_eval {F}(u:state 64 F)a dst base off:scratch_slot a=Some off ->
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord base) ->eval u a=Some(ValWord dst) ->dst=(base+off)%w.
Proof.
intros K P A;unfold scratch_slot in K;
repeat first [discriminate K|match type of K with context[if bool_decide ?X then _ else _]=>destruct(bool_decide X) eqn:X0 in K;[apply bool_decide_spec in X0;subst|discriminate K] end|
match type of K with context[match ?x with _=>_ end]=>destruct x end];
injection K as <-;cbn[eval lookup_kvar extra.OPT_MMAP]in A;rewrite P in A;cbn[ValWord]in A;injection A as <-;try reflexivity;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition bad_scratch_store(p:prog 64):=match p with
|Store a _=>match scratch_slot a with Some n=>negb(existsb(fun off=>bool_decide(n=n2w off))[0;8;16;24])|None=>true end|StoreByte _ _=>true|_=>false end.
Example precheck_store_checks:
forallb(excluded_entry word_store_site precheck_children)(functions guestAst)=true /\
scalar_store_scope word_store_site precheck_children FEMPTY pre_tail=true /\
forallb(excluded_entry bad_scratch_store precheck_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma pre_tail_word_frame {F}(s t:state 64 F)scratch addr r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(pre_tail,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct precheck_store_checks as(W & Typed & Safe).
refine(run_memory_cell pre_tail s addr C _ (pre_tail,s)(reached_root _ _) eq_refl r t Run).
split.
- intros a rhs u dst val At A V.
destruct(scoped_stores_scalar word_store_site precheck_children W pre_tail FEMPTY Typed s u a rhs C ltac:(intros k sh Bad;discriminate Bad) At eq_refl val V)as(w & ->).
pose proof(excluded_reach _ _ Safe pre_tail s (Store a rhs) u C eq_refl At)as Good.
cbn[bad_scratch_store]in Good;destruct(scratch_slot a)as[n|]eqn:Slot;[|discriminate];apply Bool.negb_false_iff in Good;apply existsb_exists in Good as(off & In & Same);apply bool_decide_spec in Same;subst n.
pose proof(proj2(reached_keeps_key _ _ (precheck_closed(strlit "ssz_offs")) pre_tail s _ u C eq_refl At))as G.
assert(P:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
assert(D:dst=(scratch+n2w off)%w).
{ exact(scratch_slot_eval u a dst scratch _ Slot P A). }
subst dst;cbn[flatten misses_words];split;[|exact I];intro Eq;apply(f_equal w2n)in Eq;assert(off<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia);rewrite frame_slot_offset in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a rhs u dst At;pose proof(excluded_reach _ _ Safe pre_tail s (StoreByte a rhs)u C eq_refl At);discriminate.
Qed.

Import Qz49 Qz171 Qze8 Qzd Qz50.
Theorem host_precheck_older_word {F}(s t:state 64 F)scratch addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(pre_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & ret & u & Args & L & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C precheck_lookup L)as ->.
rewrite pre_shape in Body;destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after _ _ entry fin ret (shared_read_no_return _ _ _) Main)as(after & Read & Tail).
pose proof(shared_read_memory _ _ _ _ _ _ _ Read)as Mem.
pose proof(run_keeps_key _ _ (precheck_closed(strlit "ssz_offs"))(blob_length_read,entry) C eq_refl _ _ Read)as G.
assert(Ca:code after=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C)).
assert(P:FLOOKUP(globals after)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
change(memory fin addr=memory s addr);transitivity(memory after addr);[|rewrite Mem;reflexivity].
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(pre_guard,after))as[o z]eqn:Guard.
pose proof(read_only_observation (@memory 64 F) (fun _=>false) ltac:(intros f Bad;discriminate Bad) pre_guard eq_refl _ _ _ Ca Guard)as Mz.
pose proof(run_keeps_key _ _ (precheck_closed(strlit "ssz_offs"))(pre_guard,after) Ca eq_refl _ _ Guard)as Gz.
change(memory z=memory after)in Mz;destruct o;[injection Tail as _ <-;now rewrite Mz|].
rewrite(pre_tail_word_frame z fin scratch addr _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard)Ca) (eq_trans Gz P) Low Tail),Mz;reflexivity.
Qed.
End Qzc10.

Module Qzc11.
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
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz7b3 Qz774 Qz243.
Import Qzc0d Qzc10 Qz7b5 Qz789 Qz18b.
Lemma returning_tail_memory {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
End Qzc11.

Module Qzc12.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz69f Qz699 Qz68e Qz696 Qz683 Qz68d Qz5c5 Qz5bb Qz17c Qz186 Qz161 Qz183 Qz17 Qz4b Qz5 Qz3 Qz1 Qz159 Qz157 Qz562 Qz5c7 Qz162 Qz5c4 Qz63.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition database_index_owned {F}(s:state 64 F) tab keys nodes order cap rows owns :=
node_database_index s tab keys nodes order cap rows /\
(rows=0 \/owned_terminal_table s tab(n2w 256)owns).

Lemma database_ready_fields {F}(s:state 64 F) tab keys nodes order cap pos next:
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next.
Proof.
intros((Layout & Header) & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & N & _ & _).
split;[exact N|apply Header;auto].
Qed.

Lemma database_ready_terminals {F}(s:state 64 F) tab keys nodes order cap pos next owns:
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
owned_terminal_table s tab(n2w 256)owns ->
allocated_terminals s nodes(n2w 256)next owns.
Proof.
intros Ready (got_nodes & got_next & N & V & Own).
destruct(database_ready_fields _ _ _ _ _ _ _ _ Ready)as(OldNodes & OldNext).
destruct N as[_ EqN];rewrite(proj2 OldNodes)in EqN;injection EqN as <-.
destruct V as[_ EqV];rewrite(proj2 OldNext)in EqV;injection EqV as <-.
exact Own.
Qed.

Theorem database_owned_values {F}(s:state 64 F) tab keys nodes order cap rows owns:
database_index_owned s tab keys nodes order cap rows owns ->
outer_values s tab owns.
Proof.
intros [EmptyOrReady Registered];destruct EmptyOrReady as[(_ & Empty & _)|(pos & next & Ready & Count & _)].
- left;exact Empty.
- right;destruct Registered as[->|Registered];[lia|].
exact(routed_terminal_values s tab keys nodes order 32 32 cap pos next owns Ready
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
Qed.

Theorem database_set_preserves_registered_values {F}(s t:state 64 F)
tab hp keys nodes order cap rows total key value ret owns:
database_index_owned s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->owns value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
database_index_owned t tab keys nodes order cap(rows+1)owns /\
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros [Index Registered] Row Cap Fit SeparatedRanges KeyFit Hp End Low Al Ao Arrays M T K V New Run.
destruct(node_database_insert s t tab keys nodes order cap rows total key (panSem.Word value) ret
Index Row Cap Fit SeparatedRanges KeyFit M T V K Run)as(After & Keep).
split;[split;[exact After|right]|exact Keep].
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Count & Frontier)].
- subst rows.
destruct After as[(Impossible & _)|(pos & next & Ready & P & Next)];[discriminate Impossible|].
destruct(database_ready_fields t tab keys nodes order cap pos next Ready)as(Nodes & Frontier).
exists nodes,next;split;[exact Nodes|split;[exact Frontier|]].
pose proof(empty_table_set_value s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap
(panSem.Word value)ret M T V Empty (proj2 Layout)
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)(proj1 Layout)Run)as Stored.
intros i v Bound _ Value.
assert(Id:i=n2w 1).
{ rewrite <-(n2w_w2n i);f_equal;lia. }
unfold node_link in Value;rewrite Id,Stored in Value;injection Value as <-;exact New.
- destruct Registered as[->|Registered];[lia|].
exact(setter_terminal_values s t tab hp keys nodes order pos 32 32 cap next value key ret owns
Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) Hp End Low Al Ao Arrays M T V K
(or_intror eq_refl) (database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)
New Run).
Qed.
End Qzc12.

Module Qzc13.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc12 Qz69f Qz6a4 Qz6a8 Qz68e Qz696 Qz183 Qz5c5 Qz157 Qz46 Qzdb Qz5c7 Qz162 Qz562 Qz17 Qz4b Qz3 Qz1 Qz8c Qz5 Qz7 Qz2d Qz657 Qz40a Qz356.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem database_owned_above_frame {F}(s t:state 64 F) tab keys nodes order cap rows owns:
database_index_owned s tab keys nodes order cap rows owns ->
2*rows<=cap ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
database_index_owned t tab keys nodes order cap rows owns.
Proof.
intros [Index Registered] Count D B Keep.
split;[exact(database_index_below_write s t tab keys nodes order cap rows Index D B Keep)|].
destruct Index as[(Zero & _ & _)|(pos & next & Ready & P & Next)];[left;exact Zero|].
destruct Registered as[->|Registered];[lia|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Array & Tail).
assert(Slots:forall i w,i<88 ->leaf_table_slot s tab i w ->leaf_table_slot t tab i w).
{ intros i w Low [Domain Cell];split;[rewrite D;exact Domain|].
unfold gas_cell in *;rewrite Keep;[exact Cell|].
rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia. }
destruct(database_ready_fields s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(copy_terminal_values s t nodes nodes _ next _
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane;apply Keep.
assert(G:w2n(nodes:word 64)+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(bounded_node_field nodes i (n2w(8*lane))cap G)by
(try lia;destruct Lane as[->| ->];vm_compute;reflexivity).
lia.
Qed.

Theorem registered_database_set_call {F}(s t:state 64 F) tab hp keys nodes order cap rows total
key value tab_expr key_expr val_expr owns:
database_index_owned s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->eval s tab_expr=Some(ValWord tab) ->
eval s key_expr=Some(ValWord key) ->eval s val_expr=Some(ValWord value) ->owns value ->
evaluate(discard "htab_set"[tab_expr;key_expr;val_expr],s)=(None,t) ->
database_index_owned t tab keys nodes order cap(rows+1)owns /\
allocated_through (w2n order+(cap+1)*8)(globals t) /\
(forall a,outside_table tab order cap a ->memory t a=memory s a).
Proof.
intros Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M T K V New Run.
destruct(ordinary_call_exit _ _ _ _ _ Run I)
as(args & body & ls & shape & ret & u & Args & Lookup & E & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),(proj1(proj2 database_declarations))in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(database_set_preserves_registered_values entry u tab hp keys nodes order cap rows total key value ret owns
Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M eq_refl eq_refl eq_refl New E)as(After & Keep).
split;[exact After|split;[|exact Keep]].
exact(setter_keeps_frontier (w2n order+(cap+1)*8) entry u _ M
(ex_intro _ hp(conj Hp(conj Arrays Limit))) E I).
Qed.

Import Qz6a9 Qz6a5 Qz3d Qz29f Qz2f5 Qz2a5 Qz60 Qz1b Qz65.

Definition database_row_address arr count (addr:word 64):Prop :=
exists i,i<count /\addr=slice_address arr(n2w i).

Theorem registered_database_iteration {F}(s t:state 64 F)
tab keys nodes order cap rows total arr st pad out:
database_index_owned s tab keys nodes order cap rows (database_row_address arr total) ->
rows<total -> 2*total+2<=cap ->cap<dimword 64 ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd database_rows,s)=(None,t) ->
database_index_owned t tab keys nodes order cap(rows+1)(database_row_address arr total) /\
allocated_through (w2n order+(cap+1)*8)(globals t) /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros Index Row Room Cap (hp & Hp & Before & End) Low An Ao M T Arr I St Pad Out As Ap S P O Run.
rewrite db_row_shape in Run.
destruct(seq_done _ _ _ _ Run)as(mid & Hash & Rest).
destruct(seq_done _ _ _ _ Rest)as(u & Put & Advance).
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)
as(args & body & ls & shape & rv & hashed & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(scalar_load_word _ _ _ L)as(n & ->).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & B & _).
assert(HashOwned:database_index_owned mid tab keys nodes order cap rows(database_row_address arr total)).
{ apply(database_owned_above_frame s mid tab keys nodes order cap rows _ Index ltac:(lia) D B).
intros a Above;exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a
(proj1 M) St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia) Hash). }
pose proof(f_equal (@locals 64 F) Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound (strlit "mpt_hash_scratch") 6)
db_hash eq_refl s mid _ (proj1 M) Hash);exact Out. }
assert(Heap:heap_ptr_at mid hp).
{ unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") 6)
db_hash eq_refl s mid _ (proj1 M) Hash);exact Hp. }
assert(RowValue:eval mid db_offset=Some(ValWord(slice_address arr(n2w rows)))).
{ apply indexed_eval;unfold has_word;rewrite LocalsSame;assumption. }
assert(Own:database_row_address arr total(slice_address arr(n2w rows)))by(exists rows;auto).
pose proof(w2n_lt tab)as Limit.
destruct(registered_database_set_call mid u tab hp keys nodes order cap rows total out
(slice_address arr(n2w rows))(Var Local(strlit "t"))db_key db_offset _
HashOwned Row Room Cap ltac:(right;lia) ltac:(lia) Heap End Low An Ao Before
(mapped_preserved _ _ _ _ Hash M) ltac:(cbn[eval];rewrite LocalsSame;exact T) Key RowValue Own Put)
as(New & HeapU & Outside).
destruct(assignment_state _ _ _ _ Advance)as(updated & _ & ->).
split;[exact New|split;[exact HeapU|]].
intros a S0 P0 O0 A;change(memory u a=memory s a);rewrite(Outside a(or_introl A)).
exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a
(proj1 M) St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End Qzc13.

Module Qzc14.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc12 Qzc13 Qzc03 Qz69f Qz40a Qz5bb Qz5c5 Qz6a0 Qz186 Qz183 Qz46 Qz162 Qz161 Qzdb Qz68d Qza4 Qz561 Qz699 Qz68e Qz185 Qz157.

Open Scope N_scope.

Definition owned_witness_database {F}(s:state 64 F) tab arr n lo hi:Prop:=
exists keys nodes order cap,
database_index_owned s tab keys nodes order cap n (database_row_address arr n) /\
2*n<=cap /\allocated_through(w2n order+(cap+1)*8)(globals s) /\
bounded_witness_rows s arr n lo hi.

Lemma owned_witness_database_lookup {F}(s:state 64 F) tab arr n lo hi:
owned_witness_database s tab arr n lo hi ->witness_database_rows s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & _ & _ & Rows).
split;[exact(database_owned_values s tab keys nodes order cap n _ Index)|exact Rows].
Qed.

Local Lemma ready_in_kept_interval {F}(s t:state 64 F) tab keys nodes order cap pos next (bound:word 64):
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
w2n order+(cap+1)*8<=w2n bound ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
ready_routed_table t tab keys nodes order 32 32 cap pos next.
Proof.
intros Ready Hi Dom Endian Keep.
set(bridge:=set_memory(fun a=>if w2n a+8<=?w2n bound then memory s a else memory t a)s).
assert(First:unchanged_around_bytes s bridge(w2n bound)(dimword 64-w2n bound)).
{ intros a [Below|Above];unfold bridge;cbn [set_memory memory].
- rewrite(proj2(N.leb_le _ _) Below);reflexivity.
- pose proof(w2n_lt a);pose proof(w2n_lt bound);lia. }
assert(R:ready_routed_table bridge tab keys nodes order 32 32 cap pos next).
{ exact(ready_after_external_write s bridge tab keys nodes order 32 32 cap pos next
bound (dimword 64-w2n bound) Ready Hi First eq_refl eq_refl). }
apply(ready_after_separated_write bridge t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)R).
- right;change(0+w2n tab<=w2n tab);lia.
- intros a [Impossible|Above];[change(w2n a+8<=0)in Impossible;lia|].
unfold bridge;cbn [set_memory memory].
destruct(N.leb_spec(w2n a+8)(w2n bound))as[Below|];[apply Keep;[exact Above|exact Below]|reflexivity].
- exact Dom.
- exact Endian.
Qed.

Theorem database_owned_interval_frame {F}(s t:state 64 F) tab keys nodes order cap n owns (bound:word 64):
database_index_owned s tab keys nodes order cap n owns ->
w2n order+(cap+1)*8<=w2n bound ->2*n<=cap ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
database_index_owned t tab keys nodes order cap n owns.
Proof.
intros [Index Registered] Hi Count Dom Endian Keep.
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Sized)].
- split;[left|left;exact Zero].
destruct(proj1(proj1 Layout))as(Head & Node & Tail).
assert(Header:forall off,off<88 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
split;[exact Zero|split;[unfold root_known_empty;rewrite Header by lia;exact Empty|]].
apply(transport_fresh_layout s t tab keys nodes order (n2w 0) 32 32 cap (n2w 1));[|exact Layout].
intros off w Small _ (D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- split.
+ right;exists pos,next;split;[eapply ready_in_kept_interval;eassumption|exact Sized].
+ destruct Registered as[->|Registered];[left;reflexivity|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Node & Tail).
assert(Slots:forall i w,i<88 ->leaf_table_slot s tab i w ->leaf_table_slot t tab i w).
{ intros i w Low [Domain Cell];split;[rewrite Dom;exact Domain|].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];
rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
destruct(database_ready_fields s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(copy_terminal_values s t nodes nodes _ next _
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt bound);lia).
assert(IndexBound:w2n i<=cap)by lia.
apply Keep;destruct Lane as[->| ->];rewrite(bounded_node_field _ _ _ _ Fit IndexBound)by reflexivity.
all:change(8*1)with 8;change(8*3)with 24.
all:change(w2n(n2w 8:word 64))with 8;change(w2n(n2w 24:word 64))with 24.
all:lia.
Qed.

Theorem owned_witness_database_keeps {F}(s t:state 64 F) tab arr n lo hi (bound:word 64):
owned_witness_database s tab arr n lo hi ->heap_ptr_at s bound ->
allocated_through(w2n bound)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
bounded_witness_rows t arr n lo hi ->owned_witness_database t tab arr n lo hi.
Proof.
intros (keys & nodes & order & cap & Index & Count & (old & Old & Extent) & _)
Hp (frontier & Frontier & Next) Dom Endian Keep Rows.
unfold heap_ptr_at in Hp;rewrite Hp in Old;injection Old as <-.
exists keys,nodes,order,cap;split.
- exact(database_owned_interval_frame s t tab keys nodes order cap n _ bound
Index (proj1 Extent) Count Dom Endian Keep).
- split;[exact Count|split;[|exact Rows]].
exists frontier;split;[exact Frontier|lia].
Qed.
End Qzc14.

Module Qzc15.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzc12 Qzc13 Qzc03 Qz6a7 Qz6a5 Qz65 Qz46 Qz1 Qz2 Qz17 Qz5 Qz3 Qz40a Qz2f5 Qz2a5 Qz465 Qz31 Qz43 Qz48 Qzc14.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma descriptor_rows_stay {F}(s t:state 64 F) (arr tab:word 64) count lo hi:
w2n arr+16*count<=w2n tab ->bounded_witness_rows s arr count lo hi ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->
bounded_witness_rows t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
destruct(Cell)as[P N];unfold descriptor.
assert(Range0:w2n(slice_address arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(descriptor_offset arr i 8));apply frame_slot_offset;pose proof(w2n_lt tab);lia. }
assert(Range8:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split.
- rewrite Keep;[exact P|rewrite Range0;lia|rewrite Range0;lia].
- rewrite Keep;[exact N|rewrite Range8;lia|rewrite Range8;lia].
Qed.

Theorem returned_witness_database_rows {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi:
mapped s ->database_index_owned s tab keys nodes order cap 0 (database_row_address arr(w2n count)) ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")count ->
has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(row_loop,s)=(None,t) ->
owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao Zero N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
set(owns:=database_row_address arr(w2n count))in *.
set(Inv:=fun(z:state 64 F)i=>
mapped z /\database_index_owned z tab keys nodes order cap i owns /\
allocated_through (w2n order+(cap+1)*8)(globals z) /\
has_word z(strlit "i")(n2w i) /\has_word z(strlit "n")count /\
has_word z(strlit "t")tab /\has_word z(strlit "slice_arr")arr /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
bounded_witness_rows z arr(w2n count)lo hi).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
assert(Loop:forall z u i,Inv z i ->i<=w2n count ->evaluate(row_loop,z)=(None,u) ->
owned_witness_database u tab arr(w2n count)lo hi).
{ intros z;remember(clock z)as fuel;revert z Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z -> u i (Map & Idx & H & Ix & Nn & Tz & Az & Ks & Kp & Ko & Descs) Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst database_rows))as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Clock in E;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd database_rows,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(byte_flow_sound (snd database_rows) eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n count).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Q;subst v;discriminate On))
as(j & n & J & W & Hlt).
unfold has_word in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as <-;injection W as <-.
rewrite w2n_n2w,N.mod_small in Hlt by(pose proof(w2n_lt count);lia);exact Hlt. }
destruct(SeparatedRanges ltac:(lia))as(S & P & O).
destruct(registered_database_iteration (dec_clock z)mid tab keys nodes order cap i(w2n count)arr st pad out
Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next & HeapMid & Keep).
pose proof(evaluate_clock _ _ _ _ R)as ClockBound;change(clock mid<=clock z-1)in ClockBound.
apply(IH(clock mid)ltac:(lia)mid eq_refl u (i+1));[|lia|exact E].
unfold Inv;refine(conj _ (conj Next (conj HeapMid (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
+ exact(mapped_preserved _ _ _ _ R Map).
+ pose proof(nested_stride_sound (strlit "i")(snd database_rows)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "n")(snd database_rows)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "t")(snd database_rows)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "slice_arr")(snd database_rows)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "keccak_st")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ks.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "keccak_pad")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Kp.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "mpt_hash_scratch")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ko.
+ apply(descriptor_rows_stay z mid arr tab(w2n count)lo hi Fits Descs).
intros a A Before;apply Keep;lia.
- injection E as <-.
assert(Finished:i=w2n count).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(cmp_lower_false z (Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X.
change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-.
rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt count);lia);lia. }
subst i;exists keys,nodes,order,cap;split;[exact Idx|split;[lia|exact(conj H Descs)]]. }
exact(Loop s t 0 Start ltac:(lia) Run).
Qed.
End Qzc15.

Module Qzc16.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qzc0b Qz770 Qze8 Qze Qzc11 Qz795 Qz778 Qz789 Qz788 Qz797 Qz790 Qz791 Qz78f Qz78c Qz437 Qz1a0 Qza Qz6e9 Qz431 Qz7e Qz2a0 Qz1b Qz46 Qz40a Qzc14 Qzc03 Qz4b Qz162 Qz1 Qz5 Qz3 Qz17 Qz1d Qz786 Qz18b Qz230 Qz2ff Qz78d Qz22 Qz6ed Qz1db Qza1 Qz9 Qz1a3 Qz195 Qzc15 Qz4d.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Definition valid_input_witness_rows {F}(s:state 64 F)(si arr:word 64) count lo:Prop:=
count<1073741824 /\
memory s(si+n2w 40)%w=panSem.Word arr /\
memory s(si+n2w 48)%w=panSem.Word(n2w count) /\
bounded_witness_rows s arr count lo(w2n si) /\
(0<count ->w2n si+96<=w2n arr).

Definition installed_witness_descriptors {F}(s:state 64 F)(si:word 64) lo:Prop:=
exists arr count,valid_input_witness_rows s si arr count lo /\
allocated_through(w2n arr+16*count)(globals s).

Lemma valid_input_witness_rows_frame {F}(s t:state 64 F)(si arr fin:word 64) count lo:
w2n si+56<=w2n fin ->w2n arr+16*count<=w2n fin ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory s a) ->
valid_input_witness_rows s si arr count lo ->valid_input_witness_rows t si arr count lo.
Proof.
intros Span Extent Keep (Small & A & N & Rows & Lower).
unfold valid_input_witness_rows.
assert(Offset:forall off,off<=48 ->w2n(si+n2w off)%w=w2n si+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt fin);lia).
rewrite !Keep by(rewrite Offset by lia;lia).
repeat split;try assumption.
destruct(N.eq_dec count 0)as[->|Positive];[intros i I;lia|].
apply(descriptor_rows_stay s t arr fin count lo (w2n si) Extent Rows).
intros a At Fit;apply Keep;[specialize(Lower ltac:(lia));lia|exact Fit].
Qed.

Local Lemma returned_tail_actual_state {F}(s t:state 64 F) fn args ret:
evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->
exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)fn vs=Some(body,(ls,sh)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.

Local Theorem host_blob_installs_witness_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1d.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\installed_witness_descriptors t si (w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & body & ls & shape & val & z & last & [= <-] & Look & _ & Call & _ & Cont & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One])))
by(vm_compute;reflexivity).
rewrite C in Look.
pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>
destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call)
as(-> & Size & NewHeap & Bytes & Ceiling & NewScratch)
end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after_read:=st)in * end.
pose proof(proj1(path_mapped _ _ _ _ M Cont))as Code.
destruct(returned_tail_actual_state _ _ _ _ _ Tail)
as(vs & body' & ls' & sh' & finish & Args & Lookup & Read & ->).
assert(Actual:vs=[ValWord base;ValWord(n2w(LENGTH input))])
by(exact(f_equal(fun x=>match x with Some v=>v|None=>[] end)(eq_sym Args))).
subst vs.
assert(CallEntry:Qz7e.entry_call after_read (strlit "decode_stateless_input")
[RField 0(loc "inp");RField 1(loc "inp")] body' ls' sh').
{ eexists;split;[exact Args|split;[exact Lookup|]].
intro Zero;rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail.
rewrite Args,Lookup,Zero in Tail;discriminate Tail. }
assert(Visit:reached Qz1d.entry_call start body' (set_locals ls'(dec_clock after_read))).
{ eapply reached_child;[exact Cont|eapply called_run;exact CallEntry]. }
assert(Decoder:FLOOKUP guest_table(strlit "decode_stateless_input")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decoder in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as BP LS RT;subst body' ls' sh'|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *.
change(guest_input_length input)with(w2n(n2w(LENGTH input):word 64))in Bytes.
assert(P:has_word entry(strlit "p")base)by reflexivity.
assert(N:has_word entry(strlit "len")(n2w(LENGTH input)))by reflexivity.
change(w2n si<=2952790016)in Ceiling.
destruct(decoded_stateless_witness_rows start entry finish base (n2w(LENGTH input))si scratch si (w2n base)ret
M Visit NewHeap ltac:(lia) Ceiling ltac:(change(FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch));rewrite NewScratch;exact Sc)
(N.le_refl _)ltac:(lia)ltac:(change(w2n si<=4294967296);lia) P N Read)
as(Out & arr & count & Small & A & B & Rows & Older & Alloc).
split;[exact Out|exists arr,count].
exact(conj (conj Small(conj A(conj B(conj Rows Older)))) Alloc).
Qed.

Local Theorem host_decoder_installs_witness_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz1d.entry_call start(function_body guestFn_decode_host_input)s ->
heap_ptr_at s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(function_body guestFn_decode_host_input,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\installed_witness_descriptors t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl Run)as(u & Pre & Tail).
assert(Visit:reached Qz1d.entry_call start host_blob_binding u)
by(eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input(guestHostMemory input)s u Map(conj Oracle Host)Pre)as(O & H).
pose proof(host_precheck_globals s u (strlit "heap_ptr") (proj1 Map)Pre)as Heap.
pose proof(host_precheck_globals s u (strlit "ssz_offs") (proj1 Map)Pre)as Scratch.
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(host_blob_installs_witness_descriptors input start u t base scratch ret M Visit
ltac:(unfold heap_ptr_at;rewrite Heap;exact Hp)ltac:(rewrite Scratch;exact Sc)
Low Fit Al O H (eq_trans Shared Dom)Tail).
Qed.

Local Theorem returning_input_call_witness_descriptors input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz1d.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\installed_witness_descriptors t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
unfold input_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[pc [ls shape]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Call;[destruct exit|];
try lazymatch type of Run with (Some _,_)=(None,_)=>discriminate Run end.
- assert(Entry:Qz7e.entry_call s(strlit "decode_host_input")[]pc ls shape)
by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Call with evaluate(_,?en)=_=>
assert(Visit:reached Qz1d.entry_call start pc en)
by(eapply reached_child;[exact At|eapply called_run;exact Entry])
end.
rewrite C in L;pose proof(Qz1a0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L)as ->.
lazymatch type of Call with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>
destruct(host_decoder_installs_witness_descriptors input start en u base scratch rv M Visit
Hp Sc Low Fit Al Oracle Host Dom Call)as(-> & Descs)
end.
destruct(negb _)in Run;[discriminate Run|].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Descs].
- destruct(bool_decide _)in Run;[|discriminate Run].
destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_ && _)%bool in Run;[|discriminate Run].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact Run].
Qed.

Theorem installed_input_witness_rows input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call(set_clock k s0)input_call s ->
evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\installed_witness_descriptors t si(w2n base).
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qz437.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base(initial_ssz_offset_literal _ _ D)eq_refl At)
as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input)by exact(eq_trans Ffi(entry_ffi_decls _ _ _ D)).
exists base;split;[exact Hp|].
exact(returning_input_call_witness_descriptors input start s t base scratch M At Hp Sc Low Fit Align
ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D))Run).
Qed.
End Qzc16.

Module Qzc17.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.
Import Qz9cd Qz99a Qz5eb Qz5ea.
Example block_digit_init_exclusion:
forallb(excluded_entry block_allocation_mark after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_digit_block_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark after_init_name a=true ->block_allocation_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ block_digit_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem block_record_digit_workspace {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
block_allocation_mark p=true ->reached Qz1d.entry_call s p u ->
exists ws,FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_block_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_block_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_block_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_digit_block_record (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_digit_block_record (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_digit_block_record workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[exact(Stable p u T6)|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor after_workspace f (w2n ws+640) Cf _ block_allocation_mark (proj2 block_record_floor_checks)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qzc17.

Module Qzc18.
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
Import Qz891 Qz88b Qz436 Qz400.
Import Qz78e Qz89f Qz317 Qz31b.
Import Qz8c3.
Import Qzb9e Qz78f.
Import Qzbf8 Qz5eb Qz5ea Qzc17.
Import Qz99a.
Example workspace_excludes_decoder:
List.forallb(excluded_entry decode_mark after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_decoder_workspace {F} b(s u:state 64 F)p:code s=guest_table ->decode_mark p=true ->
reached(Seq workspace_start b)s p u ->exists t,evaluate(workspace_start,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ workspace_excludes_decoder workspace_start _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem input_digit_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached Qz1d.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_input_key first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_input_key sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_input_key sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_input_key mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_input_key mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_decoder_workspace _ e u p (proj1 Me) Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(mapped_preserved _ _ _ _ Init Me)as Mf.
refine(runtime_heap_floor after_workspace f (w2n ws+640)(proj1 Mf) _ decode_mark (proj2 input_key_checks) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros z y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf) ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct z;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qzc18.

Module Qzc19.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz8de Qz7ae Qz793 Qz812 Qz8f0 Qz8ef.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz8f1 Qz787 Qz770 Qze8 Qze Qz786 Qz778 Qz1a0.
Import Qz8f2 Qz78a Qz789 Qz788 Qz18b Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qzbd5 Qz7b2 Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431 Qz7b7 Qz7b6 Qz2f5 Qz2a5 Qz1b.
Import Qzbd6 Qzbd7 Qz7c8 Qz74c Qz8ef Qz805 Qz7dd Qz7c6 Qz72 Qz40a.
Local Opaque guestAst evaluate_decls.
Import Qzbd8 Qz7b5 Qz7b4 Qz7b3.
Import Qzbdb Qz400 Qz436 Qz5f.
Import Qzbe0 Qz890 Qz2f5 Qz2a0.
Import Qzbf9 Qzbf3 Qzbfa Qzbfb Qz99b Qz891 Qz798 Qzc16 Qzc18 Qz5eb.
Theorem setup_attempt_descriptors input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qz437.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold heap_ptr_at in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(installed_input_witness_rows input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold heap_ptr_at in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists (w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End Qzc19.

Module Qzc1a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Import Qz7a6.
Theorem validated_headers_preserve_cell {F}(s t:state 64 F) hp fp sp st pad a ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hp ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O St Pad As Ap S B Low E;destruct(returning_header_count _ _ _ E) as(n & N & Cap).
destruct(allocated_header_arrays s t n hp ret (proj1 M) N (proj1 P) (proj1(proj2 O)) E)
as(b & last & Body & Mem & Hs & Hashes & Nb & Ph & _ & Hroom & Droom & Limit & Cb & Db & Gb & End).
set(hashes:=heap_next hp(n2w(w2n n*8+8))) in *;set(top:=heap_next hashes(n2w(w2n n*32+32))) in *.
assert(Mb:mapped b) by(split;[exact Cb|rewrite Db;exact(proj2 M)]).
assert(Keep:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gb,!FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pb:arena_pointers b top fp sp).
{ split;[exact Ph|];split;rewrite Keep by discriminate;apply P. }
assert(Ob:ordered_arenas top fp sp).
{ destruct O as(Base & Hi & Fp & Sp & Hsp & Ah & Af & Asp);change(w2n top<=scratchStart) in Limit.
repeat split;try assumption;try lia;apply aligned_align. }
assert(Nc:has_word b(strlit "n")(n2w(w2n n))) by(rewrite n2w_w2n;exact Nb).
destruct(parsed_header_array_frame b last hp hashes top fp sp (w2n n) st pad a ret Mb Pb Ob Hs Hashes Nc Cap
ltac:(rewrite Keep by discriminate;exact St) ltac:(rewrite Keep by discriminate;exact Pad) As Ap S B Low Hroom Droom Body)
as(fin & Grow & Pf & Of & Saved).
unfold memory_globals in End;injection End as Mt Gt.
exists fin;split;[lia|];split;[unfold arena_pointers;rewrite Gt;exact Pf|];split;[exact Of|rewrite Mt,Saved,Mem;reflexivity].
Qed.
End Qzc1a.

Module Qzc1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Import Qz7a6.
Import Qz799 Qz79a Qzc1a Qz46 Qz40a.
Import Qz436 Qz435 Qz2f5 Qz400.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys :
keeps_key (strlit "keccak_st") after_keccak_init headers_body &&
keeps_key (strlit "keccak_pad") after_keccak_init headers_body = true.
Proof. vm_compute;reflexivity. Qed.
End Qzc1b.

Module Qzc1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz799 Qz48.
Definition headers_body:=function_body guestFn_validate_headers.
Definition headers_result_shape:=Comb [One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh") headers_result_shape (strlit "validate_headers")
[header_load(strlit "si")72;header_load(strlit "si")80] headers_after.
Proof. reflexivity. Qed.
Import Qzbfa Qz99b Qz79a Qz799.
Lemma setup_reads_payload {F}(s u:state 64 F) p si pl:
reached attempt_body s p u ->tail_marker p=true ->
has_word s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\has_word v(strlit "pl")pl /\has_word v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(scalar_load_word _ _ _ H) as(ptr & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 0) Si) H) as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply bind_same|apply bind_other;[discriminate|exact Si]]].
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More) as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;injection H as <- end;exact More.
Qed.
Theorem setup_passes_headers {F}(s u:state 64 F) p si:
code s=guest_table ->has_word s(strlit "si")si ->
reached attempt_validation s p u ->tail_marker p=true ->
exists arr n en mid ret,
gas_cell s si 72=panSem.Word arr /\gas_cell s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\has_word en(strlit "arr")arr /\has_word en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl) as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _) end.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")72)) as[a|] eqn:A;[|discriminate Args].
destruct(eval s(header_load(strlit "si")80)) as[b|] eqn:B;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(arr & ->);destruct(scalar_load_word _ _ _ B) as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E) as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v)) in V;injection V as <- end.
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) A)|].
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) B)|].
repeat split;assumption || reflexivity.
Qed.
End Qzc1c.

Module Qzc1d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz162.
Import Qz19f Qz70 Qz4c Qz51 Qz464 Qz3e Qz17 Qz4d Qz79b.
Import Qz79c Qz194 Qz3a6.
Import Qz97 Qz8c Qz52.
Import Qz79d Qz71 Qz6c.
Import Qz79e.
Import Qz79f Qza6 Qz397 Qzb2 Qz2a0 Qz49 Qz68 Qz5f Qz63.
Import Parameters.
Import Qz7a0 Qz46.
Import Qz6a3 Qz7a1 Qz7a2 Qz195 Qz3fc Qz2a0 Qz123 Qz2a5 ProtectedGlobal Qz3e Qz8c Qz26 Qz2ff Qz7 Qz1a2.
Import alignment.
Import Qz7a3 Qz305.
Import Qz7a4 Qz6 Qz2.
Import Qz7a5 Qz3c Qz51.
Import Qz7a6.
Import Qz799 Qz79a Qzc1a Qz46 Qz40a.
Import Qz436 Qz435 Qz2f5 Qz400.
Local Opaque guestAst evaluate functions.
Import Qzc1b Qz890 Qzc1c Qz99b Qz9a6.
Theorem setup_header_workspace {F}(s u:state 64 F) p si pl high st pad out:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->has_word s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qz799.attempt_validation s p u ->tail_marker p=true ->
exists v,reached Qz79a.headers_after v p u /\mapped v /\database_workspace v high st pad out /\
has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\
forall a,w2n si<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M ((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out) Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P) in Ptr;injection Ptr as <-.
destruct(setup_passes_headers s u p si (proj1 M) Si Path Mark) as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:arena_pointers en hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
pose proof(fun a L R Top=>validated_headers_preserve_cell en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) As Ap L R Top Run) as Keep.
destruct(Keep si S B ltac:(lia)) as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(mapped_preserved _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart) in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _) headers_scratch_keys) as(Ks & Kp).
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ts & Tp).
split;[etransitivity;[exact(run_keeps_key _ _ Ts (_,en) (proj1 Me) Ks _ _ Run)|cbn [snd];rewrite G;exact St]|].
split;[etransitivity;[exact(run_keeps_key _ _ Tp (_,en) (proj1 Me) Kp _ _ Run)|cbn [snd];rewrite G;exact Pad]|].
etransitivity;[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me) eq_refl _ _ Run)|cbn [snd];rewrite G;exact Out]. }
split;[apply bind_other;[discriminate|exact Si]|];split;[apply bind_other;[discriminate|exact Pl]|].
intros a Low High;destruct(Keep a ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qzc1d.

Module Qzc1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz46 Qz63 Qz70 Qz3c Qz191 Qza5 Qz4d Qz195 Qz4c Qz159 Qz3e Qz180 Qz7f Qz760 Qz773.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7b1 Qz7e3 Qz75e Qz80e Qz80d.
Import Qz49 Qz8c Qz322.
Import Qz7e5 Qz766 Qz3d Qzd Qz763.
Import Qz75d Qz80f Qz7e9 Qz7e Qz1a3.
Import Qz810.
Lemma store_offset_interval {F} keys:forall off tail (s t:state 64 F) scratch (v:string->word 64) ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->has_word s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off \/ w2n scratch+off+8*N.of_nat(List.length keys)<=w2n a ->memory u a=memory s a) /\
(forall root start,reached root start (store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Run).
destruct(stored_word s b _ (loc k) _ (v k) (scratch_field_address s scratch off G)(L k (or_introl eq_refl)) Put) as(_ & W & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G) ltac:(intros key K;unfold has_word;rewrite Loc;apply L;right;exact K) ltac:(lia) Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off) by(apply frame_slot_offset;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by(left;lia);exact W|exact Fields]|].
split;[|split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body]].
intros a B;cbn [List.length] in B;rewrite Nat2N.inj_succ in B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n) in Eq;lia.
Qed.
End Qzc1e.

Module Qzc1f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz810 Qz811 Qz769 Qz768 Qz2a0 Qz123 Qz464 Qz51 Qz2ff Qz8c.
Import Qz812 Qzc1e.
Theorem checked_request_frame {F}(start s t:state 64 F) scratch lo vh rq len ret:
mapped start ->reached Qz1d.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
exists b,reached Qz1d.entry_call start input_payload_binding b /\evaluate(input_payload_binding,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len /\(forall addr,w2n scratch+24<=w2n addr ->memory b addr=memory s addr).
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite request_offset_instructions in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl") then lo else if bool_decide(k="o_vh") then vh else rq).
assert(V:forall k,In k new_request_offsets ->has_word s(strlit k)(v k)) by(intros k [<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(store_offset_interval new_request_offsets 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia) E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & Keep & Path & Run).
destruct(returning_sequence check_request_offsets input_payload_binding _ _ _ eq_refl Run) as(b & Check & Body).
pose proof(Path _ _ Site) as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc)) as C.
assert(R:reached Qz1d.entry_call start input_payload_binding b) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(request_interval_order c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc) ltac:(unfold has_word;rewrite Lc;exact Len) E0 E1 E2 Check) as(A & B & D).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c b _ C Check) as Clean.
assert(Lb:locals b=locals c) by(destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|];split;[exact A|];split;[exact B|];split;[exact D|].
intros addr High;rewrite(f_equal fst Clean:memory b=memory c);apply Keep;right;change(w2n scratch+0+24<=w2n addr);lia.
Qed.
End Qzc1f.

Module Qzc20.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qz81 Qz384 Qz82 Qz29f Qz29e Qz321 Qz191 Qz7e Qz195 Qzd7 Qz5 Qz3 Qza5 Qz4c Qz4d Qz7f Qz1 Qzdb Qz51 Qz58.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition decoder:=function_body guestFn_decode_payload.
Definition gas_store:=Store(increment(strlit "pl")(n2w 88)) gas_expression.
Definition field_mark(p:prog 64):=match p with Seq(Store(Op Add [Var Local k;panLang.Const off]) _) _=>
bool_decide(k=strlit "pl" /\ off=n2w 88)|_=>false end.




Fixpoint protects_field (key:mlstring) (slot:word 64) (p:prog 64):bool:=
match p with
| Seq(Store(Op Add [Var Local k;panLang.Const off])(Op _ _)) q=>
bool_decide(k=key /\ off<>slot) && protects_field key slot q
| panLang.Return(Var Local k)=>bool_decide(k=key)
| _=>false end.
End Qzc20.

Module Qzc21.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz793 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz82 Qz81 Qz7f Qz48 Qz4c.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz796 Qz22 Qza Qz230.
Import Qz797 Qz795 Qze8 Qz7af Qz7b0 Qz812 Qz4d Qz4b.
Import Qz813 Qzc1f Qz768 Qz191 Qz755 Qz7f Qz2c8 Qz76a Qza5 Qz793 Qz19d Qz19b Qz2ff.
Local Opaque guestAst evaluate_decls.
Import Qzc20 Qz7b1 Qz760 Qz75d Qz4c Qzdb Qz384 Qz322.
Import Qz342 Qz52 Qz123 Qz464 Qz51 Qz75e.
Definition gas_check_body:=function_body guestFn_check_gas_limit.
Definition delta_checks:=match gas_check_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma passing_zero_return_guard {F} g tail(s t:state 64 F) v:v<>ValWord(n2w 0) ->
evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0))) panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros NZ E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|] eqn:Test;try discriminate E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip) in E;auto.
- rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;try discriminate E;exfalso;apply NZ;congruence.
Qed.


Definition udiv_tail:=match function_body guestFn_udiv with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma udiv_nonzero_frame {F}(s t:state 64 F) ret a b:code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->b<>n2w 0 ->
evaluate(function_body guestFn_udiv,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C A B NZ E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,B in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,udivmod_declaration in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(nonzero_division_data en z _ b C eq_refl NZ Call) as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound udiv_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as R end.
exact(eq_trans R D).
Qed.
Theorem gas_check_frame {F}(s t:state 64 F) parent ret:code s=guest_table ->has_word s(strlit "parent_gas_limit")parent ->
evaluate(gas_check_body,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C P E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v parent (n2w 1024) C eq_refl eq_refl ltac:(discriminate) Call) as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound delta_checks eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as R end.
exact(eq_trans R D).
Qed.
End Qzc21.

Module Qzc22.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz9af Qz7f Qz9b0 Qz48.
Import Qz9b1 Qzc21 Qz4b.
Definition gas_limit_args:= [header_load(strlit "pl")88;header_load(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
End Qzc22.

Module Qzc23.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz9af Qz7f Qz9b0 Qz48.
Import Qz9b1.
Definition layout_view {F} (s:state 64 F) l g :=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qzc23.

Module Qzc24.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz9af Qz7f Qz9b0 Qz48.
Import Qz9b1.
Import Qzbfa Qz99b Qzc23.
Definition setup_suffix {F}(a b:prog 64)(s:state 64 F) p u:
tail_marker(Seq a b)=false ->code s=guest_table -> excludes_site tail_marker outside_array_callers a=true ->
reached(Seq a b)s p u -> tail_marker p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros Off C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Definition setup_gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->tail_marker p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma setup_layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->setup_gas_layout_path b ->setup_gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma setup_layout_prefix a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
setup_gas_layout_path b ->setup_gas_layout_path(Seq a b).
Proof.
intros Off X Keep Next F s u p C R Mark;destruct(setup_suffix _ _ _ _ _ Off C X R Mark) as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C) Tail Mark) as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans (H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma setup_layout_global k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->setup_gas_layout_path b ->setup_gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply setup_layout_prefix;[reflexivity|reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as [->| ->];unfold layout_view;cbn [set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma setup_layout_guard a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->is_raise_guard a=true ->setup_gas_layout_path b ->setup_gas_layout_path(Seq a b).
Proof.
intros Off X G P;apply setup_layout_prefix;[exact Off|exact X| |exact P];intros F s t E;destruct(raise_guard_completed _ G _ _ _ E (or_introl eq_refl)) as(_ & ->);red;reflexivity.
Qed.
Theorem setup_header_gas_layout:setup_gas_layout_path headers_after.
Proof.
unfold headers_after,Qz799.attempt_validation,attempt_body,function_body,guestFn_run_attempt;cbn iota.
apply setup_layout_decl;[auto|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|];apply setup_layout_decl;[auto|].
apply setup_layout_global;[auto|];apply setup_layout_global;[auto|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End Qzc24.

Module Qzc25.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz792 Qz74c Qz2f4 Qz1a3 Qza Qz2ff Qz1a0 Qz431 Qz4bf.
Import Qz798 Qzdb Qz29f Qz29e Qz384.
Import Qz79a Qz9af Qz7f Qz9b0 Qz48.
Import Qz9b1 Qzc21 Qz4b.
Import Qz99b Qzbfa Qzc22 Qzc24.
Theorem setup_database_frame {F}(s u:state 64 F)p pl:
code s=guest_table ->has_word s(strlit "pl")pl ->
reached payload_gas_suffix s p u ->tail_marker p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\has_word v(strlit "pl")pl /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Path Mark;rewrite gas_limit_to_database in Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock) end.
cbn [gas_limit_args extra.OPT_MMAP] in Args;destruct(eval s(header_load(strlit "pl")88)) as[a|] eqn:A;[|discriminate Args];
destruct(eval s(header_load(strlit "parent")104)) as[b|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ A) as(lim & ->);destruct(scalar_load_word _ _ _ B) as(parent & ->).
assert(Fn:FLOOKUP guest_table(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(gas_check_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st) in * end.
match goal with Body:evaluate(gas_check_body,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(gas_check_frame en mid parent rv C eq_refl Body) as Data;
assert(Cb:code bound=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv) by(unfold bound;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
destruct(setup_suffix gas_ok_gate db_bindings bound p u eq_refl Cb eq_refl Tail Mark) as(v & Passed & R).
pose proof(fallthrough_raise_guard _ _ _ _ _ Passed) as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply bind_other;[discriminate|exact P]|idtac].
split;[match goal with Body:evaluate(gas_check_body,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body)) end|].
intros l Ne;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qzc25.

Module Qzc26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz8de Qz7ae Qz793 Qz812 Qz8f0 Qz8ef.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz8f1 Qz787 Qz770 Qze8 Qze Qz786 Qz778 Qz1a0.
Import Qz8f2 Qz78a Qz789 Qz788 Qz18b Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qzbd5 Qz7b2 Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431 Qz7b7 Qz7b6 Qz2f5 Qz2a5 Qz1b.
Import Qzbd6 Qzbd7 Qz7c8 Qz74c Qz8ef Qz805 Qz7dd Qz7c6 Qz72 Qz40a.
Local Opaque guestAst evaluate_decls.
Import Qzbd8 Qz7b5 Qz7b4 Qz7b3.
Import Qzbdb Qz400 Qz436 Qz5f.
Import Qz798 Qz799 Qz79a Qzc1b.
Import Qz9b1.

Import Qzc22 Qzc23 Qzc24 Qzc25 Qz9a6 Qz99b.
Theorem setup_after_headers_database {F}(h u:state 64 F)p si pl high st pad out:
mapped h ->database_workspace h high st pad out ->has_word h(strlit "si")si ->has_word h(strlit "pl")pl ->
reached Qz79a.headers_after h p u ->tail_marker p=true ->
exists b,reached db_bindings b p u /\mapped b /\database_workspace b high st pad out /\has_word b(strlit "si")si /\has_word b(strlit "pl")pl /\memory b=memory h.
Proof.
intros M (Arena & Floor & St & Pad & Out) Si Pl Rest Mark.
destruct(setup_header_gas_layout _ h u p (proj1 M) Rest Mark) as(v & R & View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal (fun x=>fst(fst(fst x))) (View l (strlit "heap_ptr") N P ltac:(discriminate) ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal (fun x=>snd(fst(fst x))) (View (strlit "si") g ltac:(discriminate) ltac:(discriminate) B N)). }
pose proof(View (strlit "si")(strlit "heap_ptr") ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) as Fixed.
pose proof(f_equal (fun x=>snd(fst x)) Fixed) as Mem;change(memory v=memory h) in Mem.
pose proof(f_equal snd Fixed) as Dom;change(memaddrs v=memaddrs h) in Dom.
assert(Cv:code v=guest_table) by(rewrite <-(reached_code _ _ _ _ R),(reached_code _ _ _ _ Rest);apply M).
assert(Pv:has_word v(strlit "pl")pl) by(unfold has_word;rewrite L by discriminate;exact Pl).
destruct(setup_database_frame v u p pl Cv Pv R Mark) as(b & Rb & Mb & Gb & Pb & Db & Lb).
exists b;split;[exact Rb|].
assert(Cb:code b=guest_table) by(rewrite <-(reached_code _ _ _ _ Rb),(reached_code _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ split.
- destruct Arena as(hp & fp & sp & (H & Fp & Sp) & A);exists hp,fp,sp;split;[unfold arena_pointers;rewrite Gb;repeat rewrite G by discriminate;auto|exact A].
- split;[destruct Floor as(hp & H & Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;auto. }
split;[unfold has_word;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|exact(eq_trans Mb Mem)].
Qed.
End Qzc26.

Module Qzc27.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz236 Qz234 Qz5a Qzc Qz7d Qz2d Qz29 Qz1f.
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Import Qz9a6.
Import Qz9a7 Qz74c Qz792 Qz431 Qz2f4.
Import Qz99b Qzbfa Qz9a8.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=guest_table ->tail_marker p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,Qz7e.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q (set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem setup_database_pair_frame {F}(s u:state 64 F)si n m high st pad out p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 48=panSem.Word(n2w n) ->n<1073741824 ->gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists z,reached code_database_tail z p u /\mapped z /\database_workspace z high st pad out /\
(forall a,w2n si<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u (strlit "nodedb") 40 _ p (proj1 M) Mark Path) as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out (strlit "nodedb") pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Loc by discriminate;exact Si).
assert(Code:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Keep;[exact M0| |];rewrite frame_slot_offset by lia;lia. }
destruct(setup_database_binding b u (strlit "codedb") 56 _ p (proj1 Mb) Mark Rest) as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(database_record_frame b last si 56 m (w2n si) high st pad out (strlit "codedb") q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End Qzc27.

Module Qzc28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz3 Qz1 Qz5 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz236 Qz234 Qz5a Qzc Qz7d Qz2d Qz29 Qz1f.
Import Qz6a5.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz17 Qz23 Qz20 Qz31 Qz32 Qz12 Qz27 Qz3c Qz3d Qz34 Qz7b Qz3e Qz1b.
Import Qz10 Qz6a6 Qz46.
Import Qz6a7 Qz7ab Qz7ac Qzbc Qz1cc Qzd2 Qz7a8.
Import Qz99e.
Import Qzdb Qz29e Qz29f Qz7e Qz2d.
Import Qz99f.
Import alignment.
Import Qz9a4 Qz4b Qz162 Qz69f.
Import Qz9a5.
Import Qz1b0 Qz72 Qz5f Qz357 Qz5d1 Qz40a Qz356 Qz2a5 Qzb.
Import Qz9a6.
Import Qz9a7 Qz74c Qz792 Qz431 Qz2f4.
Import Qz9a8 Qz9ae Qz8c Qz7 Qz9b1 Qz1d.
Import Qzc24 Qzc27 Qz9b3 Qzbfa Qz99b Qz9b2 Qzb19 Qz99a.
Theorem setup_state_init_layout {F}(s u:state 64 F)high p:
mapped s ->guest_arenas s ->allocated_through high(globals s) ->reached code_database_tail s p u ->tail_marker p=true ->
exists z,reached after_state_setup z p u /\mapped z /\locals z=locals s /\guest_arenas z /\allocated_through high(globals z) /\
forall a,sourceBase<=w2n a ->w2n a+8<=high ->memory z a=memory s a.
Proof.
intros M A Floor Path Mark;rewrite state_setup_shape in Path.
destruct(setup_suffix (discard "state_init" state_setup_args) after_state_setup s p u eq_refl (proj1 M) eq_refl Path Mark) as(z & Init & Rest).
exists z;split;[exact Rest|];split;[exact(mapped_preserved _ _ _ _ Init M)|].
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I) as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
split;[reflexivity|].
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
destruct(state_init_allocation_floor (set_locals ls(dec_clock s)) mid high val M A Floor Call) as(Az & Fz).
split;[exact Az|];split;[exact Fz|];intros a Lo Hi.
destruct Floor as(hp & Hp & Bound & Cap).
assert(F0:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact Hp|lia]).
exact(state_init_preserves_input (set_locals ls(dec_clock s)) mid a val M A Lo F0 Call).
Qed.
Example setup_tail_spine:
forallb(excluded_entry tail_marker after_init_name)(functions guestAst)=true /\
checked_spine tail_marker after_init_name after_state_setup=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma setup_tail_state {F}(s t:state 64 F):
code s=guest_table ->reached after_state_setup s initialized_attempt_tail t ->s=t.
Proof.
intros C R;exact(spine_site_unique tail_marker after_init_name (proj1 setup_tail_spine) after_state_setup s s t initialized_attempt_tail (proj2 setup_tail_spine) C eq_refl (reached_root _ _) R).
Qed.
End Qzc28.

Module Qzc29.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc15 Qzc13 Qzc03 Qzc12 Qz6a7 Qz6a5 Qz29 Qz1f Qz51 Qz9a2 Qz9a0 Qz5d0 Qz5e0 Qz49 Qz63 Qz1 Qz5 Qz3 Qz17 Qz3e Qz2a5 Qz40a Qz465 Qz159 Qz69f Qzdb Qz183 Qz5bb Qz65 Qz186 Qz4b Qz162.

Import Qzc14.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma returned_registered_database_fill {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi ret:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
has_word s(strlit "n")count ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(database_fill,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as Result _;subst r;exact(False_rect _ (byte_flow_sound row_loop eq_refl _ _ _ Loop)). }
assert(Tb:has_word b(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
pose proof(returned_witness_database_rows b u tab keys nodes order cap count arr st pad out lo hi
M (conj Index(or_introl eq_refl)) Heap Low An Ao (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) Tb
ltac:(apply bind_other;[discriminate|exact Arr])
St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Loop)as Registered.
pose proof(framed_sound(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as Value Final;subst ret z.
exact(conj eq_refl Registered).
Qed.

Local Example witness_table_constructor:
FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_registered_database_tail {F}(s t:state 64 F) tab cap count arr st pad out lo hi ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "cap")(n2w cap) ->has_word s(strlit "n")count ->has_word s(strlit "slice_arr")arr ->
2*w2n count+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(db_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Hp Range Al Cp N Arr Bounds St Pad Out As Ap SeparatedRanges KeyFit Fits Rows Run.
rewrite database_fill_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & val & mid & z & Args & Lookup & Call & Fill & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),witness_table_constructor in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st0)=_=>set(entry:=st0)in * end.
destruct(new_witness_database entry mid tab(w2n count)cap val M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)
by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(constructor_storage_frontier entry mid tab(n2w 32)(n2w cap)(ValWord tab)
(proj1 M)Hp(proj2 Range)eq_refl eq_refl
ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)
as(ks & ns & os & frontier & Ks & Ns & Os & _ & An & Ao & Front & _ & Space).
rewrite Cap in Space.
assert(Layout:insertion_table_layout mid tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_ & _ & L)|(pos & next & _ & B & _)];[exact(proj1 L)|lia]. }
destruct Layout as(_ & Low & _ & _ & _ & _ & _ & [_ K] & [_ N0] & _ & [_ O0]).
rewrite K in Ks;injection Ks as <-;rewrite N0 in Ns;injection Ns as <-;rewrite O0 in Os;injection Os as <-.
destruct(address_header_floor entry mid tab(ValWord tab)M Hp (proj2 Range)Call)
as(stop & Pstop & _ & Limit).
unfold heap_ptr_at in Front;rewrite Front in Pstop;injection Pstop as <-.
assert(Heap:allocated_through (w2n order+(cap+1)*8)(globals mid))by(exists frontier;auto).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(Tb:has_word b(strlit "t")tab)by apply bind_same.
assert(G:forall k,call_global_check k (preserves_key k 6)(function_body guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Kc;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Kc entry mid _ (proj1 M)Call). }
assert(RowsB:bounded_witness_rows b arr(w2n count)lo hi).
{ apply(descriptor_rows_stay s b arr tab (w2n count)lo hi Fits Rows);intros a _ Before;exact(Old a Before). }
destruct(returned_registered_database_fill b z tab keys nodes order cap count arr st pad out lo hi ret
(mapped_preserved _ _ _ _ Call M)Index Heap ltac:(lia) An Ao
ltac:(apply bind_other;[discriminate|exact N]) Tb ltac:(apply bind_other;[discriminate|exact Arr])
ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)
ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)
ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)
As Ap SeparatedRanges KeyFit Fits (proj1 Bounds) ltac:(change(cap<18446744073709551616);lia) RowsB Fill)
as(Value & Final).
exact(conj Value Final).
Qed.


Theorem returned_registered_nodedb {F}(s t:state 64 F) tab count arr st pad out lo hi ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "n")(n2w count) ->count<1073741824 ->has_word s(strlit "slice_arr")arr ->
w2n arr+16*count<=w2n tab ->bounded_witness_rows s arr count lo hi ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr count lo hi.
Proof.
intros M Hp Range Al N Small Arr Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run.
change(evaluate(Dec(strlit "cap")One(Const(n2w 4))(Seq db_capacity db_tail),s)=
(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in *.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(db_capacity,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as Val _;subst r;exact(False_rect _ (byte_flow_sound db_capacity eq_refl _ _ _ Loop)). }
destruct(witness_capacity_falls_through b mid count
ltac:(apply bind_other;[discriminate|exact N])(bind_same _ _ _)Small Loop)as(cap & Cp & Bounds & Count).
pose proof(read_only_sound(fun _=>false)(fun _ H=>False_rect _ ltac:(discriminate H))
db_capacity eq_refl b mid None (proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals mid=globals s)in Gl.
assert(Width:w2n(n2w count:word 64)=count)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(count<18446744073709551616);lia]).
assert(Descs:bounded_witness_rows mid arr count lo hi)
by(unfold bounded_witness_rows,descriptor in *;rewrite Mem;exact Rows).
assert(ArrB:has_word b(strlit "slice_arr")arr)by(apply bind_other;[discriminate|exact Arr]).
assert(ArrM:has_word mid(strlit "slice_arr")arr)
by(unfold has_word;rewrite(framed_sound(strlit "slice_arr")db_capacity eq_refl b mid None Loop Logic.I);exact ArrB).
destruct(returned_registered_database_tail mid z tab cap(n2w count)arr st pad out lo hi ret
(mapped_preserved _ _ _ _ Loop M)ltac:(unfold heap_ptr_at;rewrite Gl;exact Hp)Range Al Cp Count
ArrM
ltac:(rewrite Width;exact Bounds)
ltac:(rewrite Gl;exact St)ltac:(rewrite Gl;exact Pad)ltac:(rewrite Gl;exact Out)
As Ap ltac:(rewrite Width;exact SeparatedRanges) KeyFit ltac:(rewrite Width;exact Fits)ltac:(rewrite Width;exact Descs)Body)as(V & Owned).
rewrite Width in Owned;exact(conj V Owned).
Qed.
End Qzc29.

Module Qzc2a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz99f Qzc29 Qzc03 Qz162 Qz4b Qz17 Qz7e Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qzdb Qz29f Qz2d Qz29e Qz60 Qz65.

Import Qzc14.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returned_registered_database_call {F}(s t:state 64 F)
(si arr tab st pad out:word 64) off n lo hi p ls rt ret:
mapped s ->has_word s(strlit "si")si ->
gas_cell s si off=panSem.Word arr ->gas_cell s si(off+8)=panSem.Word(n2w n) ->
n<1073741824 ->w2n arr+16*n<=w2n tab ->bounded_witness_rows s arr n lo hi ->
heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<n ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
Qz7e.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr n lo hi.
Proof.
intros M Si Ptr Count Small Fits Rows Hp Range Align St Pad Out As Ap SeparatedRanges KeyFit
(args & Args & Look & _) Run.
cbn [witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(header_load(strlit "si")off))as[x|]eqn:X in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ X)as(base & ->).
destruct(eval s(header_load(strlit "si")(off+8)))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ Y)as(count & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off)Si) X)as A.
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8))Si) Y)as B.
change(gas_cell s si off=panSem.Word base)in A.
change(gas_cell s si(off+8)=panSem.Word count)in B.
rewrite Ptr in A;injection A as <-.
rewrite Count in B;injection B as <-.
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u) in * end.
exact(returned_registered_nodedb entry t tab n arr st pad out lo hi ret
M Hp Range Align eq_refl Small eq_refl Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run).
Qed.
End Qzc2a.

Module Qzc2b.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc14 Qzc15 Qzc03 Qz9a5 Qz9a6 Qz99f Qz2d Qz40a Qz162 Qz4b Qz17 Qz7e Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qzdb Qz29f Qz60.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem code_database_retains_witness_owner {F}(s t:state 64 F)
(si tab descriptors codebase st pad out:word 64) n m lo hi p ls rt ret:
mapped s ->has_word s(strlit "si")si ->
heap_ptr_at s codebase ->sourceBase<=w2n codebase<=w2n heap_limit ->w2n codebase mod 8=0 ->
gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
(0<n ->w2n st+200<=w2n descriptors /\w2n pad+136<=w2n descriptors /\w2n out+32<=w2n descriptors) ->
w2n descriptors+16*n<=w2n codebase ->
owned_witness_database s tab descriptors n lo hi ->
Qz7e.entry_call s(strlit "nodedb_build")(witness_database_args 56)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
owned_witness_database t tab descriptors n lo hi.
Proof.
intros M Si Hp Fit Align Count Small St Pad Out As Ap GapSt GapPad GapOut Separated Array Owner Entry Run.
assert(Keep:forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n codebase ->memory t a=memory s a).
{ intros a A B C D.
exact(proj1(proj2(returned_stored_database s t si 56 m codebase st pad out a p ls rt ret
M Si Count Small Hp Fit Align St Pad Out As Ap A B C D Entry Run))). }
pose proof Entry as(args & Args & Look & Fuel).
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(database_return_floor (set_locals ls(dec_clock s))t(w2n codebase)ret M
ltac:(exists codebase;split;[exact Hp|lia])Run)as Floor.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(owned_witness_database_keeps s t tab descriptors n lo hi codebase Owner Hp Floor Dom Endian).
- intros a Above Below;apply Keep;lia.
- destruct(owned_witness_database_lookup s tab descriptors n lo hi Owner)as(_ & Rows).
destruct(N.eq_dec n 0)as[->|Positive];[intros i Below;lia|].
destruct(Separated ltac:(lia))as(A & B & C).
apply(descriptor_rows_stay s t descriptors codebase n lo hi Array Rows).
intros a Above Below;apply Keep;lia.
Qed.
End Qzc2b.

Module Qzc2c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz7e Qz191 Qz3c Qz63 Qz50 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Lemma binding_returns_with_clock {F} root (start s t:state 64 F) key sh f args q ret:
reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\clock t=clock last.
Proof.
intros At Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;split;reflexivity]]]]]].
Qed.
End Qzc2c.

Module Qzc2d.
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
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz17c Qz161 Qz67d Qz186 Qz183.
Import Qz9f7.
Import Qz9fc.
Import Qz9fd Qz9f2 Qz6b0 Qz681.
Definition address_table tab a:=Build_table_instance tab 20 3 a.
Lemma instance_span {F}(s:state 64 F)hp r b n:instance_ready s hp r ->instance_segments r b n ->
w2n(table_address r)<=w2n b /\w2n b+n<=w2n hp.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape)Seg.
assert(L:exists p,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))p(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r))).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(p & (Head & NodeEnd & OrdEnd) & Key & KeyEnd & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma instance_grow_floor {F}(s:state 64 F)hp stop r:instance_ready s hp r ->w2n hp<=w2n stop ->instance_ready s stop r.
Proof. intros(Base & Width & Wide & Min & Ak & An & Ao & End & R) Grow;split;[exact Base|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact R]]]]]]]]. Qed.
Lemma initial_address_instance {F}(s:state 64 F)hp tab owns:
empty_owned_table s hp tab 20 24 owns ->sourceBase<=w2n tab ->
exists a,instance_ready s hp(address_table tab a) /\apart_from owns(address_table tab a).
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep)Base.
exists(Build_table_arrays ks ns ord h);split;[|apply(proj2(apart_as_segments _ _));exact Sep].
split;[exact Base|split;[unfold table_key_width;auto|split;[change(8<=24);lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;auto]]]]].
Qed.
Lemma block_address_instance {F}(s:state 64 F)hp bs tab owns:owned_block_read_layout s hp bs tab owns ->
exists a,instance_ready s hp(address_table tab a) /\apart_from owns(address_table tab a).
Proof.
intros(_ & _ & Low & Gap & _ & _ & Shape).
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in Low;unfold sourceBase;lia).
destruct Shape as[E|L];[exact(initial_address_instance _ _ _ _ E Base)|].
destruct(unpack_owned_table _ _ _ _ _ _ L)as(a & Contents & Sep);exists a;split;[|apply(proj2(apart_as_segments _ _));exact Sep].
split;[exact Base|split;[unfold table_key_width;auto|split;[change(8<=24);lia|exact Contents]]].
Qed.
Lemma address_instance_as_table {F}(s:state 64 F)hp tab a owns:
instance_ready s hp(address_table tab a) ->apart_from owns(address_table tab a) ->
empty_owned_table s hp tab 20 24 owns \/owned_heap_table s hp tab 20 24(separated_segments owns tab 24).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & Shape) Apart;pose proof(proj1(apart_as_segments _ _)Apart)as Sep.
destruct Shape as[(L & Head & Root)|(p & q & R & Range & Twice)];[left|right].
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj L(conj Head(conj Root(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj R(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))).
Qed.
End Qzc2d.

Module Qzc2e.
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
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz2ff Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.
Import Qz9e7 Qz6b7 Qz9e6.
Import Qz9e8 Qz9cc.
Lemma trim_to_last_record {F}(s:state 64 F) base hi endp lastlo rows row:
records_in_order s base lastlo endp [row] ->
forall lo,records_in_order s base lo hi (rows++[row]) ->
w2n lo<=w2n endp /\records_in_order s base lo endp (rows++[row]).
Proof.
intros Last;induction rows as[|r rs IH];intros lo All.
- destruct Last as(t & stop & L & Rec & U & Tail).
destruct All as(t' & stop' & L' & Rec' & _).
destruct Rec as((D & Slot) & Size & Empty);destruct Rec' as((_ & Slot') & _).
rewrite Slot in Slot';injection Slot' as <-.
split;[lia|];exists t,stop;split;[exact L'|split;[exact(conj (conj D Slot)(conj Size Empty))|auto]].
- destruct All as(t & stop & Low & Rec & Bound & More).
destruct(IH stop More)as(Fit & Kept);pose proof(proj1(proj2 Rec))as Span.
split;[lia|];exists t,stop;exact(conj Low(conj Rec(conj Fit Kept))).
Qed.
Theorem state_init_tables_before_key {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base key,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord key) /\
sourceBase<=w2n base /\w2n base+80<=w2n(heap_next base(n2w 80)) /\
records_in_order t base (heap_next base(n2w 80)) key (block_rows++[account_index_table]).
Proof.
intros M A Run;destruct(state_init_record_tables s t ret M A Run)as(base & stop & B & Low & H & Align & Room & Tables).
destruct(state_init_table_before_key s t ret M A Run)as(owner & lo & key & Bind & K & Bound & Last).
rewrite B in Bind;injection Bind as <-.
destruct(trim_to_last_record t base stop key lo block_rows account_index_table Last _ Tables)as(High & Ready).
exists base,key;split;[exact B|split;[exact K|split;[exact Low|split;[|exact Ready]]]].
assert(Available:w2n(n2w 80:word 64)<=w2n (heap_limit-base)%w).
{ rewrite word_sub_w2n by(apply WORD_LS;lia);change(80<=w2n heap_limit-w2n base);lia. }
exact(heap_next_room base (n2w 80) ltac:(lia) Available).
Qed.
End Qzc2e.

Module Qzc2f.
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
Import Qz9e8 Qz9ec.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
empty_owned_table s hp tab 20 24 no_segments /\w2n tab+88<=w2n(block_key_address bs) /\
empty_owned_table s (block_key_address bs) tab 20 24 no_segments.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight) Grow Dom Cells;split;[exact(empty_header_transport _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(empty_header_transport _ _ _ _ _ _ _ _ Tight (N.le_refl _) Dom Cells)]].
Qed.
Import Qz6b3 Qzc2e Qzbe6 Qz9ec.
Definition initial_block_tables {F}(s:state 64 F) (bs:word 64):=
w2n bs+80<=w2n(heap_next bs(n2w 80)) /\w2n bs+80<=w2n(block_key_address bs) /\
records_in_order s bs (heap_next bs(n2w 80)) (block_key_address bs) (block_rows++[account_index_table]).
Lemma initial_block_tables_frame {F}(s t:state 64 F) bs:
initial_block_tables s bs ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n(block_key_address bs) ->memory t a=memory s a) ->
initial_block_tables t bs.
Proof.
intros (Low & Top & Rows) Dom Keep;split;[exact Low|split;[exact Top|]].
apply(records_in_interval s t _ _ _ _ Dom);[lia| |exact Keep|exact Rows].
intros r InR;assert(B:record_offset r+8<=80).
{ apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. } lia.
Qed.
Theorem initialized_attempt_block_tables input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->
exists bs hp,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at st hp /\
w2n(block_key_address bs)+64<=w2n hp /\initial_block_tables st bs.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
pose proof(installed_initializer_arenas input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(state_init_tables_before_key _ _ _ Mi Ar Run)as(bs & key & G & K & Low & Start & Rows).
destruct(state_init_key_address _ _ _ Mi Ar Run)as(bs' & B2 & Addr);rewrite G in B2;injection B2 as <-;rewrite K in Addr;injection Addr as ->.
destruct(returned_initializer_key_floor start _ _ _ M (declaration_base _ _ _ D) E Run)as(w & Kw & stop & Ptr & Floor & Fits).
change(FLOOKUP(globals last)sk_key=Some(ValWord w))in Kw;rewrite K in Kw;injection Kw as <-.
pose proof Rows as(tab & endp & Below & Rec & End & _);pose proof(proj1(proj2 Rec)).
exists bs,stop;split;[exact G|split;[exact Ptr|split;[lia|split;[exact Start|split;[lia|exact Rows]]]]].
Qed.
End Qzc2f.

Module Qzc30.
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
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz680 Qz69e.
Import alignment.
Import Qz17c Qz161 Qz67d Qz186 Qz183.
Import Qz9f7.
Import Qz9fc.
Import Qz9fd Qz9f2 Qz6b0 Qz681.
Import Qzc2d Qz6b1 Qz6b5 Qzc2f.
Definition row_compatible r:=table_key_width(record_key_size r) /\8<=record_stride r /\record_stride r=8*(record_stride r/8).
Lemma block_row_compatible r:List.In r(block_rows++[account_index_table]) ->row_compatible r.
Proof. cbn[block_rows account_index_table app List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Lemma empty_row_instance {F}(s:state 64 F) tab stop row:
sourceBase<=w2n tab ->row_compatible row ->
empty_owned_table s stop tab(record_key_size row)(record_stride row)no_segments ->
exists item,table_address item=tab /\table_bytes item=record_key_size row /\table_stride item=record_stride row /\instance_ready s stop item.
Proof.
intros Base (Width & Wide & Eq)(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(r:=Build_table_instance tab (record_key_size row)(record_stride row/8)(Build_table_arrays ks ns ord half)).
assert(Str:table_stride r=record_stride row)by exact(eq_sym Eq).
exists r;split;[reflexivity|split;[reflexivity|split;[exact Str|]]].
unfold instance_ready;rewrite Str;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(conj Min(conj Ak(conj An(conj Ao(conj End(or_introl(conj Layout(conj Head Empty)))))))).
Qed.
Fixpoint ordered_instances {F}(s:state 64 F)(lo hi:word 64)(items:list table_instance):Prop:=
match items with []=>w2n lo<=w2n hi |r::rs=>exists stop,w2n lo<=w2n(table_address r) /\
w2n(table_address r)+88<=w2n stop /\instance_ready s stop r /\ordered_instances s stop hi rs end.
Definition represents_block_row {F}(s:state 64 F)bs row item:=
leaf_table_slot s bs(record_offset row)(table_address item) /\table_bytes item=record_key_size row /\table_stride item=record_stride row.
Lemma record_instances {F}(s:state 64 F)bs hi rows:forall lo,sourceBase<=w2n lo ->
(forall row,List.In row rows ->row_compatible row) ->records_in_order s bs lo hi rows ->
exists items,List.Forall2(represents_block_row s bs)rows items /\ordered_instances s lo hi items.
Proof.
induction rows as[|r rs IH];intros lo Base Check Records;[exists [];split;[constructor|exact Records]|].
destruct Records as(tab & stop & Low & (Slot & Span & Empty) & Top & More).
destruct(empty_row_instance s tab stop r ltac:(lia) (Check r(or_introl eq_refl)) Empty)as(item & Addr & Size & Str & Ready).
destruct(IH stop ltac:(lia) ltac:(intros q Q;apply Check;now right) More)as(items & Reps & Ordered).
exists(item::items);split;[constructor;[unfold represents_block_row;rewrite Addr;auto|exact Reps]|].
exists stop;rewrite Addr;auto.
Qed.
Lemma ordered_extent {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->w2n lo<=w2n hi.
Proof. induction items as[|r rs IH];intros lo H;[exact H|destruct H as(stop & L & Span & _ & Tail);specialize(IH stop Tail);lia]. Qed.
Lemma ordered_instance_range {F}(s:state 64 F)hi items:forall lo r,ordered_instances s lo hi items ->List.In r items ->
exists stop,w2n lo<=w2n(table_address r) /\w2n stop<=w2n hi /\instance_ready s stop r.
Proof.
induction items as[|p ps IH];intros lo r H Member;[contradiction|];destruct H as(hp & L & Span & Ready & Tail).
destruct Member as[<-|M];[exists hp;exact(conj L(conj(ordered_extent _ _ _ _ Tail)Ready))|].
destruct(IH hp r Tail M)as(stop & Low & Top & Layout);exists stop;split;[lia|auto].
Qed.
Lemma ordered_rows_apart {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->forall r q,
List.In r items ->List.In q items ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Proof.
induction items as[|p ps IH];intros lo H r q R Q Ne;[contradiction|].
destruct H as(hp & Low & Bound & Ready & Tail);destruct R as[<-|R],Q as[<-|Q];[contradiction| | |exact(IH hp Tail r q R Q Ne)].
- destruct(ordered_instance_range _ _ _ _ q Tail Q)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(instance_span _ _ _ b n I X);destruct(instance_span _ _ _ c k Ready Y);right;lia.
- destruct(ordered_instance_range _ _ _ _ r Tail R)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(instance_span _ _ _ b n Ready X);destruct(instance_span _ _ _ c k I Y);left;lia.
Qed.
Theorem ordered_instance_group {F}(s:state 64 F)lo hi hp items (owns:word 64->N->Prop):
ordered_instances s lo hi items ->w2n hi<=w2n hp ->
(forall b n,owns b n ->w2n b+n<=w2n lo \/w2n hi<=w2n b) ->instance_group s hp owns items.
Proof.
intros H End Apart;split;[|exact(ordered_rows_apart _ _ _ _ H)].
intros r InR;destruct(ordered_instance_range _ _ _ _ r H InR)as(stop & Low & Top & Ready).
split;[apply(instance_grow_floor s stop hp r Ready);lia|intros b n c k Owned Seg;destruct(instance_span _ _ _ _ _ Ready Seg);destruct(Apart b n Owned);unfold segment_apart;intuition lia].
Qed.
End Qzc30.

Module Qzc31.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz9a9 Qz9cc Qz6ae Qz6b0 Qz6af Qzc2c Qz684 Qzc30 Qz9fd Qz183 Qz46 Qz5 Qz3 Qz1 Qz17 Qz7e Qz50 Qz2f5 Qz4b Qz162 Qz159 Qz2a0 Qz9f7 Qz67b Qz5d1 Qz72 Qzdb Qz6ad Qzc2d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_cache_row:=Build_record_table 32 32 32 32.
Definition install_witness_cache:=install_field (strlit "ws") witness_cache_row.
Definition witness_cache_initializer:=
DecCall(strlit "t")One(strlit "htab_new")(constructor_operands 32 32)
(Seq install_witness_cache block_creation).

Example witness_cache_initializer_shape:
world_state_fields=
Seq(Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer.
Proof. reflexivity. Qed.

Theorem witness_cache_installed_before_block {F}(s t:state 64 F)ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(witness_cache_initializer,s)=(Some(panSem.Return ret),t) ->
exists z hp item,
reached witness_cache_initializer s block_creation z /\
(exists last,evaluate(block_creation,z)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last) /\
heap_ptr_at z hp /\aligned 3 hp /\w2n tab+88<=w2n hp<=w2n heap_limit /\
FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) /\leaf_table_slot z ws 32 tab /\
table_address item=tab /\table_bytes item=32 /\instance_ready z hp item.
Proof.
intros M H A Low Max Ws Before Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & rv & mid & last & Args & Lookup & Enter & Get & Post & Tail & End & _).
cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?call_entry)=_=>set(callee:=call_entry)in Get end.
destruct(returned_record_constructor callee mid tab 32 32 32 rv M H Low Max A eq_refl eq_refl eq_refl Get)
as(-> & hp & Table).
set(entry:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(W:has_word entry(strlit "t")tab)by apply bind_same.
assert(Keep:forallb(Qz2f5.entry_ok (strlit "ws") field_constructors)(functions guestAst)=true /\
keeps_key (strlit "ws") field_constructors (function_body guestFn_htab_new)=true)
by(vm_compute;split;reflexivity).
assert(EntryWs:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key _ _ (proj1 Keep) (function_body guestFn_htab_new,callee) (proj1 M)(proj2 Keep) _ _ Get);exact Ws. }
destruct(returning_sequence install_witness_cache block_creation entry last ret eq_refl Tail)
as(z & Store & RunBlock).
change(created_table entry tab hp 32 32)in Table.
destruct(table_field_store entry z ws(strlit "ws")tab hp 40 witness_cache_row EntryWs W
ltac:(reflexivity) Before Table Store)as((Slot & Room & Empty) & G & _).
destruct(empty_row_instance z tab hp witness_cache_row Low ltac:(vm_compute;intuition congruence) Empty)
as(item & Address & Size & _ & Ready).
exists z,hp,item;split.
- eapply reached_child;[exact Post|apply seq_right_run;exact Store].
- split;[exists last;exact(conj RunBlock End)|].
destruct Table as(Ptr & Al & Span & _).
split;[unfold heap_ptr_at;rewrite G;exact Ptr|split;[exact Al|split;[exact Span|]]].
split;[now rewrite G|exact(conj Slot(conj Address(conj Size Ready)))].
Qed.


Definition witness_storage_cache {F}(s:state 64 F)hp ws item :=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
leaf_table_slot s ws 32(table_address item) /\
table_bytes item=32 /\w2n ws+40<=w2n(table_address item) /\
instance_ready s hp item.

Lemma block_creation_retains_witness_cache {F}(s t:state 64 F)hp ws item ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
witness_storage_cache s hp ws item ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws item.
Proof.
intros M H Limit (Ws & (Domain & Pointer) & Size & Older & Ready) Run.
pose proof(table_run_floor s t block_creation _ (w2n hp)
ltac:(vm_compute;reflexivity) M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit))) Run
(or_intror(ex_intro _ ret eq_refl)))as Credit.
destruct Credit as(stop & Ptr & Grow & Max).
assert(WordFrame:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below.
apply(allocate_field_tail (strlit "bs")80 block_state_fields
ltac:(discriminate) ltac:(reflexivity) block_state_fields_preserve_input s t a ret M
(ex_intro _ hp(conj H(conj Below Limit))) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:keeps_key (strlit "ws") field_constructors block_creation=true)by(vm_compute;reflexivity).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (block_creation,s)(proj1 M) Keep _ _ Run);exact Ws|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite WordFrame;[exact Pointer|]].
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Byte _).
intros b len a Region Cell;apply WordFrame.
pose proof(table_contents_segments s hp _ _ _ _ Contents Base Wide b len Region)as(_ & _ & Fit).
unfold contained_word in Cell;lia.
Qed.
End Qzc31.

Module Qzc32.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz63 Qz4b Qz7f Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz4d Qz4c Qz60.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition hash_store (off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma tag_after_hash_fields {F}(s t:state 64 F) base digest ret:
has_word s(strlit "nd")base ->has_word s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(node_tail guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R1).
destruct(return_after_store _ _ _ _ _ _ R1)as(v & Put8 & R2).
destruct(return_after_store _ _ _ _ _ _ R2)as(w & Put16 & R3).
destruct(return_after_store _ _ _ _ _ _ R3)as(z & Put24 & Exit).
pose proof(increment_eval _ _ _ (n2w 0) Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Put)as(_ & Tag & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lu & _).
destruct(store_keeps_bindings _ _ _ _ Put8)as(Lv & _).
destruct(store_keeps_bindings _ _ _ _ Put16)as(Lw & _).
assert(U:has_word u(strlit "nd")base)by(unfold has_word;rewrite Lu;exact Nd).
assert(V:has_word v(strlit "nd")base)by(unfold has_word;rewrite Lv,Lu;exact Nd).
assert(W:has_word w(strlit "nd")base)by(unfold has_word;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn [loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(stored_word u v _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 8)U)eq_refl Put8)as(_ & _ & Keep8).
destruct(stored_word v w _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 16)V)eq_refl Put16)as(_ & _ & Keep16).
destruct(stored_word w z _ _ _ _ (increment_eval _ _ _ (n2w 24)W)D Put24)as(_ & _ & Keep24).
rewrite evaluate_eqn in Exit;cbn [evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _ <-;change(memory z base=panSem.Word(n2w 0)).
rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.

Theorem returned_hashed_constructor_tag {F}(s t:state 64 F) base digest ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->has_word s(strlit "hash")digest ->
evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & [= <-] & Look & Call & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 32)val C
eq_refl Call)as(addr & Hp & Room & High & -> & _ & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(memory final base=panSem.Word(n2w 0)).
apply(tag_after_hash_fields entry final base digest ret).
- apply bind_same.
- apply bind_other;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt heap_limit);lia.
- exact Tail.
Qed.
End Qzc32.

Module Qzc33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qza1.
Import Parameters.
Import Qz366 Qza2 Qzc32.
Definition resolved_hash_tag {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0).

Theorem resolve_step_tag {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolved_hash_tag t out.
Proof.
intros M Ptr O E;unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as <-;contradiction. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
intros ptr Eq _;discriminate Eq. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP guest_table(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(returned_hashed_constructor_tag st alloc hp hash node
Code (proj1 P) (proj1(proj2 O)) eq_refl Alloc)end. }
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End Qzc33.

Module Qzc34.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc01 Qz39b Qzb33 Qz8d4 Qz46.

Open Scope N_scope.

Local Lemma witness_value_slots_fit kind off:
trie_value_offset kind=Some off ->off+16<=trie_block_bytes kind.
Proof. destruct kind;cbn [trie_value_offset trie_block_bytes];intro E;try discriminate E;injection E as <-;lia. Qed.

Theorem preserve_older_witness_values (before after:word 64->word_lab 64)
(base:word 64) lo hi kinds live:
trie_blocks(w2n base)live kinds ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(witness_value_slices lo hi kinds live)after.
Proof.
intros (Fit & _) Values Frame n off In At.
pose proof(witness_value_slots_fit(kinds n)off At)as Slot.
pose proof(Fit n In)as Bound.
assert(P:w2n(n+n2w off)%w+8<=w2n base).
{ rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Q:w2n(n+n2w(off+8))%w+8<=w2n base).
{ rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
change(trie_witness_span lo hi off(theWord(after(n+n2w off)%w))
(theWord(after(n+n2w(off+8))%w))).
rewrite(Frame _ P),(Frame _ Q);exact(Values n off In At).
Qed.

Theorem publish_witness_values (before after:word 64->word_lab 64)
(base:word 64) lo hi kinds live kind:
trie_blocks(w2n base)live kinds ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
(forall off,trie_value_offset kind=Some off ->
trie_witness_span lo hi off(theWord(after(base+n2w off)%w))
(theWord(after(base+n2w(off+8))%w))) ->
holds(witness_value_slices lo hi (extended_kind kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Layout Values Frame Value.
pose proof(preserve_older_witness_values before after base lo hi kinds live Layout Values Frame)as Old.
intros n off [In| ->] At.
- assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn [trie_block_bytes]in Fit;lia. }
unfold extended_kind in At;destruct(decide _)as[E|_];[contradiction|exact(Old n off In At)].
- apply Value;unfold extended_kind in At;destruct(decide _)as[_|Ne];[exact At|contradiction].
Qed.

Lemma fresh_witness_leaf_value (m:word 64->word_lab 64) base lo hi ptr len:
m(base+n2w 48)%w=panSem.Word ptr ->m(base+n2w 56)%w=panSem.Word len ->
lo<=w2n ptr ->w2n ptr+w2n len<=hi ->
forall off,trie_value_offset leaf_block=Some off ->
trie_witness_span lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros P Len L U off At;cbn [trie_value_offset]in At;injection At as <-.
change(48+8)with 56;rewrite P,Len;right;exact(conj L U).
Qed.

Lemma fresh_witness_branch_value (m:word 64->word_lab 64) base lo hi:
m(base+n2w 168)%w=panSem.Word(n2w 0) ->
forall off,trie_value_offset branch_block=Some off ->
trie_witness_span lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros Zero off At;cbn [trie_value_offset]in At;injection At as <-.
change(160+8)with 168;rewrite Zero;left;split;reflexivity.
Qed.
End Qzc34.

Module Qzc35.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz67 Qz65 Qz17 Qzdb Qz29f Qz1 Qz3d.
Open Scope N_scope.

Definition descriptor_offset_expr table i off:exp 64:=
if off =? 0 then Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)]]
else Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)];Const(n2w off)].
Definition item_descriptor_args table i:=
[panLang.Load One(descriptor_offset_expr table i 0);panLang.Load One(descriptor_offset_expr table i 8)].

Lemma evaluated_descriptor_offsets {F}(s:state 64 F)table arr i:
has_word s table arr ->
eval s(descriptor_offset_expr table i 0)=Some(ValWord(slice_address arr(n2w i))) /\
eval s(descriptor_offset_expr table i 8)=Some(ValWord(slice_address arr(n2w i)+n2w 8)%w).
Proof.
intro A;unfold descriptor_offset_expr;cbn[N.eqb eval extra.OPT_MMAP];rewrite !A.
unfold slice_address,indexed_word.
change(Some(ValWord(arr+(n2w i*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w i*n2w 16)%w) /\
Some(ValWord(arr+(n2w i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w i*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem returned_item_from_descriptor {F}(s t:state 64 F) table arr i count lo hi
args code_body ls shape out:
mapped s ->has_word s table arr ->bounded_descriptors s arr count lo hi ->
i<count ->hi<dimword 64 ->
extra.OPT_MMAP(eval s)(item_descriptor_args table i)=Some args ->
lookup_code(code s)(strlit "rlp_item")args=Some(code_body,(ls,shape)) ->
evaluate(code_body,set_locals ls(dec_clock s))=(Some(panSem.Return out),t) ->
exists tag payload size total,
out=panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total] /\
lo<=w2n payload /\w2n payload+w2n size<=hi.
Proof.
intros Map A Desc Index Ceiling Args Lookup Run.
destruct(Desc i Index)as(src & bytes & (Ptr & Len) & Low & _ & Span).
destruct(evaluated_descriptor_offsets s table arr i A)as(P & L).
unfold item_descriptor_args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(descriptor_offset_expr table i 0)))as[a|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(descriptor_offset_expr table i 8)))as[b|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(scalar_load_word _ _ _ R)as(p & ->);destruct(scalar_load_word _ _ _ S)as(n & ->).
pose proof(read_cell_word _ _ _ _ P R)as W;rewrite Ptr in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ L S)as W;rewrite Len in W;injection W as <-.
rewrite(proj1 Map)in Lookup.
destruct(item_slice_contained src bytes out hi
(guest_item_slice src bytes code_body ls shape (dec_clock s) t out Map Lookup Run) Span Ceiling)
as(tag & payload & size & total & Result & Above & _ & _ & _ & Fit).
exists tag,payload,size,total;split;[exact Result|split;lia].
Qed.
End Qzc35.

Module Qzc36.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz873 Qz63 Qz4b Qz1 Qz3 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem allocated_trie_leaf_values {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 1) /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len.
Proof.
intros C Hp Nibble Nibbles P L Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & allocated & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 64:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(allocate_entry:=st)in Alloc end.
destruct(heap_alloc_return allocate_entry allocated(n2w 64)val C eq_refl Alloc)
as(base & Base & _ & _ & -> & _ & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Hp in Base;injection Base as <-.
set(fields:=set_var(strlit "nd")(ValWord hp)(set_locals(locals s)allocated))in Tail.
assert(D:has_word fields(strlit "nd")hp)
by(unfold fields,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keep:forall k,k<>strlit "nd" ->FLOOKUP(locals fields)k=FLOOKUP(locals s)k).
{ intros k Other;unfold fields;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence. }
exact(leaf_tail_exact fields last hp nib nlen ptr len ret D
ltac:(unfold has_word;rewrite Keep by discriminate;exact Nibble)
ltac:(unfold has_word;rewrite Keep by discriminate;exact Nibbles)
ltac:(unfold has_word;rewrite Keep by discriminate;exact P)
ltac:(unfold has_word;rewrite Keep by discriminate;exact L) Tail).
Qed.
End Qzc36.

Module Qzc37.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzad Qzc35 Qz65 Qz97 Qz5f Qza1 Qz63 Qzc36 Qz1 Qz4b Qz7f Qz4c Qz4d Qz17 Qz64 Qz50f Qz3 Qz5 Qz8cf.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_witness_leaf_item:prog 64:=match leaf_arm with DecCall _ _ _ _ b=>b|_=>Skip end.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_witness_leaf_fields {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1).
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qz97.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & _ & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End Qzc37.

Module Qzc38.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz41 Qz42 Qz6f Qz97 Qz8c Qz6e Qz6c Qz6b Qz3e Qz1 Qz3c Qz60 Qz51 Qz49 Qz5 Qz3 Qz17 Qz65 Qz1b Qz5f Qz93e Qzd7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation off_key:=(strlit "off").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation total_key:=(strlit "total").

Definition checked_count_loop:=While Qz41.count_guard Qz41.count_body.

Local Lemma count_frame_step {F}:@frame_program F Qz41.count_body.
Proof.
unfold Qz41.count_body,function_body;cbn [guestFn_rlp_list_count body].
rlp_frame_effect (@item_total_framed F).
Qed.

Local Lemma count_tail_index {F}(s t:state 64 F) count:
has_word s count_key count ->evaluate(count_tail,s)=(None,t) ->
has_word t count_key(count+n2w 1)%w.
Proof.
intros Count Run.
destruct(seq_done _ _ _ _ Run)as(u & Advance & Inc).
assert(C:has_word u count_key count).
{ unfold has_word in *;rewrite(framed_sound count_key (Assign Local off_key (Op Add [Var Local off_key;Var Local total_key])) eq_refl _ _ _ Advance Logic.I);exact Count. }
destruct(assignment_state _ _ _ _ Inc)as(v & Value & ->).
change(eval u (increment count_key(n2w 1))=Some v)in Value.
rewrite(increment_eval _ _ _ _ C)in Value;injection Value as <-.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma checked_count_iteration {F}(original s t:state 64 F) hp fp sp p rem off count:
Qz97.framed original s hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->has_word s off_key off ->
has_word s count_key count ->
w2n off<w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(Qz41.count_body,s)=(None,t) ->
exists enc len,
observes_encoding original(p+off)%w enc len /\
w2n off+header_bytes enc<=w2n rem /\
0<w2n len /\w2n off+w2n len<=w2n rem /\
has_word t off_key(off+len)%w /\has_word t count_key(count+n2w 1)%w.
Proof.
intros Frame P Rem Off Count Less Bound Run.
pose proof(proj1 Frame)as M.
change(evaluate(DecCall total_key One(strlit "rlp_item_total")
[Op Add[Var Local ptr_key;Var Local off_key];Op Sub[Var Local len_key;Var Local off_key]]
count_tail,s)=(None,t))in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Lookup & Read & Tail & ->).
assert(Sub:eval s(Op Sub[Var Local len_key;Var Local off_key])=Some(ValWord(rem-off)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Rem,Off;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(plus_vars _ _ _ _ _ P Off),Sub in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
destruct(observed_checked_item (dec_clock s) z (p+off)%w (rem-off)%w pc ls rt val M Lookup Read)
as(enc & len & Seen & Head & Val).
destruct(encoded_length_replay (dec_clock s) z (dec_clock s) (p+off)%w (rem-off)%w enc len pc ls rt val
M (proj1 M) Seen Seen Lookup Read)as(_ & _ & Positive & Fit).
assert(Left:w2n(rem-off)%w=w2n rem-w2n off)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
rewrite Left in Head,Fit.
assert(Addr:w2n(p+off)%w=w2n p+w2n off)
by(unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt hp);lia).
pose proof Frame as(_ & (_ & Up & Floor & _) & _ & (Dom & Byte & Mem) & _).
assert(Back:unchanged_below(dec_clock s)original(w2n hp)).
{ split;[exact(eq_sym Dom)|split;[exact(eq_sym Byte)|intros a Low;exact(eq_sym(Mem a ltac:(lia)))]]. }
assert(Seen':observes_encoding original(p+off)%w enc len).
{ apply(encoding_below _ _ _ _ _ _ Back (w2n_lt hp));[rewrite Addr;lia|exact Seen]. }
set(mid:=set_var total_key val(set_locals(locals s)z))in Tail.
assert(O:has_word mid off_key off)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(T:has_word mid total_key len)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Val;reflexivity).
assert(C:has_word mid count_key count)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Count).
exists enc,len;split;[exact Seen'|split;[lia|split;[exact Positive|split;[lia|split]]]].
- exact(leave_word s u total_key off_key _ ltac:(discriminate)
(count_tail_updates mid u _ _ _ O T Tail(or_introl eq_refl))).
- exact(leave_word s u total_key count_key _ ltac:(discriminate)(count_tail_index mid u count C Tail)).
Qed.

Theorem checked_count_loop_layout {F}(original s t:state 64 F) hp fp sp p rem off i:
Qz97.framed original s hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->has_word s off_key(n2w off) ->
has_word s count_key(n2w i) ->i<=off<=w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(checked_count_loop,s)=(None,t) ->
exists n,item_layout original p (w2n rem) off n /\
has_word t count_key(n2w(i+N.of_nat n)) /\i+N.of_nat n<=w2n rem.
Proof.
revert s t off i;intro s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t off i Frame P Rem Off Count Rank Bound Run.
assert(NOff:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt rem);lia).
assert(G:eval s Qz41.count_guard=Some(ValWord(if off<?w2n rem then n2w 1 else n2w 0))).
{ unfold Qz41.count_guard;cbn[eval];rewrite Off,Rem;cbn[ValWord word_cmp];rewrite word_lo_w2n,NOff;reflexivity. }
unfold checked_count_loop in Run at 1;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec off(w2n rem))as[Lt|Ge].
- cbn [negb] in Run;destruct(clock s=?0)eqn:Tick;[discriminate|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(Qz41.count_body,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(ordinary_code_sound Qz41.count_body eq_refl _ _ _ Step)as Exit;destruct r;contradiction || discriminate. }
destruct(checked_count_iteration original (dec_clock s) u hp fp sp p rem (n2w off)(n2w i)
Frame P Rem Off Count ltac:(lia) Bound Step)as(enc & len & Seen & Head & Positive & Within & Ou & Cu).
pose proof(evaluate_clock _ _ _ _ Step)as Earlier;cbn[clock set_clock dec_clock]in Earlier.
pose proof(count_frame_step original (dec_clock s) u hp fp sp None Frame Step Logic.I)as Next.
assert(Pu:has_word u ptr_key p)by(unfold has_word;rewrite(framed_sound ptr_key Qz41.count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Ru:has_word u len_key rem)by(unfold has_word;rewrite(framed_sound len_key Qz41.count_body eq_refl _ _ _ Step Logic.I);exact Rem).
rewrite NOff in Head,Within;rewrite <- (n2w_w2n len),word_add_n2w in Ou.
rewrite word_add_n2w in Cu.
destruct(IH(clock u)ltac:(lia) u eq_refl t (off+w2n len)(i+1)
Next Pu Ru Ou Cu ltac:(lia) Bound Run)as(n & Layout & Final & Cap).
exists(Datatypes.S n);split.
+ exact(layout_item original p (w2n rem) off len enc n Seen Head Positive Within Layout).
+ rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat n))with(i+1+N.of_nat n)by lia;exact(conj Final Cap).
- cbn [ValWord]in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;injection Run as <-.
assert(Eq:off=w2n rem)by lia;subst off.
exists O;split;[apply layout_end|rewrite N.add_0_r;split;[exact Count|lia]].
Qed.

Local Transparent guest_table.
Local Example list_count_entry:
FLOOKUP guest_table(strlit "rlp_list_count")=
Some([(ptr_key,One);(len_key,One)],(function_body guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_list_count_layout {F}(s t:state 64 F) hp fp sp p rem pc ls sh out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n p+w2n rem<=w2n hp ->
lookup_code guest_table(strlit "rlp_list_count")[ValWord p;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists n,out=ValWord(n2w(N.of_nat n)) /\item_layout s p (w2n rem) 0 n /\N.of_nat n<dimword 64.
Proof.
intros Map Arena Ord Bound Lookup Run.
unfold lookup_code in Lookup;rewrite list_count_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
unfold function_body in Run;cbn [guestFn_rlp_list_count body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & [= <-] & C & _).
destruct(returned_decl _ _ _ _ _ _ _ C)as(w & z & [= <-] & D & _).
lazymatch type of D with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq checked_count_loop(panLang.Return(Var Local count_key)),entry)=(Some(panSem.Return out),z))in D.
destruct(seq_return_after _ _ _ _ _ (fun a b w E=>no_return_sound (checked_count_loop,a) eq_refl _ _ E w eq_refl) D)as(last & Loop & Return).
assert(Frame:Qz97.framed s entry hp fp sp)by(split;[exact Map|split;[exact Ord|split;[exact Arena|split;[exact(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))|exact(fun a H=>eq_refl)]]]]).
assert(P:has_word entry ptr_key p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word entry len_key rem)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O:has_word entry off_key(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry count_key(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(checked_count_loop_layout s entry last hp fp sp p rem 0 0 Frame P L O N ltac:(lia) Bound Loop)
as(n & Layout & Number & Cap).
rewrite N.add_0_l in Number.
pose proof(returned_expression _ _ _ _ Return)as V;change(has_word last count_key(n2w(N.of_nat n)))in Number.
change(FLOOKUP(locals last)count_key=Some out)in V;unfold has_word in Number;rewrite Number in V;injection V as <-.
exists n;split;[reflexivity|split;[exact Layout|]].
pose proof(w2n_lt rem);lia.
Qed.
End Qzc38.

Module Qzc39.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc38 Qza6 Qz397 Qz6f Qz65 Qz66 Qz97 Qz8c Qz8b Qz6c Qz5f Qz4b Qz17 Qz1 Qz63 Qz49 Qz3e Qz5 Qz3 Qzd7 Qz50f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").

Theorem returned_slice_descriptors {F}(s t:state 64 F) hp fp sp p rem out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->w2n p+w2n rem<=w2n hp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\
bounded_descriptors t hp (w2n count) (w2n p) (w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(bounded_slices_frame s t hp fp sp out Map Arena Ord Run)as(count & Result & CountBound & _).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold function_body in Run;cbn [guestFn_rlp_list_to_slices body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & number & counted & u & Args & Look & Check & Allocate & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;
change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as <-.
rewrite(proj1 Map)in Look.
destruct(returned_list_count_layout (dec_clock s) counted hp fp sp p rem pc ls sh number
Map Arena Ord Bound Look Check)as(n & -> & Layout & Small).
set(size:=n2w(N.of_nat n):word 64)in *.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:Qz97.framed s e hp fp sp)
by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(list_count_framed _ _ _ _ Look s e counted hp fp sp (ValWord size) Pre Check)
as(Mapped & _ & Pointer & Below & _).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Allocate)as(ws & b & l & rt & val & allocated & y & Bytes & Lookup & Alloc & Init & ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as <-.
assert(C:code start=guest_table)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(alloc_array_call _ _ _ _ (dec_clock start) allocated hp fp sp val C Pointer Ord Lookup Alloc)
as(-> & Room & _ & _ & Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i & z & [= <-] & Init2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off & finish & [= <-] & End & ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq slices_loop(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)=
(Some(panSem.Return out),finish))in End.
destruct(seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) End)as(last & Loop & Return).
assert(A:has_word entry array_key hp)by(unfold entry,array,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:has_word entry(strlit "off")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry count_key size)by(unfold entry,array,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:has_word entry ptr_key p)by(unfold entry,array,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(framed_sound array_key slices_loop eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(framed_sound count_key slices_loop eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(returned_expression _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:unchanged_below(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
destruct Below as(D & B & Low).
pose proof Ord as(_ & Up & Floor & _).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room
by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(heap_next hp(n2w(w2n size*16))));lia. }
pose proof(descriptor_loop_layout (dec_clock s) p (w2n rem) 0 n Layout
entry hp 0 (N.of_nat n) (w2n p) (w2n p+w2n rem)
Code Mem ltac:(intros j Bad;lia) (N.le_refl _) (N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia) Bound Span ltac:(lia) A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own & _).
exists size;split;[exact Result|rewrite Size].
pose proof(returned_empty_locals _ _ _ _ Return)as Same.
pose proof(f_equal (@memory _ _) Same:memory finish=memory last)as LastMemory.
intros j Index;destruct(Own j Index)as(src & bytes & Cells & Range).
exists src,bytes;split;[|exact Range].
unfold descriptor in *;change(memory finish(slice_address hp(n2w j))=panSem.Word src /\
memory finish(slice_address hp(n2w j)+n2w 8)%w=panSem.Word bytes).
now rewrite LastMemory.
Qed.
End Qzc39.

Module Qzc3a.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzaa Qzc39 Qz397 Qz65 Qza6 Qz5f Qz4b Qz17 Qz63 Qz1 Qz3 Qz5 Qz49.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_list_dispatch:prog 64:=
match list_site with DecCall _ _ _ _ (Dec _ _ _ b)=>b|_=>Skip end.
Definition witness_list_binding:prog 64:=
DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")
[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))witness_list_dispatch).
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.

Local Transparent guest_table.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem returned_witness_list_descriptors {F}(s t:state 64 F) hp fp sp tag data len total lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord total]) ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<=w2n hp ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists (count:word 64)(entry final:state 64 F),
mapped entry /\slices_frame s entry hp fp sp(w2n count) /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
(forall k,k<>strlit "sl" ->k<>strlit "arr" ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\
globals t=globals final /\memory t=memory final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord Item Low Fit Cap Run.
rewrite witness_list_binding_shape in Run;unfold witness_list_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & val & sliced & last & Args & Lookup & Slice & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Item in Args;change(Some[ValWord data;ValWord len]=Some args)in Args.
injection Args as <-.
rewrite(proj1 Map),list_slice_call_args in Lookup;injection Lookup as <- <- <-.
lazymatch type of Slice with evaluate(_,?u)=_=>set(slicer:=u)in Slice end.
set(Fields:=FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)).
assert(Env:locals slicer=Fields)by reflexivity.
assert(P:has_word slicer(strlit "p")data)by(unfold has_word;rewrite Env;unfold Fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:has_word slicer(strlit "len")len)by(unfold has_word;rewrite Env;unfold Fields;rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_slice_descriptors slicer sliced hp fp sp data len val Map Arena Ord P N ltac:(lia) Slice)
as(count & -> & Rows).
destruct(bounded_slices_frame slicer sliced hp fp sp _ Map Arena Ord Slice)
as(c2 & Eq & _ & Frame);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(arr & final & Read & Dispatch & ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as <-.
lazymatch type of Dispatch with evaluate(_,?u)=_=>set(entry:=u)in * end.
assert(Sl:FLOOKUP(locals entry)(strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by(unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Slice Map).
pose proof(decode_list_alternatives entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(A:has_word entry(strlit "arr")hp)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists count,entry,final;split;[exact Me|split;[exact Frame|split;[exact A|split;[|split;
[|exact(conj eq_refl(conj eq_refl Choice))]]]]].
- intros j J;destruct(Rows j J)as(p & n & Cell & Min & Nz & Max).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros k Diff1 Diff2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide(strlit "arr"=k)),(decide(strlit "sl"=k));congruence.
Qed.

Import Qzb2 Qz68 Qza1 Qz97.

Theorem decoded_step_witness_rows_state {F}(s t:state 64 F) hp fp sp ptr rem lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=null_child /\arena_pointers t hp fp sp) \/
exists (count:word 64)(entry final:state 64 F),
let next:=heap_next hp(n2w(w2n count*16)) in
mapped entry /\arena_pointers entry next fp sp /\ordered_arenas next fp sp /\
w2n hp+w2n count*16<=w2n next /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")rem /\
memory t=memory final /\globals t=globals final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold function_body in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & last & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & finish & _ & Err & ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in * end.
destruct(after_caught_rlp _ _ _ _ start finish _ (proj1 Map) Err)
as(args & body & ls & rt & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:Qz97.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(full_framed _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped & Order & Pointers & _ & _).
destruct(full_slice_endpoint ptr rem value
(guest_full_slice ptr rem body ls rt (dec_clock start) parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag & data & len & -> & Lo & Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(before_list _ _ before finish out (proj1 Mapped) Tail)as[(Returned & ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_witness_list_descriptors before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia) ltac:(lia) Cap List)
as(count & entry & final & M & (Size & Ap & Op & _) & Arr & Rows & Keep & Gl & Mem & Choice).
assert(Pe:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:has_word entry(strlit "n")rem)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj Mem(conj Gl Choice)))))))))).
Qed.
End Qzc3a.

Module Qzc3b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz369 Qzaa Qzad Qz366 Qz65 Qzc37 Qz1 Qz17 Qz5f Qz46 Qz3 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma older_heap_keeps_descriptors {F}(s t:state 64 F) arr count hp lo hi:
old_heap_words s t hp ->w2n arr+16*count<=w2n hp ->
bounded_descriptors s arr count lo hi ->bounded_descriptors t arr count lo hi.
Proof.
intros Old Fit Rows j J;destruct(Rows j J)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Old;[exact Cell| |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.




Import extra.
Import Ast.
Import Qzc3a Qzb2 Qzc02 Qz4b.
End Qzc3b.

Module Qzc3c.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz5f Qz4b Qz63 Qz46 Qzaa Qzad Qz368 Qzb0 Qza8 Qzac Qza1 Qz64 Qz9a Qzc3b Qz65 Qz366 Qz87a Qza0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition record_descriptor_array {F}(s:state 64 F) q arr count lo hi :=
memory s(q+n2w 24)%w=panSem.Word arr /\bounded_descriptors s arr count lo hi.

Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma scratch_branch_descriptor {F}(s t:state 64 F) hp fp sp br arr ptr len out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "br")br ->has_word s(strlit "arr")arr ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\
memory t(q+n2w 16)%w=panSem.Word br /\memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec2")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 16)%w=panSem.Word br /\memory u(q+n2w 24)%w=panSem.Word arr) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec2")q /\has_word entry(strlit "br")br /\
has_word entry(strlit "arr")arr /\has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & B & A & Ps & Ns).
destruct(initialized_branch_record entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val & _ & _ & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(initialized_branch_pointer entry u q br arr ptr len out Q B A Ps Ns Tail).
- exact(descriptor_field_write entry u q (branch_writes br arr ptr len) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail). }
destruct(scratch_record_footprint (strlit "rec2") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & Slots & _).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem returned_witness_branch_fields {F}(s t:state 64 F) hp fp sp arr ptr len lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
bounded_descriptors s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 17 lo hi /\
memory t(q+n2w 16)%w=panSem.Word hp /\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)).
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(branch_node_heap s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & br & z & u & [= <-] & L & Alloc & Tail & ->).
assert(Lookup:FLOOKUP guest_table(strlit "node_new_branch")=
Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:aligned 3 hp) by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(branch_fresh input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)as Fresh.
destruct(new_branch_fields input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)
as(Tag & Zero).
destruct(fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & _ & _ & _).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:has_word entry(strlit "br")hp /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(B & Arr & Ps & Ns).
assert(Code:code entry=guest_table)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(scratch_branch_descriptor entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q & Val & Node & Desc).
pose proof(branch_record_heap entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split]]].
- exact Desc.
- exact(older_heap_keeps_descriptors s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+ exact(Zero i ltac:(lia)).
+ rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp(n2w 176)));lia);lia.
Qed.




Theorem returned_witness_extension_record {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1).
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1)) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- exact Tag. }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact Tag]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qzc3c.

Module Qzc3d.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qz5e Qzc3c Qzc15 Qz65 Qz8d4 Qz39b Qz46.

Open Scope N_scope.

Definition witness_record_rows (frame:witness_frame):N:=
match frame with ExtensionFrame=>2|BranchFrame _=>17 end.

Definition witness_record_branch {F}(s:state 64 F) kinds (live:word 64->Prop)
(at_record:word 64) frame :=
match frame with
|ExtensionFrame=>True
|BranchFrame _=>exists br,live br /\kinds br=branch_block /\
memory s(at_record+n2w 16)%w=panSem.Word br
end.

Fixpoint active_witness_records {F}(s:state 64 F) (hp:word 64) lo hi kinds live
(top:word 64) (frames:list witness_frame):Prop:=
match frames with
|[]=>True
|frame::rest=> exists arr prev,
w2n arr+16*witness_record_rows frame<=w2n hp /\
record_descriptor_array s top arr (witness_record_rows frame)lo hi /\
witness_record_branch s kinds live top frame /\
memory s top=panSem.Word prev /\active_witness_records s hp lo hi kinds live prev rest
end.

Fixpoint active_witness_record_cell (m:word_heap) (top:word 64) (frames:list witness_frame) (addr:word 64):Prop:=
match frames with
|[]=>False
|_::rest=>
addr=top \/addr=(top+n2w 16)%w \/addr=(top+n2w 24)%w \/
exists prev,m top=panSem.Word prev /\active_witness_record_cell m prev rest addr
end.

Theorem preserve_active_witness_records {F}(s t:state 64 F) old_heap new_heap lo hi
kinds live kinds' live' top frames:
active_witness_records s old_heap lo hi kinds live top frames ->w2n old_heap<=w2n new_heap ->
(forall n,live n ->live' n /\kinds' n=kinds n) ->
(forall a,w2n a+8<=w2n old_heap ->memory t a=memory s a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t new_heap lo hi kinds' live' top frames.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Grow Live Heap Scratch;[exact Logic.I|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
exists arr,prev;split;[lia|split].
- split.
+ rewrite Scratch;[exact Pointer|right;right;left;reflexivity].
+ intros i I;destruct(Rows i I)as(q & n & Cell & Span).
exists q,n;split;[|exact Span].
destruct Cell as(A & B);unfold descriptor;split.
* rewrite Heap;[exact A|rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by
(pose proof(w2n_lt old_heap);lia);lia].
* rewrite Heap;[exact B|rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by
(pose proof(w2n_lt old_heap);lia);lia].
- split.
+ destruct frame as[|slot];[exact Logic.I|].
destruct Branch as(br & Old & Kind & P);destruct(Live br Old)as(New & Types).
exists br;split;[exact New|split;[congruence|]].
rewrite Scratch;[exact P|right;left;reflexivity].
+ split.
* rewrite Scratch;[exact Link|left;reflexivity].
* apply(IH prev Tail Grow Live Heap);intros a Seat;apply Scratch;right;right;right.
exists prev;exact(conj Link Seat).
Qed.

Lemma advance_owned_branch_record {F}(s:state 64 F)hp lo hi kinds live top rest j j':
active_witness_records s hp lo hi kinds live top (BranchFrame j::rest) ->
active_witness_records s hp lo hi kinds live top (BranchFrame j'::rest).
Proof. exact(fun A=>A). Qed.

Theorem active_record_observations_in_scratch top frames (m:word_heap) floor ceiling a:
witness_chain m floor ceiling top frames ->
ceiling<=dimword 64 ->active_witness_record_cell m top frames a ->
floor<=w2n a /\w2n a+8<=ceiling.
Proof.
revert top floor;induction frames as[|frame rest IH];intros top floor Chain Limit Cell;[contradiction|].
destruct Chain as(_ & Low & High & _ & prev & Link & Tail).
destruct Cell as[->|[->|[->|(next & W & Later)]]].
- lia.
- rewrite frame_slot_offset by lia;lia.
- rewrite frame_slot_offset by lia;lia.
- rewrite Link in W;injection W as <-.
destruct(IH prev (w2n top+88)Tail Limit Later);lia.
Qed.

Theorem active_record_observations_avoid_metadata (m:word_heap) top frame rest floor ceiling a off:
witness_chain m floor ceiling top(frame::rest) ->ceiling<=dimword 64 ->
active_witness_record_cell m top(frame::rest)a ->(off=32 \/off=40 \/off=80) ->
a<>(top+n2w off)%w.
Proof.
intros (_ & Low & High & _ & prev & Link & Tail) Limit Observe Metadata Eq.
assert(Small:off<88)by(destruct Metadata as[->|[->| ->]];lia).
assert(W:w2n(top+n2w off)%w=w2n top+off)by(apply frame_slot_offset;lia).
apply(f_equal w2n)in Eq;rewrite W in Eq.
destruct Observe as[->|[->|[->|(next & Current & Older)]]].
- destruct Metadata as[->|[->| ->]];lia.
- rewrite frame_slot_offset in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite frame_slot_offset in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Link in Current;injection Current as <-.
destruct(active_record_observations_in_scratch prev rest m (w2n top+88)ceiling a Tail Limit Older);lia.
Qed.
End Qzc3d.

Module Qzc3e.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc3d Qzc3c Qz5e Qz46 Qz8d4 Qz89a Qz39b.

Open Scope N_scope.

Definition witness_range_separated (lo hi:N) kinds (live:word 64->Prop) :=
forall node,live node ->
w2n node+trie_block_bytes(kinds node)<=lo \/hi<=w2n node.

Definition witness_nodes_added_above (floor:N) (old new:word 64->Prop) :=
forall node,new node ->old node \/floor<=w2n node.

Lemma witness_range_survives_allocation lo hi floor kinds old kinds' live:
witness_range_separated lo hi kinds old ->hi<=floor ->
witness_nodes_added_above floor old live ->
(forall n,old n ->kinds' n=kinds n) ->
witness_range_separated lo hi kinds' live.
Proof.
intros SeparatedRanges Hi Fresh Kind n In.
destruct(Fresh n In)as[Was|Above];[rewrite Kind by exact Was;apply SeparatedRanges,Was|right;lia].
Qed.

Lemma witness_node_word_avoids_range lo hi limit kinds live node addr off:
trie_blocks limit live kinds ->limit<=dimword 64 ->live node ->
off+8<=trie_block_bytes(kinds node) ->
witness_range_separated lo hi kinds live ->
lo<=w2n addr ->w2n addr+8<=hi ->addr<>(node+n2w off)%w.
Proof.
intros (Fit & _) Limit In Room SeparatedRanges Low High Eq.
apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(specialize(Fit node In);lia).
destruct(SeparatedRanges node In);lia.
Qed.

Fixpoint separated_record_arrays (mem:word_heap) (top:word 64) frames kinds live:Prop:=
match frames with
|[]=>True
|f::rest=>exists arr prev,
mem(top+n2w 24)%w=panSem.Word arr /\mem top=panSem.Word prev /\
witness_range_separated (w2n arr)(w2n arr+16*witness_record_rows f) kinds live /\
separated_record_arrays mem prev rest kinds live
end.

Theorem old_record_arrays_stay_separated {F}(s t:state 64 F) hp lo hi kinds live kinds' more top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_nodes_added_above (w2n hp) live more ->
(forall n,live n ->kinds' n=kinds n) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
separated_record_arrays (memory t) top frames kinds' more.
Proof.
revert top;induction frames as[|f rest IH];intros top Active Sep Fresh Kind Keep;[exact Logic.I|].
destruct Active as(arr & prev & Fit & (Arr & Rows) & Branch & Link & Tail).
destruct Sep as(arr' & prev' & Arr' & Link' & SeparatedRanges & Rest).
rewrite Arr in Arr';injection Arr' as ->.
rewrite Link in Link';injection Link' as ->.
exists arr',prev';split;[rewrite Keep;[exact Arr|right;right;left;reflexivity]|].
split;[rewrite Keep;[exact Link|now left]|].
split.
- exact(witness_range_survives_allocation _ _ _ _ _ _ _ SeparatedRanges Fit Fresh Kind).
- apply(IH prev' Tail Rest Fresh Kind).
intros a Seat;apply Keep;right;right;right;exists prev';exact(conj Link Seat).
Qed.
End Qzc3e.

Module Qzc3f.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import Qz36b Qzc33 Qza2 Qz5f Qz4b Qz17 Qz39b Qz8d4 Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33 Qz46 Qz89a Qz3 Qzc3e.

Open Scope N_scope.

Definition witness_forest {F}(s:state 64 F) (hp:word 64) lo hi kinds live :=
trie_blocks(w2n hp)live kinds /\
holds(trie_graph_assertion kinds live)(memory s) /\
holds(witness_value_slices lo hi kinds live)(memory s).

Theorem preserve_older_witness_graph (before after:word_heap) (base:word 64) kinds live:
trie_blocks(w2n base)live kinds ->
holds(trie_graph_assertion kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(trie_graph_assertion kinds live)after.
Proof.
intros(Fit & _) Graph Frame;apply(holds_local _ before after);[|exact Graph].
intros a (node & In & At);apply Frame.
pose proof(Fit node In)as Bound.
destruct At as[->|Field].
- destruct(kinds node);cbn [trie_block_bytes]in Bound;lia.
- destruct(kinds node)eqn:Kind;cbn [trie_block_bytes]in Bound;try contradiction.
+ subst a;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
+ destruct Field as(i & Small & ->);unfold slot_address.
rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
Qed.

Theorem publish_witness_graph_node (before after:word_heap) (base:word 64) next lo hi kinds live kind:
trie_blocks(w2n base)live kinds ->w2n base+trie_block_bytes kind<=next ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(trie_block_tag kind) ->
stored_edges(fun n=>live n \/n=base)kind after base ->
(forall off,trie_value_offset kind=Some off ->
trie_witness_span lo hi off(theWord(after(base+n2w off)%w))(theWord(after(base+n2w(off+8))%w))) ->
let more:=fun n=>live n \/n=base in let ks:=extended_kind kinds base kind in
trie_blocks next more ks /\holds(trie_graph_assertion ks more)after /\
holds(witness_value_slices lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag NewEdges NewValue more ks.
split;[apply allocate_trie_block;[exact Layout|exact Extent]|split].
- pose proof(preserve_older_witness_graph before after base kinds live Layout Graph Keep)as Old.
intros n [In| ->].
+ assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn [trie_block_bytes]in Fit;lia. }
unfold ks,extended_kind;destruct(decide _)as[E|_];[contradiction|].
destruct(Old n In)as(Item & Edges);split;[exact Item|].
apply(inherited_edges live more);[intros x H;left;exact H|exact Edges].
+ unfold ks,extended_kind;destruct(decide _)as[_|Ne];[|contradiction].
split;[rewrite Tag;reflexivity|exact NewEdges].
- exact(publish_witness_values before after base lo hi kinds live kind Layout Values Keep NewValue).
Qed.

Theorem publish_hashed_witness_node (before after:word_heap) (base:word 64) next lo hi kinds live:
trie_blocks(w2n base)live kinds ->w2n base+32<=next ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(n2w 0) ->
let more:=fun n=>live n \/n=base in let ks:=extended_kind kinds base hashed_block in
trie_blocks next more ks /\holds(trie_graph_assertion ks more)after /\
holds(witness_value_slices lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag.
exact(publish_witness_graph_node before after base next lo hi kinds live hashed_block
Layout Extent Graph Values Keep Tag Logic.I (fun off H=>False_rect _ ltac:(discriminate H))).
Qed.


Theorem resolved_child_has_witness_graph {F}(s t:state 64 F)
(hp fp sp child:word 64) lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t) /\
holds(witness_value_slices lo hi ks more)(memory t) /\live_child more child /\
(forall n,live n ->more n /\ks n=kinds n) /\witness_nodes_added_above(w2n hp)live more.
Proof.
intros M Arena Order Layout Graph Values Run.
destruct(resolve_step_heap s t hp fp sp _ M Arena Order Run)as(Frame & Child).
pose proof(resolve_step_tag s t hp fp sp _ M Arena Order Run)as Tag.
destruct(resolve_step_post s t hp fp sp _ M Arena Order Run)
as(next & Grow & NextOrder & NextArena & _ & Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+ destruct Layout as(A & B);split;[intros n In;specialize(A n In);lia|exact B].
+ exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Frame)
(conj(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj (fun n In=>conj In eq_refl)(fun n In=>or_introl In))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p & E & Fit)|(p & bytes & hash & E)];[injection E as <-;exact Fit|discriminate E]. }
destruct(publish_hashed_witness_node (memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame (Tag hp eq_refl Nonzero))as(Blocks & Structure & Payload).
exists next,(extended_kind kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+ intros n In;split;[now left|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit & _);specialize(Fit hp In);destruct(kinds hp);cbn [trie_block_bytes]in Fit;lia.
+ intros q [In| ->];[now left|right;lia].
Qed.
End Qzc3f.

Module Qzc40.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc3f Qzc3e Qz8d4 Qz89a Qzc01 Qz39b Qz40c Qzb33 Qz46 Qz427.

Open Scope N_scope.

Theorem preserve_witness_forest_in_region {F}(s t:state 64 F) (hp:word 64) floor lo hi kinds live:
witness_forest s hp lo hi kinds live ->
witness_range_separated 0 floor kinds live ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
witness_forest t hp lo hi kinds live.
Proof.
intros (Layout & Graph & Values) Sep Keep.
assert(Lower:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[trie_block_bytes]in Bad;lia. }
assert(W:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
memory t(node+n2w off)%w=memory s(node+n2w off)%w).
{ intros node off In Fit.
pose proof(proj1 Layout node In)as Bound;pose proof(Lower node In)as Low.
assert(Address:w2n(node+n2w off)%w=w2n node+off)
by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply Keep;rewrite Address;lia. }
split;[exact Layout|split].
- intros node In;destruct(Graph node In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|exact(Lower node In)|].
pose proof(proj1 Layout node In)as Fit;destruct(kinds node);cbn[trie_block_bytes]in Fit;lia.
+ destruct(kinds node)eqn:Kind;cbn [stored_edges]in *;try exact Logic.I.
* rewrite W;[exact Edges|exact In|rewrite Kind;reflexivity].
* intros slot B;unfold slot_at,slot_address;rewrite W.
-- exact(Edges slot B).
-- exact In.
-- rewrite Kind;cbn[trie_block_bytes];lia.
- intros node off In Offset;change(trie_witness_span lo hi off
(theWord(memory t(node+n2w off)%w))(theWord(memory t(node+n2w(off+8))%w))).
assert(Fit:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node);cbn[trie_value_offset]in Offset;try discriminate Offset;
injection Offset as <-;cbn[trie_block_bytes];lia. }
rewrite !W by(assumption || lia);exact(Values node off In Offset).
Qed.
End Qzc40.

Module Qzc41.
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
Import Qz9a9 Qzc31 Qz6ae Qz6ad Qz400 Qz6ac Qz40a Qz9cc Qz6b0 Qzc40 Qzc3e Qzc3f Qz5d1 Qz162 Qz4b Qz17 Qz46 Qz4c Qz4d Qz63 Qz2a0 Qz1b Qz778 Qz196 Qz7e Qz1 Qz3 Qz5 Qz191 Qz2f5 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma world_field_address {F}(s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
eval s(global_field(strlit "ws")(n2w off))=Some(ValWord(ws+n2w off)%w).
Proof.
intro W;unfold global_field;cbn [eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Lemma block_initializer_preserves_earlier {F}:@old_cell_tail F block_creation.
Proof.
change(@old_cell_tail F(Seq(allocate_global_bytes(strlit "bs")80)block_state_fields)).
apply allocate_field_tail;[discriminate|reflexivity|exact block_state_fields_preserve_input].
Qed.

Local Lemma cache_install_shape:
install_witness_cache=Store(global_field(strlit "ws")(n2w 32))(Var Local(strlit "t")).
Proof. reflexivity. Qed.

Theorem world_cache_initializer_keeps_word {F}(s t:state 64 F) ws a ret:
mapped s ->allocated_through(w2n a+8)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->a<>(ws+n2w 32)%w ->
evaluate(witness_cache_initializer,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M (hp & Hp & Below & Limit) Ws Apart Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)
as(args & body & ls & shape & val & z & last & _ & L & _ & Call & Scalar & _ & Tail & ->).
destruct(shaped_one val Scalar)as(tab & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(bound:=set_var (strlit "t")(ValWord tab)(set_locals(locals s)z))in Tail.
assert(Copy:memory z a=memory s a).
{ exact(constructor_heap_prefix callee z hp _ M Hp Limit Call a Below). }
assert(W:FLOOKUP(globals bound)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key (strlit "ws") field_constructors world_state_unchanged_by_tables
(function_body guestFn_htab_new,callee)(proj1 M)ltac:(vm_compute;reflexivity) _ _ Call).
exact Ws. }
assert(Alloc:allocated_through(w2n a+8)(globals bound)).
{ exact(table_run_floor callee z (function_body guestFn_htab_new) _ (w2n a+8)
eq_refl M (ex_intro _ hp(conj Hp(conj Below Limit)))Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(returning_sequence install_witness_cache block_creation bound last ret eq_refl Tail)
as(u & Store & Rest).
rewrite cache_install_shape in Store.
assert(T:has_word bound(strlit "t")tab)by apply bind_same.
destruct(stored_word bound u _ (Var Local(strlit "t")) _ tab(world_field_address bound ws 32 W)T Store)
as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(Map:mapped bound)by exact(mapped_preserved _ _ _ _ Call M).
change(memory last a=memory s a).
rewrite(block_initializer_preserves_earlier u last a ret (mapped_preserved _ _ _ _ Store Map)
ltac:(rewrite G;exact Alloc)Rest),Keep by exact Apart.
exact Copy.
Qed.

Theorem world_fields_install_witness_forest {F}(s t:state 64 F)
(hp ws root:word 64) floor lo hi kinds live ret:
mapped s ->allocated_through(w2n hp)(globals s) ->
allocated_through(w2n ws+40)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
has_word s(strlit "root")root ->w2n ws+40<=floor ->
witness_forest s hp lo hi kinds live ->witness_range_separated 0 floor kinds live ->
evaluate(world_state_fields,s)=(Some(panSem.Return ret),t) ->
memory t(ws+n2w 24)%w=panSem.Word root /\witness_forest t hp lo hi kinds live /\
forall a,allocated_through(w2n a+8)(globals s) ->a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a.
Proof.
intros M Alloc World Ws Root Low Forest Sep Run.
destruct World as(front & H & Fit & Top).
assert(Offsets:forall off,off<40 ->w2n(ws+n2w off)%w=w2n ws+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt front);lia).
rewrite witness_cache_initializer_shape in Run.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer s t ret eq_refl Run)as(u & Put & Rest).
destruct(stored_word s u _ (Var Local(strlit "root")) _ root(world_field_address s ws 24 Ws)Root Put)
as(_ & Value & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Map:mapped u)by exact(mapped_preserved _ _ _ _ Put M).
assert(W:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws))by(exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ws"))G)Ws)).
assert(Keep:forall a,allocated_through(w2n a+8)(globals s) ->
a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a).
{ intros a Backed Apart24 Apart32.
rewrite(world_cache_initializer_keeps_word u t ws a ret Map ltac:(now rewrite G) W Apart32 Rest).
exact(Other a Apart24). }
split.
- rewrite(world_cache_initializer_keeps_word u t ws (ws+n2w 24)%w ret Map).
+ exact Value.
+ rewrite G;exists front;split;[exact H|rewrite Offsets by lia;lia].
+ exact W.
+ intro E;apply(f_equal w2n)in E;rewrite !Offsets in E by lia;lia.
+ exact Rest.
- split;[|exact Keep].
apply(preserve_witness_forest_in_region s t hp floor lo hi kinds live Forest Sep).
intros a Above Below.
assert(Distinct:forall off,off<40 ->a<>(ws+n2w off)%w).
{ intros off Small ->;rewrite Offsets in Above by exact Small;lia. }
apply Keep;[|exact(Distinct 24 ltac:(lia))|exact(Distinct 32 ltac:(lia))].
destruct Alloc as(top & Ptr & Bound & Ceiling).
exists top;split;[exact Ptr|lia].
Qed.
End Qzc41.

Module Qzc42.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc14 Qzc15 Qzc03 Qz9b2 Qz9a9 Qzc41 Qz6ad Qz6ae Qz70 Qz4c Qz400 Qz2c8 Qz248 Qz191 Qz7e Qz40a Qz5d1 Qz162 Qz4b Qz17 Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz4d Qz60 Qz63 Qz51 Qz778 Qz2ff Qz29f Qz2a0 Qz5f.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition state_init_guest:=function_body guestFn_state_init.
Local Definition world_store off key:prog 64:=Store(global_field(strlit "ws")(n2w off))(loc key).
Local Definition world_root_prefix:=before_mark public_root_mark state_init_guest.

Local Lemma world_root_prefix_shape:world_root_prefix=
Seq(allocate_global_bytes(strlit "ws")40)
(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root")
(Seq(world_store 16 "codedb")panLang.Skip))).
Proof. reflexivity. Qed.

Local Lemma world_witness_prefix_keeps {F}(s t:state 64 F) (hp a:word 64):
mapped s ->heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->
evaluate(world_root_prefix,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Hp Range Run;rewrite world_root_prefix_shape in Run.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Tail).
destruct(seq_done _ _ _ _ Tail)as(v & PutDb & Rest).
destruct(seq_done _ _ _ _ Rest)as(w & PutHash & Last).
destruct(seq_done _ _ _ _ Last)as(z & PutCode & End).
rewrite evaluate_eqn in End;injection End as <-.
destruct(allocate_global_layout s u (strlit "ws")40 hp (proj1 M) Hp(proj2 Range)eq_refl Alloc)
as(Room & Top & Aligned & G).
assert(Ws:FLOOKUP(globals u)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(H:allocated_through(w2n a+8)(globals u)).
{ exists(heap_next hp(n2w 40));rewrite G,!FLOOKUP_UPDATE;split;[reflexivity|lia]. }
destruct(store_keeps_bindings _ _ _ _ PutDb)as(_ & Gv).
destruct(store_keeps_bindings _ _ _ _ PutHash)as(_ & Gw).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mu.
pose proof(mapped_preserved _ _ _ _ PutDb Mu)as Mv.
pose proof(mapped_preserved _ _ _ _ PutHash Mv)as Mw.
rewrite(field_cell_store(strlit "ws")(n2w 16)(loc "codedb")eq_refl w z a hp Mw
ltac:(rewrite Gw,Gv;exact H)ltac:(rewrite Gw,Gv;exact Ws)(proj1 Range)(proj2 Range)PutCode).
rewrite(field_cell_store(strlit "ws")(n2w 8)(loc "state_root")eq_refl v w a hp Mv
ltac:(rewrite Gv;exact H)ltac:(rewrite Gv;exact Ws)(proj1 Range)(proj2 Range)PutHash).
rewrite(field_cell_store(strlit "ws")(n2w 0)(loc "nodedb")eq_refl u v a hp Mu
H Ws(proj1 Range)(proj2 Range)PutDb).
exact(allocated_call_safe Global(strlit "ws")(strlit "alloc")[Const(n2w 40)]
(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp Range))Alloc).
Qed.

Theorem state_init_witness_entry {F}(s t:state 64 F) (hp db hash descriptors:word 64) n lo hi ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n descriptors+16*n<=w2n hp ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
owned_witness_database s db descriptors n lo hi ->
evaluate(state_init_guest,s)=(Some(panSem.Return ret),t) ->
exists en last root (post closed:state 64 F),
reached state_init_guest s (function_body guestFn_decode_witness_to_mpt)en /\
has_word en(strlit "db")db /\has_word en(strlit "root_hash")hash /\
owned_witness_database en db descriptors n lo hi /\
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
mapped en /\(forall fp sp,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
arena_pointers en (heap_next hp(n2w 40))fp sp /\ordered_arenas (heap_next hp(n2w 40))fp sp) /\
w2n hp+40<=w2n(heap_next hp(n2w 40)) /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp) /\memory en hp=panSem.Word db /\
FLOOKUP(locals post)(strlit "root")=Some root /\mapped post /\
memory post=memory last /\globals post=globals last /\
evaluate(world_state_fields,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros M Hp Top Descs Db Hash Owner Run.
change(evaluate(Seq(allocate_global_bytes(strlit "ws")40)
(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root")
(Seq(world_store 16 "codedb")root_binding))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) _ s t ret eq_refl Run)
as(x & Alloc & Rest).
destruct(returning_sequence (world_store 0 "nodedb") _ x t ret eq_refl Rest)as(y & PutDb & Rest').
destruct(returning_sequence (world_store 8 "state_root") _ y t ret eq_refl Rest')as(z & PutHash & Last).
destruct(returning_sequence (world_store 16 "codedb") root_binding z t ret eq_refl Last)as(u & PutCode & Body).
assert(At:reached state_init_guest s root_binding u).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ PutCode)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutHash)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutDb)].
eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Alloc)]. }
assert(Cut:evaluate(world_root_prefix,s)=(None,u)).
{ rewrite world_root_prefix_shape.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Alloc.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutDb.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutHash.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutCode.
rewrite evaluate_eqn;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a Low;exact(world_witness_prefix_keeps s u hp a M Hp(conj Low Top)Cut). }
pose proof(table_run_floor s u world_root_prefix None(w2n hp)eq_refl M
ltac:(exists hp;split;[exact Hp|lia])Cut (or_introl eq_refl))as Floor.
destruct(evaluate_invariants _ _ _ _ Cut)as(Dom & _ & Endian & _).
assert(OwnerU:owned_witness_database u db descriptors n lo hi).
{ apply(owned_witness_database_keeps s u db descriptors n lo hi hp Owner Hp Floor).
- exact Dom.
- exact Endian.
- intros a Above Below;exact(Keep a Below).
- apply(descriptor_rows_stay s u descriptors hp n lo hi Descs
(proj2(owned_witness_database_lookup s db descriptors n lo hi Owner))).
intros a Above Below;exact(Keep a Below). }
assert(Locs:locals u=locals s).
{ rewrite(proj1(store_keeps_bindings _ _ _ _ PutCode)),(proj1(store_keeps_bindings _ _ _ _ PutHash)),
(proj1(store_keeps_bindings _ _ _ _ PutDb)).
exact(global_call_locals _ _ _ _ _ Alloc). }
assert(DbU:has_word u(strlit "nodedb")db)by(unfold has_word;rewrite Locs;exact Db).
assert(HashU:has_word u(strlit "state_root")hash)by(unfold has_word;rewrite Locs;exact Hash).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Body)
as(args & pc & ls & rt & val & last & exit & Args & Look & Visit & Call & _ & _ & Suffix & Exit).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite DbU,HashU in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some
([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
lazymatch type of Suffix with evaluate(_,?entry)=_=>set(post:=entry)in * end.
destruct(allocate_global_layout s x (strlit "ws")40 hp (proj1 M)Hp Top eq_refl Alloc)
as(Room & Limit & Aligned & G).
assert(Global:globals en=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 40)))) |+
(strlit "ws",ValWord hp)).
{ unfold en;cbn [set_locals dec_clock set_clock globals].
rewrite(proj2(store_keeps_bindings _ _ _ _ PutCode)),
(proj2(store_keeps_bindings _ _ _ _ PutHash)),(proj2(store_keeps_bindings _ _ _ _ PutDb)).
exact G. }
assert(Map:mapped en)by exact(path_mapped _ _ _ _ M Visit).
assert(Arenas:forall fp sp,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
arena_pointers en (heap_next hp(n2w 40))fp sp /\ordered_arenas (heap_next hp(n2w 40))fp sp).
{ intros fp sp Ptr (Base & _ & FpFloor & Between & High & _ & FpAligned & SpAligned).
split.
- unfold arena_pointers;rewrite Global,!FLOOKUP_UPDATE;exact(conj eq_refl(proj2 Ptr)).
- split;[lia|exact(conj Limit(conj FpFloor(conj Between(conj High(conj Aligned(conj FpAligned SpAligned))))))]. }
assert(Ws:FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp))by(rewrite Global,FLOOKUP_UPDATE;reflexivity).
assert(Installed:memory en hp=panSem.Word db).
{ assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ PutDb Mx).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ PutHash My).
assert(Wx:FLOOKUP(globals x)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wy:FLOOKUP(globals y)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(store_keeps_bindings _ _ _ _ PutDb));exact Wx).
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(store_keeps_bindings _ _ _ _ PutHash));exact Wy).
assert(Dx:has_word x(strlit "nodedb")db)by(unfold has_word;rewrite(global_call_locals _ _ _ _ _ Alloc);exact Db).
pose proof(world_field_address x hp 0 Wx)as Addr.
rewrite(proj1 WORD_ADD_0)in Addr.
destruct(stored_word x y _ (loc "nodedb") _ db Addr Dx PutDb)as(_ & Pointer & _).
assert(Offsets:forall off,off<=16 ->w2n(hp+n2w off)%w=w2n hp+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt(heap_next hp(n2w 40)));lia).
change(memory u hp=panSem.Word db).
rewrite(store_above z u _ _ _ (w2n hp+1) Mz (world_field_address z hp 16 Wz)
ltac:(rewrite Offsets by lia;lia) PutCode hp ltac:(lia)).
rewrite(store_above y z _ _ _ (w2n hp+1) My (world_field_address y hp 8 Wy)
ltac:(rewrite Offsets by lia;lia) PutHash hp ltac:(lia)).
exact Pointer. }
assert(LocalRoot:FLOOKUP(locals post)(strlit "root")=Some val)
by(unfold post;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapPost:mapped post)by exact(mapped_preserved _ _ _ _ Call Map).
exists en,last,val,post,exit.
split;[exact Visit|split;[reflexivity|split;[reflexivity|split]]].
- destruct OwnerU as(keys & nodes & order & cap & Index & Count & Extent & Layout).
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj Extent Layout))).
- split;[exact Call|split;[exact Map|split;[exact Arenas|]]].
split;[exact Room|split;[exact Ws|split;[exact Installed|split;[exact LocalRoot|split;[exact MapPost|]]]]].
split;[reflexivity|split;[reflexivity|split;[exact Suffix|]]].
exact(conj(f_equal (@memory _ _)Exit)(f_equal (@globals _ _)Exit)).
Qed.
End Qzc42.

Module Qzc43.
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
Import Qz3c.
Lemma returning_binding_state {F} k sh f args q root (start s t:state 64 F) ret :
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
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
Qed.
Lemma marked_scope_path {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), reached (marked_buffer key size tail) s tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s) E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & _ & Mark & R0 & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ R0 E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & _ & Allocate & R1 & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w size)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact R1|];split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)|]].
unfold has_word,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8 (split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
End Qzc43.

Module Qzc44.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc03 Qzc00 Qz196 Qz7e Qz19d Qz191 Qz50 Qz154 Qza1 Qz9b Qz63 Qz1 Qz5 Qz3 Qz2a0 Qzc43 Qz9d Qz97 Qz5f Qz4b Qz17.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=function_body guestFn__decode_witness_node.

Definition witness_hash_suffix:prog 64:=
match witness_root_body with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q))))=>q
|_=>Skip end.

Local Lemma return_nonempty_root_prefix {F}(s t:state 64 F) g tail v:
v<>ValWord(n2w 0) ->
evaluate(Seq(If g (panLang.Return(Const(n2w 0)))panLang.Skip)tail,s)=
(Some(panSem.Return v),t) ->
evaluate(If g (panLang.Return(Const(n2w 0)))panLang.Skip,s)=(None,s) /\
evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros Nonzero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run|-*;cbn[evaluate_body]in Run|-*.
destruct(eval s g)as[[[test]| |]|];try discriminate Run.
destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[injection Run as Eq _;congruence|discriminate Run].
- rewrite(evaluate_eqn panLang.Skip)in Run|-*;auto.
Qed.

Local Example decode_root_lookup_names:
FLOOKUP guest_table(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(function_body guestFn_memeq,One)) /\
FLOOKUP guest_table(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(function_body guestFn_nodedb_lookup,Comb[One;One;One])) /\
FLOOKUP guest_table(strlit "_decode_witness_node")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(decode_root_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem returned_witness_root_input {F}(s t:state 64 F) db hash arr count lo hi ret:
code s=guest_table ->has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
witness_database_rows s db arr count lo hi ->
evaluate(witness_root_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
exists en final p n child (post closed:state 64 F),
reached witness_root_body s decode_root_body en /\
has_word en(strlit "db")db /\has_word en(strlit "p")p /\has_word en(strlit "n")n /\
lo<=w2n p /\w2n p+w2n n<=hi /\
evaluate(decode_root_body,en)=(Some(panSem.Return child),final) /\
(forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qz97.framed s en hp fp sp) /\
FLOOKUP(locals post)(strlit "nd")=Some child /\has_word post(strlit "root_hash")hash /\
code post=guest_table /\memory post=memory final /\globals post=globals final /\
evaluate(witness_hash_suffix,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros C DB H Owned Run Nonzero.
destruct(decode_root_lookup_names)as(EqualDecl & LookupDecl & DecodeDecl).
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root witness_root_body s) Run)
as(args & body & ls & shape & eq & compared & last & _ & Found & _ & Compare & AtComp & Rest & ExitCompare).
unfold lookup_code in Found;rewrite C,EqualDecl in Found.
destruct(_ && _)%bool;[injection Found as <- <- <-|discriminate Found].
lazymatch type of Compare with evaluate(_,?st)=_ =>
pose proof(comparison_preserves_frame st compared _ C Compare)as Frame end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(comp:=st) in * end.
assert(Ccomp:code comp=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)C).
destruct(return_nonempty_root_prefix comp last _ _ _ Nonzero Rest)as(Skip & Query).
assert(DbComp:has_word comp(strlit "db")db)
by(unfold comp,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DB).
assert(Hcomp:has_word comp(strlit "root_hash")hash)
by(unfold comp,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
lazymatch type of Rest with evaluate(Seq ?a ?b,_)=_ =>
pose proof(reached_child _ _ _ _ _ _ AtComp(seq_right_run a b comp comp Skip))as AtQuery
end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ AtQuery Query)
as(vs & qb & qls & qsh & result & found & final & Args & Look & _ & Read & AtNear & Tail & ExitQuery).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbComp,Hcomp in Args;injection Args as <-.
rewrite Ccomp in Look;pose proof Look as LookupFrame.
unfold lookup_code in Look;rewrite LookupDecl in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(witness_database_result_shape entry found result Read)as[Miss|(vp & vn & Hit)].
{ subst result.
lazymatch type of Tail with evaluate(Seq(If ?g ?ok _) _,?st)=_ =>
set(at_guard:=st) in *;
assert(Yes:eval at_guard g=Some(ValWord(n2w 1)))by
(unfold at_guard;cbn[eval set_var set_locals locals witness_leaf_value];rewrite FLOOKUP_UPDATE;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Yes in Tail;
destruct(evaluate(ok,at_guard))as[[out|]done]eqn:Fail
end.
all:assert(Cguard:code at_guard=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
- injection Tail as CodeFail _;subst out;exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Cguard Fail I).
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Cguard Fail I). }
subst result.
lazymatch type of Tail with evaluate(_,?st)=_=>set(near_decode:=st)in * end.
assert(Cnear:code near_decode=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
lazymatch type of Tail with evaluate(Seq(If ?g ?ok panLang.Skip) ?q,near_decode)=_ =>
destruct(returning_sequence (If g ok panLang.Skip)q near_decode final ret eq_refl Tail)
as(guarded & Guard & Decode);
pose proof(mpt_fail_guard g _ near_decode guarded Cnear Guard)as Same;
subst guarded;
pose proof(reached_child _ _ _ _ _ _ AtNear
(seq_right_run (If g ok panLang.Skip)q near_decode near_decode Guard))as DecoderCall
end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ DecoderCall Decode)
as(vs & dbd & dls & dsh & child & decoded & wrapper_tail & DArgs & DLook & AtDecode & DRun & _ & After & ExitDecode).
assert(R:FLOOKUP(locals near_decode)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold near_decode;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(DbNear:has_word near_decode(strlit "db")db)
by(unfold near_decode,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DbComp).
cbn[extra.OPT_MMAP eval]in DArgs;rewrite DbNear,R in DArgs;injection DArgs as <-.
unfold lookup_code in DLook;rewrite Cnear,DecodeDecl in DLook.
destruct(_ && _)%bool eqn:Shape in DLook;[injection DLook as <- <- <-|discriminate DLook].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
assert(Shapes:shape_of vp=One /\shape_of vn=One).
{ inversion Shape as[|a b xs ys _ Next];subst.
inversion Next as[|c d cs ds P Last];subst.
inversion Last as[|e h es hs N _];split;symmetry;assumption. }
destruct(shaped_one vp(proj1 Shapes))as(p & ->).
destruct(shaped_one vn(proj2 Shapes))as(n & ->).
assert(Rows: witness_database_rows entry db arr count lo hi).
{ change(witness_database_rows(state_frame entry)db arr count lo hi).
change(state_frame compared=state_frame s)in Frame.
change(witness_database_rows(state_frame compared)db arr count lo hi).
rewrite Frame;exact Owned. }
destruct(returned_witness_database_hit entry found db hash arr count lo hi p n Ccomp
eq_refl eq_refl Rows Read)as(_ & _ & _ & Bounds).
lazymatch type of DRun with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of After with evaluate(_,?st)=_=>set(post:=st) in * end.
assert(Orig:state_frame entry=state_frame s)
by(change(state_frame compared=state_frame s);exact Frame).
assert(EntryFrame:forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qz97.framed s en hp fp sp).
{ intros hp fp sp Map Arena Order.
pose proof(f_equal (@memory _ _)Orig)as Mem;change(memory entry=memory s)in Mem.
pose proof(f_equal (@globals _ _)Orig)as G;change(globals entry=globals s)in G.
pose proof(f_equal (@memaddrs _ _)Orig)as Dom;change(memaddrs entry=memaddrs s)in Dom.
pose proof(f_equal (@be _ _)Orig)as Endian;change(be entry=be s)in Endian.
assert(E:Qz97.framed s entry hp fp sp).
{ split;[exact(conj Ccomp(eq_trans Dom(proj2 Map)))|split;[exact Order|]].
split;[unfold arena_pointers;rewrite G;exact Arena|].
split;[exact(conj Dom(conj Endian(fun a _=>f_equal(fun m=>m a)Mem)))|
intros a _;exact(f_equal(fun m=>m a)Mem)]. }
exact(database_lookup_frame _ _ _ _ LookupFrame s entry found hp fp sp _ E Read). }
assert(HashPost:has_word post(strlit "root_hash")hash).
{ unfold post,near_decode,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hcomp. }
assert(NodePost:FLOOKUP(locals post)(strlit "nd")=Some child).
{ unfold post;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cpost:code post=guest_table).
{ unfold post;cbn [set_var set_locals code].
rewrite(evaluate_code_invariant _ _ _ _ DRun);exact Cnear. }
assert(Mem:memory t=memory wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
assert(Glob:globals t=globals wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
exists en,decoded,p,n,child,post,wrapper_tail;split;[exact AtDecode|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
split;[tauto|split;[tauto|split;[exact DRun|split;[exact EntryFrame|]]]].
exact(conj NodePost(conj HashPost(conj Cpost(conj eq_refl(conj eq_refl(conj After(conj Mem Glob))))))).
Qed.
End Qzc44.

Module Qzc45.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzc3a Qzc3c Qzc37 Qz65 Qzc3b Qz36a Qzac Qzb2 Qz369 Qzb1 Qzb0 Qzad Qz5e Qzaf Qz5f Qz4b Qz64 Qza6 Qzaa Qzc3d Qzc3f Qzc34 Qzc01 Qz39b Qz40c Qz427 Qzb33 Qz8d4 Qz89a Qzc3e Qz46 Qz17 Qz162 Qz3 Qz1.

Open Scope N_scope.

Definition witness_step_fields {F}(s:state 64 F) (hp:word 64) lo hi kinds live out:Prop:=
(exists node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\live_child live node) \/
(exists frame record arr,out=built_record record /\
(frame=ExtensionFrame \/frame=BranchFrame 0) /\
w2n arr+16*witness_record_rows frame<=w2n hp /\
record_descriptor_array s record arr(witness_record_rows frame)lo hi /\
witness_record_branch s kinds live record frame /\frame_fields(memory s)record frame /\
witness_range_separated(w2n arr)(w2n arr+16*witness_record_rows frame)kinds live).

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.

Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.

Theorem decoded_step_publishes_witness_forest {F}(s t:state 64 F)
(hp fp sp input size:word 64) lo hi kinds live out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
witness_forest s hp lo hi kinds live ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,heap_ptr_at t next /\w2n hp<=w2n next /\
witness_forest t next lo hi ks more /\
(forall n,live n ->more n /\ks n=kinds n) /\
witness_nodes_added_above(w2n hp)live more /\
witness_step_fields t next lo hi ks more out.
Proof.
intros M Arena Order P N Low High Upper (Layout & Graph & Values) Run.
pose proof(decode_step_old_heap s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(preserve_older_witness_graph _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(decoded_step_witness_rows_state s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & Mem & G & Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
left;exists(n2w 0);split;[exact Empty|left;reflexivity]. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_old_heap entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_witness_leaf_fields arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & Value & Length & L & H & Tag).
destruct(decode_leaf_node arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_ & Room & Next & _ & _).
set(next:=heap_next base(n2w 64))in *.
set(ks:=extended_kind kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload (fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag) Logic.I
(fresh_witness_leaf_value (memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New & NewGraph & NewValue).
exists next,ks,more;split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
left;exists base;split;[exact Answer|right;right;reflexivity].
+ destruct(returned_witness_extension_record arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & _).
destruct(extension_record_owner arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
* unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem,MArm;exact Record.
* split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros).
destruct(decode_branch_node entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
set(next:=heap_next base(n2w 176))in *.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(rounded_heap_interval base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:stored_edges(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold slot_at,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(fresh_witness_branch_value _ _ _ _ Zero))
as(New & NewGraph & NewValue).
exists next,(extended_kind kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold heap_ptr_at;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+ unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem;exact Record.
+ split.
* exists base;split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|rewrite Mem;exact Link]].
* split;[rewrite Mem;exact Fields|].
intros q [Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
End Qzc45.

Module Qzc46.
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
Import Parameters.
Import Qzc45 Qzb3 Qz360 Qzb2 Qz64 Qzae Qzb1 Qzb0 Qz5c Qzc3d Qzc3c Qzb9 Qz61 Qz5e Qz62 Qz5f Qz4b Qz36a Qzaf Qzac Qzc3f Qzc34 Qzc01 Qz39b Qz8d4 Qz89a Qzc14 Qzc15 Qz162 Qz46 Qz3 Qz17 Qz5 Qz1 Qz3c Qz1b Qz7f Qz366 Qz65 Qzc3b Qz159 Qz4c Qz4d Qz60 Qzc3e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.

Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.

Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.

Theorem decode_iteration_keeps_graph {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
witness_configuration s hp fp sp top frames 1 ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next /\witness_configuration t next fp scratch top' frames' mode /\
owned_witness_database t db originals n lo hi /\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays (memory t) top' frames' ks more /\
witness_forest t next lo hi ks more /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) /\
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,frames'=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Owned Size Rows Separated Forest
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(decode_step_old_heap callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(decoded_step_publishes_witness_forest callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Call)
as(forest_heap & ks & more & Heap & _ & (Blocks & Graph & Values) & Extends & NewAbove & Fields).
destruct(decode_iteration_slice s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep & _).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(active_record_observations_in_scratch top frames (memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate) A);lia. }
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->has_word s k w ->has_word entry k w).
{ intros k w Diff W;unfold entry;apply bind_other;[congruence|exact W]. }
assert(T:has_word entry top_key top)by exact(EntryWord top_key top ltac:(discriminate) Top).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
match goal with |- ?goal => assert(Finish:forall scratch new_top new_frames mode,
arena_pointers t next fp scratch ->ordered_arenas next fp scratch ->
heap_ptr_at z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
has_word t top_key new_top ->has_word t empty_mode(n2w mode) ->
live_mode t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames /\
separated_record_arrays (memory t) top frames ks more /\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays (memory t) new_top new_frames ks more ->
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) ->
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,new_frames=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) ->
goal)) end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove (fun n0 H=>proj2(Extends n0 H)) KeepRecords)|].
intros Active Sep Locals Choice.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(owned_witness_database_keeps s t db originals n lo hi hp Owned (proj1 Ptrs)
_ Dom Endian _ _).
+ exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+ intros a _ Fits;exact(Old a Fits).
+ refine(descriptor_rows_stay s t originals hp n lo hi Size
(proj2(owned_witness_database_lookup s db originals n lo hi Owned)) _).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj (fun n0 H=>proj2(Extends n0 H))(conj Locals Choice))))].
exact(conj Blocks(conj(preserve_older_witness_graph _ _ next _ _ Blocks Graph Keep)
(preserve_older_witness_values _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with |- ?goal =>
assert(ReturnChild:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->arena_pointers z next fp sp ->ordered_arenas next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(child_decode_tail entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:arena_pointers t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:has_word t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child
ltac:(discriminate));apply bind_same. }
assert(Result:live_child more child).
{ destruct Fields as[(child' & Ans & In)|(f & rec & arr & Ans & _)];
rewrite Answer in Ans;[injection Ans as <-;exact In|unfold built_record in Ans;discriminate Ans]. }
assert(Top':has_word t top_key top).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) top_key top ltac:(discriminate)).
apply(bind_other _ (strlit "result") (ValWord child) top_key top ltac:(discriminate));exact T. }
assert(Mode':has_word t empty_mode(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply bind_same]).
destruct(Finish sp top frames 0 End Ord (proj1 Arena)
ltac:(rewrite Mem;exact Ch) ltac:(rewrite Mem;exact Own) Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal (fun m=>m a)Mem))
as(Active & Sep & Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) k w ltac:(congruence)).
apply(bind_other _ (strlit "result") (ValWord child) k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V & Arena & Ord & Ch & Own)|
[(child & V & Fit & Arena & Ord & Ch & Own)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child & Ans & _)|(frame & record & arr & Ans & Fresh & Extent & Desc & Branch & Frame & SepNew)].
{ rewrite V in Ans;unfold built_record in Ans;discriminate Ans. }
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame (memory z) q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record & Ans & Own & OldOwn).
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' & Top' & Mode' & Slot & G & _).
pose proof(install_branch_owners entry u (ValWord(n2w 1)) q top
(w2n sp)scratchEnd frames f (w2n next) D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_ & B & A & C & _);lia. }
assert(End:arena_pointers t next fp q).
{ rewrite Exit;change(arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Arena. }
assert(TopFinal:has_word t top_key q)by exact(Leave top_key q ltac:(discriminate) Top').
assert(MdFinal:has_word t empty_mode(n2w 2))by exact(Leave empty_mode (n2w 2) ltac:(discriminate) Mode').
assert(SlotFinal:has_word t(strlit "slot")(first_slot f))
by exact(Leave (strlit "slot") (first_slot f) ltac:(discriminate) Slot).
destruct(Finish q q (f::frames) 2 End Ord (proj1 Arena)
ltac:(rewrite Exit;exact Ch') ltac:(rewrite Exit;exact Own') TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate]) KeepNew)as(Old & SepOld & Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
apply Finish'.
+ change(exists a prev,w2n a+16*witness_record_rows f<=w2n next /\
record_descriptor_array t q a(witness_record_rows f)lo hi /\
witness_record_branch t ks more q f /\memory t q=panSem.Word prev /\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
* destruct Desc as(A & B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(older_heap_keeps_descriptors z t arr (witness_record_rows f)next lo hi KeepNew Extent B).
* split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br & In & K & Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+ exists arr,top;split.
* rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
* split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+ intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
* rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
* apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia) T (EntryWord k w Diff W) Install).
+ right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
Qed.
End Qzc46.

Module Qzc47.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz5f Qz63 Qz49 Qza1 Qza2 Qz97 Qz67 Qz9c Qzc03 Qzc00.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition resolved_reference (ptr len hash:word 64):panSem.v 64:=
panSem.RStruct[ValWord(n2w 1);ValWord ptr;ValWord len;ValWord hash].

Local Example reference_database_lookup:
FLOOKUP guest_table(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(function_body guestFn_nodedb_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_reference_span {F}(s t:state 64 F) hp fp sp db arr count lo hi
input size ptr len hash:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "db")db ->has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->
(forall en,framed s en hp fp sp ->witness_database_rows en db arr count lo hi) ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(resolved_reference ptr len hash)),t) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros M Arena Order Db P N Low High Owned Run.
unfold function_body in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(after_caught_rlp _ _ _ _ start u _ (proj1 M) Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
set(entry:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s entry hp fp sp)
by(split;[exact M|split;[exact Order|split;[exact Arena|split;repeat split;intros;reflexivity]]]).
pose proof(item_framed _ _ _ _ Look s entry z hp fp sp item Pre Read)as Post.
destruct(returned_item_words _ _ _ _ entry z item Look(proj1 M)Read)
as(tag & key & keylen & total & ->).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st) in * end.
assert(It:FLOOKUP(locals parsed)(strlit "it")=
Some(panSem.RStruct[ValWord tag;ValWord key;ValWord keylen;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(return_four _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & C & _ & Val & _).
unfold resolved_reference in Val;injection Val as _ BP CN _.
assert(Pt:has_word parsed(strlit "p")input)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:has_word parsed(strlit "n")size)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,C;rewrite Pt in B;rewrite Nt in C;injection B as VB;injection C as VC;subst b c;injection BP as WP;injection CN as WN;subst ptr len;exact(conj Low High). }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(return_four _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
assert(Code:code parsed=guest_table)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DBCall.
destruct(returned_bind_state _ _ _ _ _ _ _ _ DBCall)
as(vs & body & db_ls & db_sh & ret & looked & final & Args & DbLook & DbRun & Tail & ->).
assert(DbP:has_word parsed(strlit "db")db)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Db).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbP,It in Args;injection Args as <-.
unfold lookup_code in DbLook;rewrite Code,reference_database_lookup in DbLook.
destruct(_ && _)%bool;[injection DbLook as <- <- <-|discriminate DbLook].
lazymatch type of DbRun with evaluate(_,?st)=_=>set(db_entry:=st) in * end.
destruct(witness_database_result_shape db_entry looked ret DbRun)as[Miss|(vp & vn & Hit)].
{ subst ret.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,?st)=_ =>
set(current:=st) in *;
assert(Guard:eval current g=Some(ValWord(n2w 1))) by
(unfold current;cbn[eval set_var set_locals locals witness_leaf_value];
rewrite FLOOKUP_UPDATE;reflexivity)
end.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Guard in Tail.
lazymatch type of Tail with context[evaluate(DecCall ?k ?sh ?f ?es ?body,?st)] =>
destruct(evaluate(DecCall k sh f es body,st))as[[out|]res]eqn:MissRun
end.
2:{ exfalso;eapply ends_path_sound;[|exact MissRun];reflexivity. }
injection Tail as CodeMiss Last;rewrite CodeMiss,Last in MissRun.
destruct(returned_bind_state _ _ _ _ _ _ _ _ MissRun)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
subst ret.
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st) in * end.
destruct(return_four _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B' & C' & _ & Val & _).
assert(R:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in B',C';rewrite R in B',C';injection B' as <-;injection C' as <-.
unfold resolved_reference in Val;injection Val as _ Pv Nv _;subst vp vn.
assert(Keep:framed s db_entry hp fp sp)by exact Post.
destruct(returned_witness_database_hit db_entry looked db key arr count lo hi ptr len
Code eq_refl eq_refl (Owned _ Keep) DbRun)as(_ & _ & _ & Span).
exact Span.
Qed.
End Qzc47.

Module Qzc48.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qzc14 Qzc15 Qzc03 Qz97 Qz8c Qz6c Qz5f Qz4b Qz162 Qz40a.

Open Scope N_scope.

Theorem rlp_frame_keeps_registered_database {F}(orig en:state 64 F)
(hp fp sp db arr:word 64)n lo hi:
heap_ptr_at orig hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
owned_witness_database orig db arr n lo hi ->
Qz97.framed orig en hp fp sp ->
owned_witness_database en db arr n lo hi.
Proof.
intros Hp Top Size Owner (_ & Order & Pointers & (Dom & Endian & Kept) & _).
destruct Order as(_ & Bound & Below & _).
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact(proj1 Pointers)|lia]).
apply(owned_witness_database_keeps orig en db arr n lo hi hp Owner Hp Floor Dom Endian).
- intros a Above Low;apply Kept;lia.
- apply(descriptor_rows_stay orig en arr hp n lo hi Size
(proj2(owned_witness_database_lookup orig db arr n lo hi Owner))).
intros a Above BelowHp;apply Kept;lia.
Qed.
End Qzc48.

Module Qzc49.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc3c Qzae Qz88 Qz61 Qzc35 Qzc39 Qz65 Qzc47 Qzc48 Qzc14 Qz5f Qz4b Qz162 Qz17 Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qzdb Qz29f Qz60 Qz3c Qz3d Qz50.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition slot_row_index:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition slot_row_address:=Op Add[loc "arr";slot_row_index].
Local Definition slot_size_address:=Op Add[loc "arr";slot_row_index;Const(n2w 8)].
Local Definition resolve_slot_args:=[loc "db";panLang.Load One slot_row_address;
panLang.Load One slot_size_address].
Local Definition resolve_slot_call:=DecCall(strlit "r")(Comb[One;One;One;One])
(strlit "_resolve_step")resolve_slot_args resolve_tail.

Local Lemma resolution_arm_shape:resolve_arm=
Dec(strlit "arr")One(panLang.Load One(increment top_key(n2w 24)))resolve_slot_call.
Proof. reflexivity. Qed.

Local Lemma slot_rows_eval {F}(s:state 64 F) arr j:
has_word s(strlit "arr")arr ->has_word s(strlit "slot")(n2w j) ->
eval s slot_row_address=Some(ValWord(slice_address arr(n2w j))) /\
eval s slot_size_address=Some(ValWord(slice_address arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold slot_row_address,slot_size_address,slot_row_index.
cbn [loc eval extra.OPT_MMAP];rewrite !A,!J;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\
Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem resolved_witness_slot_bounds {F}(s t:state 64 F)
(hp fp sp db originals record descriptors:word 64)n dcount j lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->w2n originals+16*n<=w2n hp ->
owned_witness_database s db originals n lo hi ->
record_descriptor_array s record descriptors dcount lo hi ->j<dcount ->
has_word s top_key record ->has_word s(strlit "slot")(n2w j) ->has_word s(strlit "db")db ->
evaluate(resolve_arm,s)=(None,t) ->
exists (en mid finish:state 64 F) value input size,
state_frame en=state_frame s /\has_word en(strlit "db")db /\
t=leave_local s (leave_local (set_var(strlit "arr")(ValWord descriptors)s)finish(strlit "r"))(strlit "arr") /\
lo<=w2n input /\w2n input+w2n size<=hi /\
has_word en(strlit "p")input /\has_word en(strlit "n")size /\
evaluate(function_body guestFn__resolve_step,en)=(Some(panSem.Return value),mid) /\
evaluate(resolve_tail,set_var(strlit "r")value
(set_locals(locals(set_var(strlit "arr")(ValWord descriptors)s))mid))=(None,finish) /\
(forall ptr len hash,value=resolved_reference ptr len hash ->lo<=w2n ptr /\w2n ptr+w2n len<=hi).
Proof.
intros M Arena Order Top OldSize Owner (Descriptor & Rows) Index TopLocal Slot Db Run.
rewrite resolution_arm_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->).
destruct(scalar_load_word _ _ _ Read)as(a & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ _ TopLocal) Read)as Cell.
rewrite Descriptor in Cell;injection Cell as <-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in *.
change(evaluate(resolve_slot_call,entry)=(None,u))in Body.
destruct(normal_bind _ _ _ _ _ _ _ Body)
as(args & pc & ls & rt & value & mid & finish & Args & Look & Call & Tail & ->).
assert(DbE:has_word entry(strlit "db")db)by(apply bind_other;[discriminate|exact Db]).
assert(SlotE:has_word entry(strlit "slot")(n2w j))by(apply bind_other;[discriminate|exact Slot]).
destruct(slot_rows_eval entry descriptors j (bind_same _ _ _)SlotE)as(A & B).
cbn [resolve_slot_args extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One slot_row_address))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One slot_size_address))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ X)as(input & ->).
destruct(scalar_load_word _ _ _ Y)as(size & ->).
injection Args as <-.
pose proof(read_cell_word _ _ _ _ A X)as PX.
pose proof(read_cell_word _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q & n0 & Old & Span).
destruct Old as(OldP & OldN).
change(memory s(slice_address descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(slice_address descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP guest_table(strlit "_resolve_step")=Some
([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st) in * end.
destruct Span as(L & _ & H).
exists callee,mid,finish,value,input,size.
do 3 (split;[reflexivity|]).
split;[exact L|split;[exact H|split;[reflexivity|split;[reflexivity|split;[exact Call|split;[exact Tail|]]]]]].
intros ptr len hash Eq;rewrite Eq in Call.
refine(returned_witness_reference_span callee mid hp fp sp db originals n lo hi input size ptr len hash
M Arena Order eq_refl eq_refl eq_refl L H _ Call).
intros en Framed.
apply(owned_witness_database_lookup en db originals n lo hi).
exact(rlp_frame_keeps_registered_database callee en hp fp sp db originals n lo hi
(proj1 Arena) Top OldSize Owner Framed).
Qed.
End Qzc49.

Module Qzc4a.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzc02 Qz3 Qz29f Qzc00.

Open Scope N_scope.

Local Definition lookup_miss:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition lookup_pointer:=panLang.Load One(RField 1(Var Local(strlit "r"))):exp 64.
Local Definition lookup_length:exp 64:=panLang.Load One(Op Add[RField 1(Var Local(strlit "r"));Const(n2w 8)]).
Local Definition lookup_hit:exp 64:=panLang.RStruct[Const(n2w 1);lookup_pointer;lookup_length].

Theorem witness_database_word_result {F}(s t:state 64 F) out:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=witness_leaf_value (n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=witness_leaf_value (n2w 1)p n.
Proof.
intro Run.
destruct(reaches_lexical_return (function_body guestFn_nodedb_lookup)s t out eq_refl Run)
as(e & entry & In & _ & Return).
change(List.In e[lookup_miss;lookup_hit])in In.
destruct In as[<-|[<-|[]]].
- left;injection Return as <-;reflexivity.
- right;unfold lookup_hit in Return;cbn [eval extra.OPT_MMAP]in Return.
destruct(eval entry lookup_pointer)as[a|]eqn:A in Return;[|discriminate Return].
destruct(eval entry lookup_length)as[b|]eqn:B in Return;[|discriminate Return].
destruct(scalar_load_word _ _ _ A)as(p & ->).
destruct(scalar_load_word _ _ _ B)as(n & ->).
exists p,n;injection Return as <-;reflexivity.
Qed.
End Qzc4a.

Module Qzc4b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc4a Qza1 Qza2 Qzc00 Qz49 Qz63 Qz3 Qz5 Qz1 Qz159 Qz1b Qz46 Qz195 Qz67 Qz43.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma loaded_row_result_words {F}(s t entry:state 64 F)answer:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return answer),t) ->
FLOOKUP(locals entry)(strlit "r")=Some answer ->
exists p n,eval entry(RField 1(loc "r"))=Some(ValWord p) /\
eval entry(RField 2(loc "r"))=Some(ValWord n).
Proof.
intros Run Binding.
destruct(witness_database_word_result s t answer Run)as[->|(p & n & ->)].
- exists(n2w 0),(n2w 0);cbn [eval loc];rewrite Binding;split;reflexivity.
- exists p,n;cbn [eval loc];rewrite Binding;split;reflexivity.
Qed.

Theorem resolved_reference_payload_words {F}(s t:state 64 F) input size (p n:panSem.v 64) hash:
code s=guest_table ->has_word s(strlit "p")input ->has_word s(strlit "n")size ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);p;n;ValWord hash])),t) ->
exists ptr len,p=ValWord ptr /\n=ValWord len.
Proof.
intros C P N Run.
unfold function_body in Run;cbn [guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(after_caught_rlp _ _ _ _ start u _ C Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st) in * end.
apply return_path_split in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(return_four _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Pt:has_word parsed(strlit "p")input)
by(unfold parsed,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:has_word parsed(strlit "n")size)
by(unfold parsed,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn [eval]in B,L;rewrite Pt in B;rewrite Nt in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists input,size;split;congruence. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(return_four _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Value & _).
discriminate Value. }
assert(Code:code parsed=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DbCall.
destruct(returned_bind_state _ _ _ _ _ _ _ _ DbCall)
as(vs & body & db_ls & db_sh & answer & looked & final & _ & DbLook & DbRun & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "nodedb_lookup")=Some
([(strlit "db",One);(strlit "hash",One)],(function_body guestFn_nodedb_lookup,Comb[One;One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in DbLook;rewrite Code,Fn in DbLook.
destruct(_ && _)%bool in DbLook;[injection DbLook as <- <- <-|discriminate DbLook].
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n0 & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _).
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st) in * end.
destruct(return_four _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some answer)
by(unfold current;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(loaded_row_result_words _ _ current answer DbRun Binding)as(ptr & len & R & W).
change(eval current(RField 1(loc "r"))=Some b)in B.
change(eval current(RField 2(loc "r"))=Some c)in L.
rewrite R in B;rewrite W in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists ptr,len;split;congruence.
Qed.
End Qzc4b.

Module Qzc4c.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc49 Qzc4b Qzc47 Qzc3f Qz36b Qza2 Qzae Qz88 Qzc3d Qzc3c Qzc14 Qzc15 Qzc03 Qz61 Qz5e Qz5c Qz5f Qz4b Qz162 Qz17 Qz39b Qzc01 Qz8d4 Qz89a Qzc34 Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz3c Qz50 Qz6c Qz8c Qz366 Qzc3e Qz3e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_frame_item(frame:witness_frame):N:=
match frame with ExtensionFrame=>1|BranchFrame i=>i end.

Definition witness_next_payload {F}(s:state 64 F) lo hi live descends :=
if descends:bool then exists p n,has_word s(strlit "cur_p")p /\has_word s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi
else exists child,has_word s(strlit "result")child /\live_child live child.

Theorem resolve_iteration_keeps_graph {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next /\
arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key top /\has_word t empty_mode(n2w(resolve_mode descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays (memory t) top(frame::rest) ks more /\
owned_witness_database t db originals n lo hi /\
witness_forest t next lo hi ks more /\witness_next_payload t lo hi more descends /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\(forall n0,live n0 ->ks n0=kinds n0) /\
has_word t(strlit "db")db /\(forall v,has_word s go_key v ->has_word t go_key v).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & _).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ _ Chain Ceiling Seat (or_intror(or_intror eq_refl)))].
destruct(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above & _);rewrite <-Mem;apply High;exact Above. }
assert(Incoming:witness_forest callee hp lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct Incoming as(Blocks & Graph & Values).
assert(Outcome:exists ks more descends,witness_forest mid next lo hi ks more /\
(forall n0,live n0 ->more n0 /\ks n0=kinds n0) /\witness_nodes_added_above(w2n hp)live more /\
has_word finish top_key top /\has_word finish empty_mode(n2w(resolve_mode descends)) /\
witness_next_payload finish lo hi more descends /\
globals finish=globals mid /\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in Call,R.
destruct(resolved_child_has_witness_graph callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values Call)
as(end_heap & ks & more & Ptr & _ & NewBlocks & NewGraph & NewValues & Live & Monotone & Growth).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as <-.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & Child & Global & Ch & _).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
destruct(Bounds ptr len hash Result)as(L & H).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & (CurP & CurN) & Global & Ch & _).
exists kinds,live,true;split.
+ split.
* destruct Blocks as(Fit & Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
* exact(conj(preserve_older_witness_graph _ _ hp _ _ Blocks Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Blocks Values Old)).
+ split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks & more & descends & (LayoutMid & GraphMid & ValuesMid) &
Extends & NewAbove & FinalTop & Md & Payload & Global & Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
assert(NextT:arena_pointers t next fp sp).
{ rewrite Exit;change(arena_pointers finish next fp sp);unfold arena_pointers;rewrite Global;exact Next. }
assert(Owned:owned_witness_database t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
refine(owned_witness_database_keeps s t db originals n lo hi hp Db (proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(descriptor_rows_stay s t originals hp n lo hi DbSize
(proj2(owned_witness_database_lookup s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove (fun j J=>proj2(Extends j J)) KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(witness_forest finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(preserve_older_witness_graph _ _ next _ _ LayoutMid GraphMid KeepNew)
(preserve_older_witness_values _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold has_word;rewrite(Qz3e.framed_sound (strlit "db") resolve_arm eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ intros v V;unfold has_word;rewrite(Qz3e.framed_sound go_key resolve_arm eq_refl s t None Run Logic.I);exact V. }
destruct descends.
+ destruct Payload as(p & n0 & CurP & CurN & L & H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+ destruct Payload as(child & Returned & Live);exists child;split.
* apply Final;[discriminate|discriminate|exact Returned].
* exact Live.
Qed.
End Qzc4c.

Module Qzc4d.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc01 Qz39b Qzb33 Qz8d4 Qz46 Qz40c.

Open Scope N_scope.

Local Lemma separated_witness_words limit kinds live (a b:word 64) i j:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live a ->live b ->i+8<=trie_block_bytes(kinds a) ->j+8<=trie_block_bytes(kinds b) ->
(a<>b \/i<>j) ->(a+n2w i)%w<>(b+n2w j)%w.
Proof.
intros (Fit & SeparatedRanges) Limit A B FitsA FitsB Different Eq.
apply(f_equal w2n)in Eq.
pose proof(Fit a A)as Ba;pose proof(Fit b B)as Bb.
rewrite !frame_slot_offset in Eq by lia.
destruct(decide(a=b))as[->|Ne];[destruct Different;[contradiction|lia]|].
destruct(SeparatedRanges a b A B Ne);lia.
Qed.

Local Lemma structural_observation_offset kinds live addr:
structural_cell kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=trie_block_bytes(kinds node) /\
(off=0 \/ (kinds node=extension_block /\off=48) \/
(kinds node=branch_block /\exists i,i<16 /\off=32+i*8)).
Proof.
intros(node & In & At);destruct At as[->|At].
- exists node,0;split;[exact In|split;[rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[destruct(kinds node);cbn [trie_block_bytes];lia|left;reflexivity].
- destruct(kinds node)eqn:Kind;try contradiction.
+ exists node,48;split;[exact In|split;[exact At|split;[rewrite Kind;cbn [trie_block_bytes];lia|]]].
right;left;split;[exact Kind|reflexivity].
+ destruct At as(i & Lt & ->).
exists node,(32+i*8);split;[exact In|split;[reflexivity|split;[rewrite Kind;cbn [trie_block_bytes];lia|]]].
right;right;split;[exact Kind|exists i;auto].
Qed.

Local Lemma value_observation_offset kinds live addr:
trie_value_cells kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=trie_block_bytes(kinds node) /\48<=off.
Proof.
intros(node & start & In & Point & Seat).
destruct(kinds node)eqn:Kind;cbn [trie_value_offset]in Point;try discriminate Point;
injection Point as <-;destruct Seat as[->| ->].
all:do 2 eexists;split;[exact In|split;[reflexivity|rewrite Kind;cbn [trie_block_bytes];lia]].
Qed.

Lemma structural_observation_avoids_metadata limit kinds live (node addr:word 64) off:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=trie_block_bytes(kinds node) ->
(off=8 \/off=16 \/off=24 \/off=160 \/off=168) ->
structural_cell kinds live addr ->addr<>(node+n2w off)%w.
Proof.
intros Layout Limit Live Offset Metadata Observe.
destruct(structural_observation_offset kinds live _ Observe)as(old & i & In & -> & Room & Role).
apply(separated_witness_words limit kinds live old node i off Layout Limit In Live Room Offset).
right;intros ->;destruct Role as[Zero|[(_ & Ext)|(K & j & J & Eq)]];
destruct Metadata as[->|[->|[->|[->| ->]]]];lia.
Qed.

Theorem witness_metadata_preserves_graph (before after:word_heap) limit kinds live
(node:word 64) off lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=trie_block_bytes(kinds node) ->(off=8 \/off=16 \/off=24) ->
holds(trie_graph_assertion kinds live)before ->holds(witness_value_slices lo hi kinds live)before ->
(forall a,a<>(node+n2w off)%w ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros Layout Limit Live Offset Meta Graph Values Keep;split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
eapply structural_observation_avoids_metadata;[exact Layout|exact Limit|exact Live|exact Offset| |exact Read].
destruct Meta as[->|[->| ->]];auto 8.
- apply(holds_local _ before after);[|exact Values].
intros a Observe;apply Keep.
destruct(value_observation_offset _ _ _ Observe)as(old & i & In & -> & Room & Lower).
apply(separated_witness_words limit kinds live old node i off Layout Limit In Live Room Offset).
right;destruct Meta as[->|[->| ->]];lia.
Qed.

Theorem witness_branch_writes_value (before after:word_heap) limit kinds live
(branch:word 64) lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live branch ->kinds branch=branch_block ->
holds(trie_graph_assertion kinds live)before ->holds(witness_value_slices lo hi kinds live)before ->
trie_witness_span lo hi 160
(theWord(after(branch+n2w 160)%w))(theWord(after(branch+n2w 168)%w)) ->
(forall a,w2n a+8<=limit ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros Layout Limit Live Kind Graph Values Span Keep.
assert(A:160+8<=trie_block_bytes(kinds branch))by(rewrite Kind;cbn [trie_block_bytes];lia).
assert(B:168+8<=trie_block_bytes(kinds branch))by(rewrite Kind;cbn [trie_block_bytes];lia).
assert(Below:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
w2n(node+n2w off)%w+8<=limit).
{ intros node off In Room;pose proof(proj1 Layout node In)as Extent.
rewrite frame_slot_offset by lia;lia. }
split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
+ destruct(structural_observation_offset kinds live a Read)as(node & off & In & -> & Room & _).
exact(Below node off In Room).
+ exact(structural_observation_avoids_metadata limit kinds live branch a 160
Layout Limit Live A (or_intror(or_intror(or_intror(or_introl eq_refl))))Read).
+ exact(structural_observation_avoids_metadata limit kinds live branch a 168
Layout Limit Live B (or_intror(or_intror(or_intror(or_intror eq_refl))))Read).
- intros node off In Value;change(trie_witness_span lo hi off
(theWord(after(node+n2w off)%w))(theWord(after(node+n2w(off+8))%w))).
destruct(decide(node=branch))as[->|Ne].
+ rewrite Kind in Value;injection Value as <-.
exact Span.
+ assert(Fits:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node)eqn:NodeKind;cbn [trie_value_offset]in Value;try discriminate Value;
injection Value as <-;cbn [trie_block_bytes];lia. }
assert(Old:forall i,i+8<=trie_block_bytes(kinds node) ->after(node+n2w i)%w=before(node+n2w i)%w).
{ intros i Room;apply Keep;[exact(Below node i In Room)| |].
- exact(separated_witness_words _ _ _ _ _ _ _ Layout Limit In Live Room A (or_introl Ne)).
- exact(separated_witness_words _ _ _ _ _ _ _ Layout Limit In Live Room B (or_introl Ne)). }
rewrite !Old by lia;exact(Values node off In Value).
Qed.
End Qzc4d.

Module Qzc4e.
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
Import Qz9f Qz5c Qz1 Qz46 Qz4c Qz4d Qz3 Qz8d4 Qz89a Qzc4d Qzc01 Qz39b Qzc3f.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition nonzero_word(k:mlstring):exp 64:=
Cmp NotEqual(Const(n2w 0))(Cmp NotEqual(Var Local k)(Const(n2w 0))).

Local Lemma write_hash_shape:
write_hash=If(Op And[nonzero_word(strlit "hash");nonzero_word(strlit "result")])
(Store(increment (strlit "result")(n2w 24))(Var Local(strlit "hash"))) Skip.
Proof. reflexivity. Qed.

Theorem returning_witness_hash_footprint {F}(s t:state 64 F) result:
has_word s(strlit "result")result ->evaluate(write_hash,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\
((result<>n2w 0 /\forall a,a<>(result+n2w 24)%w ->memory t a=memory s a) \/
memory t=memory s).
Proof.
intros R Run;rewrite write_hash_shape,evaluate_eqn in Run.
cbn [evaluate_body nonzero_word eval extra.OPT_MMAP]in Run;rewrite R in Run.
destruct(FLOOKUP(locals s)(strlit "hash"))as[[[hash]| | ]|]eqn:H;try discriminate Run.
cbn [ValWord option.OPTION_BIND word_cmp]in Run.
destruct(bool_decide(hash=n2w 0))eqn:HashZero;
destruct(bool_decide(result=n2w 0))eqn:ResultZero;cbn [negb]in Run.
all:assert(A:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
all:assert(B:bool_decide((n2w 0:word 64)=n2w 1)=false)by reflexivity.
all:rewrite ?A,?B in Run.
all:cbn [negb andb list.EVERY List.map option_map ValWord wordLang.word_op]in Run.
all:lazymatch type of Run with context[list.FOLDR word_and ?seed ?values] =>
let result := eval vm_compute in (w2n(list.FOLDR word_and seed values)) in
replace (list.FOLDR word_and seed values) with (n2w result:word 64) in Run
by(apply(proj1(w2n_11 _ _));vm_compute;reflexivity)
end.
all:cbn [andb ValWord]in Run.
all:assert(C:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
all:rewrite ?A,?C in Run;cbn [negb]in Run.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- assert(Ne:result<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(stored_word s t (increment(strlit "result")(n2w 24)) (Var Local(strlit "hash"))
_ hash (increment_eval s _ _ (n2w 24)R) H Run)
as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
exact(conj G(conj L(or_introl(conj Ne Other)))).
Qed.

Theorem witness_resume_hash_keeps_forest {F}(s t:state 64 F) (hp result:word 64) lo hi kinds live:
witness_forest s hp lo hi kinds live ->
live_child live result ->has_word s(strlit "result")result ->
evaluate(write_hash,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
globals t=globals s /\locals t=locals s /\
(forall a,memory t a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w).
Proof.
intros (Layout & Graph & Values) Child R Run.
destruct(returning_witness_hash_footprint s t result R Run)as(G & L & Writes).
destruct Writes as[(Nonzero & Keep)|Mem].
- assert(Live:live result)by(destruct Child as[Z|In];[contradiction|exact In]).
assert(Room:24+8<=trie_block_bytes(kinds result))by(destruct(kinds result);cbn[trie_block_bytes];lia).
split.
+ split;[exact Layout|].
exact(witness_metadata_preserves_graph (memory s)(memory t)(w2n hp)kinds live
result 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live Room
(or_intror(or_intror eq_refl))Graph Values Keep).
+ split;[exact G|split;[exact L|]].
intros a Change;exists result;split;[exact Live|].
destruct(decide(a=(result+n2w 24)%w))as[Eq|Other];[exact Eq|].
exfalso;exact(Change(Keep a Other)).
- split;[unfold witness_forest;rewrite Mem;exact(conj Layout(conj Graph Values))|].
split;[exact G|split;[exact L|intros a Change;rewrite Mem in Change;contradiction]].
Qed.
End Qzc4e.

Module Qzc4f.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qzc3e Qzc3d Qzc3c Qz65 Qz46 Qz5e Qz8d4 Qz89a Qzaf Qz39b.

Open Scope N_scope.

Definition witness_node_destination kinds live (addr:word 64):Prop:=
exists node off,live node /\off+8<=trie_block_bytes(kinds node) /\addr=(node+n2w off)%w.

Theorem descriptor_array_avoids_witness_writes {F}(s t:state 64 F) arr count (hp:word 64) lo hi kinds live:
bounded_descriptors s arr count lo hi ->
w2n arr+16*count<=w2n hp ->trie_blocks(w2n hp)live kinds ->
witness_range_separated(w2n arr)(w2n arr+16*count)kinds live ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a) ->
bounded_descriptors t arr count lo hi.
Proof.
intros Rows Extent Layout Disjoint Writes.
assert(Keep:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*count ->memory t a=memory s a).
{ intros a Low High;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Room & Eq).
exact(False_rect _(witness_node_word_avoids_range _ _ _ _ _ node a off Layout
ltac:(pose proof(w2n_lt hp);lia)In Room Disjoint Low High Eq)). }
intros i I;destruct(Rows i I)as(ptr & len & Data & Span);exists ptr,len;split;[|exact Span].
assert(Start:w2n(slice_address arr(n2w i))=w2n arr+16*i).
{ rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Length:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+16*i+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Data as(P & L);unfold descriptor;split.
- rewrite Keep;[exact P|rewrite Start;lia|rewrite Start;lia].
- rewrite Keep;[exact L|rewrite Length;lia|rewrite Length;lia].
Qed.

Theorem active_records_avoid_witness_writes {F}(s t:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
trie_blocks(w2n hp)live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t hp lo hi kinds live top frames /\
separated_record_arrays (memory t) top frames kinds live.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active SeparatedRanges Layout Writes Keep;
[exact(conj Logic.I Logic.I)|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
destruct SeparatedRanges as(other & earlier & Ptr & L & Range & Ranges).
rewrite Pointer in Ptr;injection Ptr as Eq;subst other.
rewrite Link in L;injection L as Eq;subst earlier.
destruct(IH prev Tail Ranges Layout Writes)as(Remaining & RemainingRanges).
{ intros a Cell;apply Keep;right;right;right;exists prev;exact(conj Link Cell). }
assert(Arr:memory t(top+n2w 24)%w=panSem.Word arr).
{ rewrite Keep;[exact Pointer|right;right;left;reflexivity]. }
assert(Older:memory t top=panSem.Word prev).
{ rewrite Keep;[exact Link|now left]. }
split.
- exists arr,prev;split;[exact Extent|split].
+ split;[exact Arr|].
exact(descriptor_array_avoids_witness_writes s t arr (witness_record_rows frame) hp lo hi
kinds live Rows Extent Layout Range Writes).
+ split;[|exact(conj Older Remaining)].
destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact In|split;[exact Kind|]].
rewrite Keep;[exact Field|right;left;reflexivity].
- exists arr,prev;exact(conj Arr(conj Older(conj Range RemainingRanges))).
Qed.

Theorem active_records_have_branch_owners {F}(s:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
trie_blocks(w2n hp)live kinds ->
branch_owners(memory s)top frames(w2n hp).
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Layout;[exact Logic.I|].
destruct Active as(arr & prev & _ & _ & Branch & Link & Tail).
split.
- destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact Field|].
pose proof(proj1 Layout node In)as Bound;rewrite Kind in Bound;exact Bound.
- exists prev;exact(conj Link(IH prev Tail Layout)).
Qed.

Lemma live_child_header_bound kinds live (hp child:word 64):
32<=w2n hp ->trie_blocks(w2n hp)live kinds ->live_child live child ->
w2n child+32<=w2n hp.
Proof.
intros Min (Fit & _) [->|In];[exact Min|].
specialize(Fit child In);destruct(kinds child);cbn[trie_block_bytes]in Fit;lia.
Qed.
End Qzc4f.

Module Qzc50.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import Qzc14 Qzc03 Qzc15 Qzc3e Qz162 Qz40a Qz8d4 Qz89a Qzc12 Qzc13.

Open Scope N_scope.

Definition protected_witness_database {F}(s:state 64 F) tab arr n lo hi (end_db:word 64):Prop:=
exists keys nodes order cap,
database_index_owned s tab keys nodes order cap n (database_row_address arr n) /\
2*n<=cap /\w2n order+(cap+1)*8<=w2n end_db /\
w2n arr+16*n<=w2n end_db /\bounded_witness_rows s arr n lo hi.

Theorem protect_existing_witness_database {F}(s:state 64 F) tab arr n lo hi end_db:
owned_witness_database s tab arr n lo hi ->heap_ptr_at s end_db ->
w2n arr+16*n<=w2n end_db ->protected_witness_database s tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & (hp & Ptr & Fit) & Rows) End Room.
unfold heap_ptr_at in End;rewrite End in Ptr;injection Ptr as Same;subst hp.
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj(proj1 Fit)(conj Room Rows)))).
Qed.

Theorem protected_witness_database_owned {F}(s:state 64 F) tab arr n lo hi end_db:
protected_witness_database s tab arr n lo hi end_db ->
allocated_through(w2n end_db)(globals s) ->owned_witness_database s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & Count & Fit & _ & Rows)(hp & Ptr & Span).
exists keys,nodes,order,cap;split;[exact Index|split;[exact Count|split;[|exact Rows]]].
exists hp;split;[exact Ptr|lia].
Qed.

Theorem protected_witness_database_keeps {F}(s t:state 64 F) tab arr n lo hi end_db:
protected_witness_database s tab arr n lo hi end_db ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n end_db ->memory t a=memory s a) ->
protected_witness_database t tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & Extent & Size & Rows) Dom Endian Keep.
exists keys,nodes,order,cap;split.
- exact(database_owned_interval_frame s t tab keys nodes order cap n _ end_db
Index Extent Count Dom Endian (fun a _ Fit=>Keep a Fit)).
- split;[exact Count|split;[exact Extent|split;[exact Size|]]].
exact(descriptor_rows_stay s t arr end_db n lo hi Size Rows(fun a _ Fit=>Keep a Fit)).
Qed.

Theorem witness_database_survives_node_writes {F}(s t:state 64 F) tab arr n lo hi end_db
limit kinds live:
protected_witness_database s tab arr n lo hi end_db ->
trie_blocks limit live kinds ->limit<=dimword 64 ->
witness_range_separated 0 (w2n end_db) kinds live ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->
exists node off,live node /\off+8<=trie_block_bytes(kinds node) /\a=(node+n2w off)%w) ->
protected_witness_database t tab arr n lo hi end_db.
Proof.
intros Db Layout Limit Sep Dom Endian Writes.
apply(protected_witness_database_keeps s t tab arr n lo hi end_db Db Dom Endian).
intros a Fits;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a Changed)as(node & off & Live & Room & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db) limit kinds live
node a off Layout Limit Live Room Sep ltac:(lia) Fits Eq)).
Qed.
End Qzc50.

Module Qzc51.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz9f Qza0 Qz9a Qzc4e Qzc4f Qzc50 Qzc3e Qzc3d Qz5e Qz5c Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz3c Qz159 Qz1b Qz1 Qz17.

Open Scope N_scope.
Local Opaque evaluate.

Definition selected_resume frame:prog 64:=
match frame with ExtensionFrame=>resume_extension|BranchFrame _=>resume_branch end.

Local Definition resume_dispatch:prog 64:=
match resume_nonempty with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If (Cmp asm.Equal (panLang.Load One(increment top_key(n2w 8))) (Const(n2w 1)))
resume_extension resume_branch.
Proof. reflexivity. Qed.

Theorem witness_resume_hash_entry {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
evaluate(snd witness_loop,s)=(None,t) ->
exists entry last,
evaluate(selected_resume frame,entry)=(None,last) /\t=leave_local s last(strlit "hash") /\
mapped entry /\arena_pointers entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
witness_forest entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays (memory entry) top(frame::rest) kinds live /\
protected_witness_database entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var (strlit "hash")hash s)in Body.
destruct(seq_done _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->has_word s key w ->has_word start key w).
{ intros key w Ne W;unfold start;apply bind_other;[congruence|exact W]. }
destruct(witness_resume_hash_keeps_forest start entry hp child lo hi kinds live Forest Live
(S (strlit "result")child ltac:(discriminate)Child) Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(live_child_header_bound kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(hash_store_effect start entry child sp
(S (strlit "result")child ltac:(discriminate)Child) HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
{ intros key w Ne W;unfold has_word;rewrite L;exact(S key w Ne W). }
assert(T:has_word entry top_key top)by exact(Locs top_key top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a (Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->witness_node_destination kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(active_records_avoid_witness_writes s entry hp lo hi kinds live top(frame::rest)
Records Separated (proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:protected_witness_database entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(witness_database_survives_node_writes s entry db arr n lo hi end_db
(w2n hp)kinds live Db (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia) Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(selected_resume frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply extension_kind_dispatch|eapply branch_kind_dispatch];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(mapped_preserved _ _ _ _ Store M)|split;[unfold arena_pointers;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb Locs))))).
Qed.
End Qzc51.

Module Qzc52.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qz99 Qzc4d Qz98 Qz3a Qz61 Qzc3f Qz46 Qz7f Qz60 Qz8d4 Qz89a Qzc01 Qz39b Qz1 Qz1b.

Open Scope N_scope.
Local Opaque evaluate.

Theorem finish_witness_fields_keep_forest {F}(s t:state 64 F) key (hp node top:word 64) lo hi kinds live:
has_word s key node ->has_word s top_key top ->live node ->
witness_forest s hp lo hi kinds live ->
evaluate(finish_node_fields key,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\globals t=globals s /\
(forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Top Live (Layout & Graph & Values) Run.
unfold finish_node_fields in Run.
destruct(seq_done _ _ _ _ Run)as(u & PutPtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & PutLen & Tail).
destruct(copy_frame_field_effect key 8 48 s u node top Node Top PutPtr)
as(Lu & Gu & _ & KeepU).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact Node).
assert(Tu:has_word u top_key top)by(unfold has_word;rewrite Lu;exact Top).
destruct(copy_frame_field_effect key 16 56 u v node top Nu Tu PutLen)
as(_ & Gv & _ & KeepV).
assert(Fit:forall off,off<=24 ->off+8<=trie_block_bytes(kinds node)).
{ intros off H;destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(witness_metadata_preserves_graph (memory s)(memory u)(w2n hp)kinds live
node 8 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live (Fit 8 ltac:(lia))
(or_introl eq_refl)Graph Values KeepU)as(GraphU & ValuesU).
destruct(witness_metadata_preserves_graph (memory u)(memory v)(w2n hp)kinds live
node 16 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live (Fit 16 ltac:(lia))
(or_intror(or_introl eq_refl))GraphU ValuesU KeepV)as(GraphV & ValuesV).
unfold finish_witness_node,restore_slot in Tail.
destruct(seq_done _ _ _ _ Tail)as(last & SetTop & SetResult).
destruct(assignment_state _ _ _ _ SetTop)as(next & _ & ->).
destruct(assignment_state _ _ _ _ SetResult)as(result & _ & ->).
split;[exact(conj Layout(conj GraphV ValuesV))|].
split;[change(globals v=globals s);congruence|].
intros a Ptr Len;change(memory v a=memory s a).
rewrite KeepV,KeepU;[reflexivity|exact Ptr|exact Len].
Qed.
End Qzc52.

Module Qzc53.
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
Import Qza0 Qz5e Qz61 Qz5f Qz4b Qzc3f Qzc52 Qz99 Qz9b Qz63 Qz46 Qz8d0 Qz3 Qz1 Qz17 Qz8d4 Qz89a Qz8db Qzc01 Qz39b Qz40c Qz1b Qz3c Qz159 Qzdb Qz162 Qz366 Qz5 Qz29f.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem fresh_extension_witness_forest {F}(s t:state 64 F) hp fp sp nib len child ret lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "child")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
fresh_node s t hp 56 ret /\witness_forest t (heap_next hp(n2w 56)) lo hi ks more.
Proof.
intros M Arena Order Nib Len Child Valid (Blocks & Graph & Values) Run ks more.
assert(Args:scalar_bindings(List.map strlit["nib";"nlen";"child"])s)
by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret (proj1 M)(proj1 Arena)(proj1(proj2 Order))Args Run)as Fresh.
destruct(extension_publishes_child s t hp nib len child ret (proj1 M)(proj1 Arena)Nib Len Child Run)
as(Tag & Link).
split;[exact Fresh|].
destruct Fresh as(_ & Extent & _ & _ & Outside).
assert(Edge:stored_edges more extension_block(memory t)hp).
{ cbn [stored_edges];rewrite Link;destruct Valid as[->|In];[left;reflexivity|right;left;exact In]. }
assert(Old:old_heap_words s t hp).
{ intros a Fit;apply Outside;left;lia. }
exact(publish_witness_graph_node (memory s)(memory t)hp(w2n(heap_next hp(n2w 56)))lo hi
kinds live extension_block Blocks Extent Graph Values
Old Tag Edge
(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.

Theorem witness_extension_resume_keeps_forest {F}(s t:state 64 F) hp fp sp top child lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_extension,s)=(None,t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
witness_forest t (heap_next hp(n2w 56)) lo hi ks more /\
old_heap_words s t hp.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(scalar_load_word _ _ _ P)as(nib & ->).
destruct(scalar_load_word _ _ _ Q)as(len & ->).
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & _ & _ & Keep) & Allocated).
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi ks more Ex T (or_intror eq_refl) Allocated Finish)as(End & _ & Bound).
split;[exact End|].
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite frame_slot_offset in Older by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a (or_introl OldAddr)).
Qed.
End Qzc53.

Module Qzc54.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc53 Qza0 Qzb4 Qzc4f Qzc3e Qzc50 Qzc3d Qzc3c Qz5e Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz46 Qz17 Qz40c Qz1 Qz63 Qz49.

Open Scope N_scope.

Theorem returning_witness_extension_state {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays (memory s) top(ExtensionFrame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w 0) /\
has_word t(strlit "result")hp /\
witness_chain(memory t)(w2n sp)scratchEnd parent rest /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent rest /\
separated_record_arrays(memory t)parent rest ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Run next ks more.
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(witness_extension_resume_keeps_forest s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept).
destruct(extension_resume_pops s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent & P & Result & Md & Ptr & Ord & Grow & Ch & _).
destruct Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved & Above).
assert(Same:parent=saved).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d & prev & _ & _ & _ & Link' & Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_ & prev & _ & Link' & _ & Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(NewNodes:witness_nodes_added_above(w2n hp)live more).
{ intros node [In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch parent rest (memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(preserve_active_witness_records s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+ exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+ split;[exact Database|].
exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds).
Qed.
End Qzc54.

Module Qzc55.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz9b Qzc01 Qz7f Qz4c Qz4d Qz1 Qz51 Qz3 Qz5 Qz1b.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition branch_payload_store off field:prog 64:=
Store(increment branch_node_key(n2w off))(RField field(Var Local branch_value_key)).
Definition branch_payload_occupancy:prog 64:=
match last_value_updates with If _ (Seq _ (Seq _ p)) _=>p|_=>Skip end.
Local Example branch_payload_program:
last_value_updates=If(Cmp Equal(RField 0(Var Local branch_value_key))(Const(n2w 0)))
(Seq(branch_payload_store 160 1)(Seq(branch_payload_store 168 2)branch_payload_occupancy))
Skip.
Proof. reflexivity. Qed.
Local Example branch_occupancy_read_only:read_only(fun _=>false)branch_payload_occupancy=true.
Proof. reflexivity. Qed.

Theorem last_branch_value_cells {F}(s t:state 64 F) br tag ptr len total:
code s=guest_table ->
bv_bindings s br ptr len (ValWord tag)(ValWord total) ->
evaluate(last_value_updates,s)=(None,t) ->
(forall a,a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory t a=memory s a) /\
((tag=n2w 0 /\memory t(br+n2w 160)%w=panSem.Word ptr /\
memory t(br+n2w 168)%w=panSem.Word len) \/
(tag<>n2w 0 /\memory t=memory s)).
Proof.
intros C (Node & Fields) Run.
assert(G:eval s(Cmp Equal(RField 0(Var Local branch_value_key))(Const(n2w 0)))=
Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Fields;reflexivity. }
rewrite branch_payload_program,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(bool_decide(tag=n2w 0))eqn:Kind;cbn[ValWord]in Run.
- apply bool_decide_spec in Kind.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
destruct(seq_done _ _ _ _ Run)as(u & WritePtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & WriteLen & Finish).
assert(Ptr:eval s(RField 1(Var Local branch_value_key))=Some(ValWord ptr))by(cbn[eval];now rewrite Fields).
destruct(stored_word s u _ _ _ _ (increment_eval s _ _ (n2w 160)Node) Ptr WritePtr)as(_ & Cell & KeepPtr).
destruct(store_keeps_bindings _ _ _ _ WritePtr)as(L & _).
assert(N:has_word u branch_node_key br)by(unfold has_word;now rewrite L).
assert(Sz:eval u(RField 2(Var Local branch_value_key))=Some(ValWord len))by(cbn[eval];now rewrite L,Fields).
destruct(stored_word u v _ _ _ _ (increment_eval u _ _ (n2w 168)N) Sz WriteLen)as(_ & Size & Other).
assert(Cv:code v=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ WriteLen)
(eq_trans(evaluate_code_invariant _ _ _ _ WritePtr)C)). }
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad)
branch_payload_occupancy branch_occupancy_read_only v t None Cv Finish)as Frame.
pose proof(f_equal fst Frame:memory t=memory v)as Mem.
split.
+ intros a P L';rewrite Mem,Other,KeepPtr;assumption || reflexivity.
+ left;split;[exact Kind|split;[rewrite Mem,Other;[exact Cell|]|now rewrite Mem]].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
rewrite evaluate_eqn in Run;injection Run as <-.
split;[intros;reflexivity|].
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|reflexivity].
Qed.

Import extra.
Import Qz89 Qzc35 Qz65 Qz97 Qz5f Qz6c Qz3c Qz17 Qz46.

Definition branch_value_scope:prog 64:=
match advance_branch with Seq _ (If _ _ (Dec _ _ _ p))=>p|_=>Skip end.
Definition branch_payload_finish:prog 64:=
match last_branch_tail with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.
Local Example branch_value_scope_shape:
branch_value_scope=DecCall branch_value_key(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr2")16)last_branch_tail.
Proof. reflexivity. Qed.
Local Example branch_value_tail_shape:
last_branch_tail=Dec occupancy_key One
(panLang.Load One(increment (strlit "top")(n2w 40)))
(Seq last_value_updates branch_payload_finish).
Proof. reflexivity. Qed.

Theorem decoded_witness_branch_value {F}(s t:state 64 F) hp fp sp arr br lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key br ->w2n br+176<=w2n fp ->
trie_witness_span lo hi 160
(theWord(memory s(br+n2w 160)%w))(theWord(memory s(br+n2w 168)%w)) ->
evaluate(branch_value_scope,s)=(None,t) ->
exists (written last:state 64 F),
trie_witness_span lo hi 160
(theWord(memory written(br+n2w 160)%w))(theWord(memory written(br+n2w 168)%w)) /\
has_word written branch_node_key br /\code written=guest_table /\
evaluate(branch_payload_finish,written)=(None,last) /\memory t=memory last /\
(forall key word,key<>branch_value_key ->key<>occupancy_key ->
has_word last key word ->has_word t key word) /\
(forall key word,key<>branch_value_key ->key<>occupancy_key ->
has_word s key word ->has_word written key word) /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->
a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory written a=memory s a).
Proof.
intros Map Arena Ord Arr Rows Limit Node Before InitialSpan Run.
rewrite branch_value_scope_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & end_ & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr2") arr 16 17 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qz97.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & _ & _ & (_ & _ & Keep) & KeptAbove).
rewrite branch_value_tail_shape in Tail.
destruct(normal_decl _ _ _ _ _ _ Tail)as(occ & last & _ & R & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(to_write:=st)in * end.
destruct(seq_done _ _ _ _ R)as(written & Write & Finish).
assert(B:has_word to_write branch_node_key br)
by(unfold to_write,has_word,branch_node_key,branch_value_key,occupancy_key;
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Fields:bv_bindings to_write br ptr len (ValWord tag)(ValWord total)).
{ split;[exact B|unfold to_write,branch_value_key,occupancy_key;cbn[set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity]. }
assert(C:code to_write=guest_table)by exact(proj1 Mapped).
pose proof(value_prefix_sound _ guest_last_value_updates to_write written br ptr len
(ValWord tag)(ValWord total) ltac:(pose proof(w2n_lt fp);lia) Fields Write)as Preserved.
pose proof(proj1(value_bindings_preserved _ _ _ _ _ _ _ Preserved Fields))as Ws.
assert(Cw:code written=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Write)C).
destruct(last_branch_value_cells to_write written br tag ptr len total C Fields Write)
as(Frame & Choice).
exists written,last;split.
- destruct Choice as[(_ & P & N)|(_ & Mem)];[rewrite P,N;right;exact(conj Lo Hi)|].
rewrite Mem;change(trie_witness_span lo hi 160
(theWord(memory parsed(br+n2w 160)%w))(theWord(memory parsed(br+n2w 168)%w))).
rewrite !Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia).
exact InitialSpan.
- split;[exact Ws|split;[exact Cw|split;[exact Finish|split;[reflexivity|]]]].
split.
+ intros key w NotValue NotOcc W.
apply leave_word;[congruence|apply leave_word;[congruence|exact W]].
+ split.
* intros key w NotValue NotOcc W;unfold has_word.
destruct Preserved as[L _ _];rewrite L by exact NotOcc.
unfold to_write;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[congruence|].
destruct(decide _)as[E|_];[congruence|exact W].
* intros a [Below|Above] P' N';rewrite Frame by assumption;
[exact(Keep a Below)|exact(KeptAbove a Above)].
Qed.

Import Ast.
Import Qz65c Qz2f4 Qz2b8 Qz2b7 Qz7e Qz19d Qz29f.
End Qzc55.

Module Qzc56.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzc55 Qz9b Qzc52 Qz99 Qzc4d Qzc3f Qz46 Qz3 Qzb4 Qz1 Qz1b Qz61 Qz5f Qz4b Qz17 Qz65 Qz8d4 Qz89a Qzc01 Qz39b.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma branch_fields_suffix:
exists guard,branch_payload_finish=
Seq(If guard (Call (Some(None,None))(strlit "mpt_fail")[Const(n2w 9)]) Skip)
(finish_node_fields branch_node_key).
Proof. eexists;reflexivity. Qed.

Theorem last_witness_branch_keeps_forest {F}(s t:state 64 F) hp fp sp arr branch top lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key branch ->has_word s top_key top ->
live branch ->kinds branch=branch_block ->
witness_forest s hp lo hi kinds live ->
evaluate(branch_value_scope,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->has_word t top_key prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind (Layout & Graph & Values) Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_ & Low & High & _);change(w2n heap_limit)with scratchStart in Low;lia. }
assert(Span:trie_witness_span lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(decoded_witness_branch_value s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia) Span Run)
as(written & last & Value & Node & Code & Finish & Mem & Leave & Locals & Keep).
assert(New:witness_forest written hp lo hi kinds live).
{ split;[exact Layout|].
refine(witness_branch_writes_value(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard & Suffix);rewrite Suffix in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Valid & End).
pose proof(mpt_fail_guard _ _ written u Code Valid)as ->.
assert(T:has_word written top_key top)by exact(Locals top_key top ltac:(discriminate) ltac:(discriminate) Top).
destruct(finish_witness_fields_keep_forest written last branch_node_key hp branch top lo hi
kinds live Node T Live New End)as(Forest & _ & Fields).
split;[unfold witness_forest;rewrite Mem;exact Forest|].
split.
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(finished_frame_footprint branch_node_key written last top branch prev (w2n sp)
Node T LinkW ltac:(lia) Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
Qed.
End Qzc56.

Module Qzc57.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzc01 Qz39b Qzb33 Qz8d4 Qz46 Qz40c Qz427 Qz89b Qz9a Qz195 Qz159 Qz4c Qz1b Qz89a Qz1.

Open Scope N_scope.

Local Lemma node_word_address (n:word 64) off kind limit:
w2n n+trie_block_bytes kind<=limit ->limit<=dimword 64 ->
off+8<=trie_block_bytes kind ->
w2n(n+n2w off)%w=w2n n+off.
Proof. intros;apply frame_slot_offset;lia. Qed.

Theorem write_witness_branch_child (before after:word_heap) limit kinds live
(branch child:word 64) index lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
live branch ->kinds branch=branch_block ->index<16 ->live_child live child ->
after(Qz40c.slot_address branch index)=panSem.Word child ->
(forall a,a<>Qz40c.slot_address branch index ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros (Fit & SeparatedRanges) Limit Graph Values Live Kind Index Child Put Keep.
assert(Width:forall n,live n ->forall off,off+8<=trie_block_bytes(kinds n) ->
w2n(n+n2w off)%w=w2n n+off).
{ intros n In off H;exact(node_word_address n off (kinds n)limit(Fit n In)Limit H). }
assert(At:w2n(Qz40c.slot_address branch index)=w2n branch+32+index*8).
{ unfold Qz40c.slot_address;rewrite Width;[lia|exact Live|rewrite Kind;cbn [trie_block_bytes];lia]. }
assert(Different:forall n,live n ->n<>branch ->forall off,off+8<=trie_block_bytes(kinds n) ->
(n+n2w off)%w<>Qz40c.slot_address branch index).
{ intros n In Ne off H Eq;apply(f_equal w2n)in Eq;rewrite(Width n In off H),At in Eq.
destruct(SeparatedRanges n branch In Live Ne)as[Earlier|Later];[lia|rewrite Kind in Later;cbn [trie_block_bytes]in Later;lia]. }
split.
- intros n In;destruct(Graph n In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|intro Eq;apply(f_equal w2n)in Eq;rewrite At in Eq].
destruct(decide(n=branch))as[->|Ne];[lia|].
destruct(SeparatedRanges n branch In Live Ne)as[E|E];[destruct(kinds n);cbn [trie_block_bytes]in E;lia|].
rewrite Kind in E;cbn [trie_block_bytes]in E;lia.
+ destruct(kinds n)eqn:K;cbn [stored_edges]in *;try exact I.
* rewrite Keep;[exact Edges|].
apply Different;[exact In|congruence|rewrite K;reflexivity].
* intros j J;unfold slot_at.
destruct(decide(Qz40c.slot_address n j=Qz40c.slot_address branch index))as[->|Ne].
-- rewrite Put;exact Child.
-- rewrite Keep;[exact(Edges j J)|exact Ne].
- apply(holds_local _ before after);[|exact Values].
intros a (n & off & In & Offset & Seat).
destruct(kinds n)eqn:K;cbn [trie_value_offset]in Offset;try discriminate Offset;
injection Offset as <-.
all:destruct Seat as[->| ->];apply Keep.
all:try solve[apply Different;[exact In|congruence|rewrite K;cbn [trie_block_bytes];lia]].
all:destruct(decide(n=branch))as[->|Ne].
all:try solve[apply Different;[exact In|exact Ne|rewrite K;cbn [trie_block_bytes];lia]].
all:try solve[congruence].
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Width,At in Eq;
[lia|exact Live|rewrite Kind;cbn [trie_block_bytes];lia].
Qed.

Definition witness_branch_child_store:prog 64:=Store child_address(loc "result").

Theorem evaluated_witness_branch_child {F}(s t:state 64 F) limit kinds live branch child index lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
live branch ->kinds branch=branch_block ->index<16 ->live_child live child ->
has_word s(strlit "br")branch ->has_word s(strlit "i")(n2w index) ->
has_word s(strlit "result")child ->
evaluate(witness_branch_child_store,s)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\
holds(witness_value_slices lo hi kinds live)(memory t).
Proof.
intros Layout Limit Graph Values Live Kind Index Child Br I R Put.
destruct(stored_word s t child_address (loc "result") _ child
(child_address_eval s branch index Br I) R Put)as(_ & Cell & Frame).
exact(write_witness_branch_child (memory s)(memory t)limit kinds live branch child index lo hi
Layout Limit Graph Values Live Kind Index Child Cell Frame).
Qed.
End Qzc57.

Module Qzc58.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzc56 Qz89 Qz9a Qz9c Qz9b Qz61 Qz5f Qz4b Qz5e Qzc55 Qzc57 Qzc3f Qzc34 Qz39b Qz8d4 Qz89a Qzc01 Qz17 Qz65 Qz4d Qz4c Qz46 Qz7f Qzdb Qz60 Qz1b Qz1 Qz159 Qz3c Qz40c Qz58 Qzc3e Qzc3c.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma advancing_branch_occupancy {F}(s t:state 64 F) top guard:
has_word s top_key top ->
evaluate(If guard (Store(increment top_key(n2w 40))
(Op Add[panLang.Load One(increment top_key(n2w 40));Const(n2w 1)])) Skip,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(stored_value _ _ _ _ Run)as(value & Value).
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 40)Top) Value Run)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
Qed.

Definition witness_branch_value_offset off:Prop:=
off=8 \/off=16 \/off=160 \/off=168.

Theorem witness_advance_branch_keeps_forest {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s branch_node_key branch ->
has_word s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(advance_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(seq_done _ _ _ _ Run)as(u & Inc & Test).
destruct(assignment_state _ _ _ _ Inc)as(index & Step & ->).
pose proof(increment_eval s _ _ (n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as <-.
set(start:=set_var (strlit "i")(ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
assert(I:has_word start(strlit "i")(n2w(slot+1)))by apply bind_same.
assert(T:has_word start top_key top)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))top_key top ltac:(discriminate) Top)).
assert(B:has_word start branch_node_key branch)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))branch_node_key branch ltac:(discriminate)Br)).
rewrite I in Test;cbn [ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(seq_done _ _ _ _ Test)as(v & PutSlot & Finish).
pose proof(increment_eval start _ _ (n2w 32)T)as Addr;unfold increment,top_key in Addr.
destruct(stored_word start v _ (Var Local(strlit "i")) _ _ Addr I PutSlot)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ PutSlot)as(L & _).
destruct(seq_done _ _ _ _ Finish)as(z & StepSlot & StepMode).
destruct(assignment_state _ _ _ _ StepSlot)as(new_slot & _ & ->).
destruct(assignment_state _ _ _ _ StepMode)as(new_mode & _ & ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite frame_slot_offset in Fit by lia.
destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct Forest as(Layout & Graph & Values).
split.
+ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Old)).
+ split.
* intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold has_word,top_key in *;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
* intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(last_slot,start)=(None,t))in Test.
destruct(normal_decl _ _ _ _ _ _ Test)as(src & v & Read & Rest & ->).
rewrite(frame_load_value start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var (strlit "arr2")(ValWord arr)start)in Rest.
assert(A:has_word entry(strlit "arr2")arr)by apply bind_same.
assert(T':has_word entry top_key top)
by(exact(bind_other start (strlit "arr2")(ValWord arr)top_key top ltac:(discriminate)T)).
assert(B':has_word entry branch_node_key branch)
by(exact(bind_other start (strlit "arr2")(ValWord arr)branch_node_key branch ltac:(discriminate)B)).
destruct(last_witness_branch_keeps_forest entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End & Parent & Keep).
split;[exact End|].
split.
+ intros prev Link;change(has_word (leave_local start v(strlit "arr2"))top_key prev).
apply leave_word;[discriminate|exact(Parent prev Above Link)].
+ intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
Qed.

Theorem witness_branch_resume_keeps_forest {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
frame_fields(memory s)top(BranchFrame slot) ->
record_descriptor_array s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
witness_range_separated(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->live_child live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a).
Proof.
intros M Arena Order Top Child Br (Index & Tag & Cursor) (Arr & Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper (Layout & Graph & Values) Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct(normal_decl _ _ _ _ _ _ Run)as(b & u & BRead & Body & ->).
rewrite(frame_load_value s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var (strlit "br")(ValWord branch)s)in Body.
assert(T:has_word outer top_key top)
by(exact(bind_other s (strlit "br")(ValWord branch)top_key top ltac:(discriminate)Top)).
destruct(normal_decl _ _ _ _ _ _ Body)as(i & v & Read & Updates & ->).
rewrite(frame_load_value outer top 32 (n2w slot) i T Cursor Read)in Updates.
set(entry:=set_var (strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:has_word entry top_key top /\has_word entry(strlit "i")(n2w slot) /\
has_word entry branch_node_key branch /\has_word entry(strlit "result")child).
{ unfold entry,outer,has_word,top_key,branch_node_key;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Te & I & B & Ch).
destruct(seq_done _ _ _ _ Updates)as(linked & PutChild & Rest).
destruct(seq_done _ _ _ _ Rest)as(ready & Occ & Advance).
destruct(evaluated_witness_branch_child entry linked (w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked & VLinked).
destruct(stored_word entry linked child_address(Var Local(strlit "result")) _ child
(child_address_eval entry branch slot B I)Ch PutChild)as(_ & _ & KeepChild).
destruct(store_keeps_bindings _ _ _ _ PutChild)as(L & G).
assert(Tl:has_word linked top_key top)by(unfold has_word;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr & Gr & KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Forest:witness_forest ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Linked KeepHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(witness_node_word_avoids_range (w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a (32+slot*8) Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn [trie_block_bytes];lia)SeparatedRanges From To). }
assert(ReadyRows:bounded_descriptors ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr & len & Data & Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in *;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(mapped_preserved _ _ _ _ Occ(mapped_preserved _ _ _ _ PutChild M))).
assert(Ptrs:arena_pointers ready hp fp sp)by(unfold arena_pointers;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,has_word entry k w ->has_word ready k w).
{ intros k w W;unfold has_word;rewrite Lr,L;exact W. }
destruct(witness_advance_branch_keeps_forest ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order (Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End & Parent & Last).
split;[exact End|].
split.
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;lia. }
apply leave_word;[discriminate|apply leave_word;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
Qed.
End Qzc58.

Module Qzc59.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc58 Qz9e Qz9a Qzc4f Qzc3e Qzc50 Qzc3d Qzc3c Qz5e Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz46 Qz17 Qz40c Qz1.

Open Scope N_scope.

Theorem returning_witness_branch_state {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(resume_branch,s)=(None,t) ->
exists parent frames mode,
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
arena_pointers t hp fp sp /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t hp lo hi kinds live /\
active_witness_records t hp lo hi kinds live parent frames /\
separated_record_arrays (memory t) parent frames kinds live /\
protected_witness_database t db arr n lo hi end_db /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child live node) \/
(mode=2 /\exists j,frames=BranchFrame j::rest /\has_word t(strlit "slot")(n2w j))).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(witness_branch_resume_keeps_forest s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(New & Parent & Keep).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,witness_branch_value_offset off ->off+8<=trie_block_bytes(kinds branch)).
{ intros off H;unfold witness_branch_value_offset in H;rewrite Kind;cbn [trie_block_bytes].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index & _);rewrite Kind;cbn [trie_block_bytes];lia.
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))
as[(off & Off & Equal)|Outside].
+ exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+ exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
* intros off Off Eq;apply Outside;exists off;auto.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(active_record_observations_in_scratch top (BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above & _).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite frame_slot_offset in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in *;cbn [trie_block_bytes]in *;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I & _);lia.
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 32 Chain Ceiling A (or_introl eq_refl)).
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 40 Chain Ceiling A (or_intror(or_introl eq_refl))). }
destruct(active_records_avoid_witness_writes s t hp lo hi kinds live top (BranchFrame slot::rest)
Record Sep (proj1 Forest)Writes Scratch)as(After & Separated).
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Space & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db)(w2n hp)kinds live
node a off (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent & frames & mode & P & Md & End & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small & Slot & -> & ->)|(Last & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(advance_owned_branch_record _ _ _ _ _ _ _ _ slot (slot+1) After)|].
split;[exact Separated|split;[exact Database|right;split;[reflexivity|exists(slot+1);auto]]].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_ & older & _ & _ & _ & Stored & Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_ & older & _ & Stored & _ & TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|left;split;[reflexivity|]]]].
exists branch;split;[exact Result|now right].
Qed.
End Qzc59.

Module Qzc5a.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz5e Qz61 Qz5f Qz4b Qz5c Qzc3f Qzc4f Qzc3e Qzc50 Qzc3d Qz8d4 Qz89a Qzc4c Qz3c Qz1 Qz3e Qz17 Qz63 Qz49.

Open Scope N_scope.

Theorem resume_witness_iteration {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
has_word s(strlit "db")db ->has_word s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
has_word t(strlit "db")db /\has_word t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent frames /\
separated_record_arrays (memory t) parent frames ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child more node) \/
(mode=2 /\exists f tail,frames=f::tail /\has_word t(strlit "slot")(n2w(witness_frame_item f)))).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Run.
destruct(witness_resume_hash_entry s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry & last & Arm & Exit & Map & Ptrs & Ch & Trees & Records' & Sep & Owned' & Locals).
assert(Final:forall name w,name<>strlit "hash" ->has_word last name w ->has_word t name w).
{ intros name w Ne W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(preserve_active_witness_records last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:protected_witness_database last db arr n lo hi end_db ->
protected_witness_database t db arr n lo hi end_db).
{ intros H;apply(protected_witness_database_keeps last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
assert(Db':has_word t(strlit "db")db).
{ unfold has_word;rewrite(Qz3e.framed_sound (strlit "db") resume_nonempty eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':has_word t go_key(n2w 1)).
{ unfold has_word;rewrite(Qz3e.framed_sound go_key resume_nonempty eq_refl s t None Run Logic.I).
exact Go. }
assert(T:has_word entry top_key top)by exact(Locals top_key top ltac:(discriminate)Top).
assert(Md:has_word entry empty_mode(n2w 0))by exact(Locals empty_mode (n2w 0) ltac:(discriminate)Mode).
assert(R:has_word entry(strlit "result")child)by exact(Locals (strlit "result") child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(returning_witness_extension_state entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End Arm)
as(parent & Rise & A & O & P & Mode' & Result & C & New & Active & S & Database & Disjoint).
exists(heap_next hp(n2w 56)),parent,rest,0,(extended_kind kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]].
- destruct(returning_witness_branch_state entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End Arm)
as(parent & frames & mode & P & Mode' & A & C & New & Active & S & Database & Cases).
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> & node & Node & In)|(-> & j & Frames & Slot)].
+ left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]].
+ right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|]].
apply Final;[discriminate|exact Slot].
Qed.
End Qzc5a.

Module Qzc5b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzc46 Qzc4c Qzc5a Qzc3f Qzc4f Qzc3e Qzc50 Qzc14 Qzc3d Qzb9 Qz131 Qz5d Qz5e Qz61 Qz5c Qz5f Qz4b Qz62 Qz88 Qzae Qz162 Qz8d4 Qz89a Qz1 Qz3e Qz159 Qz17 Qz366 Qz60 Qz1b.

Open Scope N_scope.
Local Opaque evaluate.

Definition witness_assembly_payload {F}(s:state 64 F) lo hi live frames mode:Prop:=
(mode=0 /\exists child,has_word s(strlit "result")child /\live_child live child) \/
(mode=1 /\exists p n,has_word s(strlit "cur_p")p /\has_word s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi) \/
(mode=2 /\exists frame rest,frames=frame::rest /\
has_word s(strlit "slot")(n2w(witness_frame_item frame))).

Record witness_assembly {F}(s:state 64 F) db arr end_db n lo hi fp hp sp top frames mode kinds live:Prop:={
assembly_mapped:mapped s;
assembly_pointers:arena_pointers s hp fp sp;
assembly_order:ordered_arenas hp fp sp;
assembly_top:has_word s top_key top;
assembly_mode:has_word s empty_mode(n2w mode);
assembly_go:has_word s go_key(n2w 1);
assembly_db_word:has_word s(strlit "db")db;
assembly_chain:witness_chain(memory s)(w2n sp)scratchEnd top frames;
assembly_forest:witness_forest s hp lo hi kinds live;
assembly_records:active_witness_records s hp lo hi kinds live top frames;
assembly_ranges:separated_record_arrays (memory s) top frames kinds live;
assembly_db:protected_witness_database s db arr n lo hi end_db;
assembly_db_range:witness_range_separated 0 (w2n end_db)kinds live;
assembly_end:w2n end_db<=w2n hp;
assembly_cap:hi<=w2n hp;
assembly_payload:witness_assembly_payload s lo hi live frames mode
}.

Definition witness_building {F}(s:state 64 F) db arr end_db n lo hi fp:Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live.

Definition witness_built {F}(s:state 64 F) (end_db fp:word 64) lo hi:Prop:=
exists hp sp kinds live root,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
witness_forest s hp lo hi kinds live /\
witness_range_separated 0 (w2n end_db)kinds live /\
has_word s go_key(n2w 0) /\has_word s(strlit "result")root /\live_child live root.

Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Theorem witness_assembly_step {F}(s t:state 64 F) db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
evaluate(snd witness_loop,s)=(None,t) ->
witness_building t db arr end_db n lo hi fp \/witness_built t end_db fp lo hi.
Proof.
intros(hp & sp & top & frames & mode & kinds & live &
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Run.
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:owned_witness_database s db arr n lo hi).
{ apply(protected_witness_database_owned _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:old_heap_words s t hp ->protected_witness_database t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> & child & Result & Live)|[(-> & p & length & P & N & Lo & Hi)|(-> & frame & rest & -> & Slot)]].
- destruct frames as[|frame rest].
+ change(top=n2w 0)in Chain;subst top.
rewrite(empty_witness_body s Mode Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply bind_same|]]]]].
split;[exact(bind_other _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|exact Live].
+ destruct(resume_witness_iteration s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Run)
as(next & parent & frames & mode & ks & more & Rise & P & O & T & Md & D & G & Ch & Trees &
Rs & S & Database & Sep & Choice).
left;exists next,sp,parent,frames,mode,ks,more.
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:witness_configuration s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(decode_iteration_keeps_graph s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest DbWord P N Lo Hi Cap Run)
as(next & scratch & parent & frames' & mode & ks & more & Rise &
(_ & Ptr & Ord' & T & Md & Ch & _ & _) & _ & Rs & S & Trees & Added & Old & Same & Locals & Choice).
left;exists next,scratch,parent,frames',mode,ks,more.
constructor;try assumption;try lia.
+ exact(Locals go_key (n2w 1) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Go).
+ exact(Locals (strlit "db") db ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) DbWord).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct Choice as[Child|(-> & f & Frames & Shape & Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(resolve_iteration_keeps_graph s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)
as(next & ks & more & descends & Rise & P & O & T & Md & Ch & Rs & S & _ & Trees &
NewPayload & Added & Old & Same & DbWord' & Go').
left;exists next,sp,top,(frame::rest),(resolve_mode descends),ks,more.
constructor;try assumption;try lia.
+ exact(Go' _ Go).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct descends.
* right;left;exact(conj eq_refl NewPayload).
* left;exact(conj eq_refl NewPayload).
Qed.

Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
witness_building (dec_clock s) db arr end_db n lo hi fp.
Proof.
intros(hp & sp & top & frames & mode & kinds & live & Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(preserve_active_witness_records s (dec_clock s) hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.

Theorem returning_witness_loop_builds_forest {F}(s t:state 64 F)db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
evaluate(witness_scan,s)=(None,t) ->
witness_built t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build Run.
pose proof Build as (_ & _ & _ & _ & _ & _ & _ & [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _]).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Guard:eval s(fst witness_loop)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn [eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn [ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd witness_loop,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(witness_ordinary _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(witness_assembly_step (dec_clock s)u db arr end_db n lo hi fp
(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)Body)as[Next|Finished].
+ pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn [dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next Run).
+ destruct Finished as(hp & sp & ks & more & root & Arena & Ord & Forest & Sep & Stop & R & Live).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(stopped_witness u Stop)in Run;injection Run as <-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R Live)))))).
Qed.
End Qzc5b.

Module Qzc5c.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc5b Qz5d Qz131 Qzb9 Qz5c Qzc3f Qz5f Qz4b Qz5e Qz61 Qzc50 Qzc14 Qzc3e Qzc3d Qz8d4 Qz89a Qz3 Qz1 Qz162 Qz17 Qz18 Qz1b Qz3c Qz71 Qzae Qz49.

Open Scope N_scope.
Local Opaque evaluate.

Definition returns_witness_forest {F}(s:state 64 F) program (initial fp:word 64) lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\
witness_forest t hp lo hi kinds live /\witness_range_separated 0 (w2n initial)kinds live /\live_child live root.

Local Lemma witness_forest_declarations {F} p (s:state 64 F) initial fp lo hi:
after_declarations s p (fun u=>returns_witness_forest u (drop_declarations p) initial fp lo hi) ->
returns_witness_forest s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg & u & V & Eval & ->).
exact(IH p _ (H _ V) ret u Eval).
Qed.

Theorem returning_witness_body_graph {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest s (function_body guestFn__decode_witness_node_body) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply witness_forest_declarations.
change(drop_declarations(function_body guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold returns_witness_forest.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp PV curn NV mode [= <-] slot [= <-] go [= <-].
cbn [eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as <-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as <-.
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st) end.
assert(T:has_word entry top_key(n2w 0)).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:has_word entry empty_mode(n2w 1)).
{ unfold entry,has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:witness_building entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+ split;[intros node []|intros a b []].
+ split;[intros node []|intros node off []].
- exact Logic.I.
- exact Logic.I.
- apply(protected_witness_database_keeps s entry db arr n lo hi hp
(protect_existing_witness_database s db arr n lo hi hp Db (proj1 Arena)Extent));reflexivity.
- intros node [].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:witness_ranked entry(decoder_rank(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:ordered_at_frame entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad & _);discriminate Bad.
- destruct(returning_witness_loop_builds_forest entry u db arr hp n lo hi fp Build Loop)
as(next & scratch & kinds & live & root & Pointers & ArenaOrder & Forest & Sep & _ & Result & Live).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep Live))))).
Qed.
End Qzc5c.

Module Qzc5d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc5c Qz199 Qz37b Qz5f Qz4b Qzc50 Qzc14 Qzc15 Qzc03 Qzc3e Qz162 Qz131 Qzc3f Qz49 Qz1b Qz1 Qz3 Qz5 Qz17 Qz159 Qz46 Qz3c Qz8c Qz7f Qz378 Qz89a Qz63.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out:
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(releasing_handler _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(releasing_handler _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F) hp db arr n lo hi:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owned_witness_database s db arr n lo hi ->owned_witness_database t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(owned_witness_database_keeps s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(descriptor_rows_stay s t arr hp n lo hi Fits
(proj2(owned_witness_database_lookup s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.

Theorem mpt_cleanup_returns_witness_forest {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest s (function_body guestFn__decode_witness_node_mpt) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & Tail & ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(args & pc & ls & shape & value & mid & Args & Look & Call & Finish).
cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_body")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(returning_witness_body_graph callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(Ret:has_word returning(strlit "nd")root)
by(unfold returning,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_cached_local returning z (strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep In))))).
Qed.

Theorem returning_witness_node_graph {F}(s t:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->
exists next kinds live root,
ret=ValWord root /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
witness_forest t next lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & mark & z & u & [= <-] & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look (proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & exit & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(vs & block & bindings & shape & item & parsed & Args & Lookup & Parse & After).
assert(A:extra.OPT_MMAP(eval start)
[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=
Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn [extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],
(function_body guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=guest_table)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mpt_cleanup_returns_witness_forest callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
assert(NoReturn:forall (a b:state 64 F) w,
evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<>
(Some(panSem.Return w),b)).
{ intros a b w H.
destruct(ordinary_call_exit _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _).
discriminate Bad. }
destruct(seq_return_after _ _ _ _ _ NoReturn After)as(released & Rel & Finish).
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I)
as(args' & pc' & ls' & rt' & value & done0 & Args' & Look' & Ran & _ & ->).
set(before:=set_var (strlit "nd")(ValWord root)(set_locals(locals start)parsed))in *.
assert(Mark:has_word before(strlit "mark")sp).
{ unfold before,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn [extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as <-.
unfold before in Look';cbn [set_var set_locals code]in Look'.
rewrite(proj1(mapped_preserved _ _ _ _ Parse M))in Look'.
destruct(release_result _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(R:has_word returning(strlit "nd")root).
{ unfold returning,before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returned_cached_local returning exit (strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(arena_pointers done0 next fp sp).
destruct Ptrs as(Hp & Fp & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base & Limit & _ & _ & _ & Al & _).
destruct Order as(_ & _ & Floor & Between & High' & _ & Fp & Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|exact(conj Sep In)].
change(witness_forest done0 next lo hi kinds live);unfold witness_forest in *.
rewrite Mem;exact Forest.
Qed.
End Qzc5d.

Module Qzc5e.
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
Import Qzc44 Qzc3f Qzc4d Qz37b Qz61 Qz5f Qz4b Qz46 Qz4d Qz4c Qz162 Qz49 Qz63 Qz1 Qz3 Qz5 Qz1b Qz3c Qz159 Qz2a0 Qz684 Qz7e Qz50 Qz14f Qz17e Qza4 Qz8d4 Qz89a Qzc01 Qz39b Qz40a Qzc34.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
witness_hash_suffix=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.

Local Lemma witness_hash_copy_frame {F}(s t:state 64 F) dst src:
code s=guest_table ->has_word s(strlit "h")dst ->has_word s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 32.
Proof.
intros C D H Space Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn [extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:has_word callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(copied_range callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(state_frame t)=globals(state_frame callee));rewrite Frame.
exact(memcpy_globals callee z _ C Call).
- intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.

Theorem returning_root_hash_suffix {F}(s t:state 64 F) (hp node hash:word 64) lo hi kinds live ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nd")node ->has_word s(strlit "root_hash")hash ->
live_child live node ->witness_forest s hp lo hi kinds live ->
evaluate(witness_hash_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord node /\witness_forest t hp lo hi kinds live /\allocated_through(w2n hp)(globals t).
Proof.
intros C Hp Limit Nd Hash Live Forest Run.
rewrite witness_suffix_shape in Run.
destruct(returning_sequence (If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))) s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn [eval];rewrite Nd;cbn [ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite take_false in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(returned_cached_local s t (strlit "nd")node ret Nd Return)as(-> & ->).
split;[reflexivity|split;[exact Forest|exists hp;exact(conj Hp(conj(N.le_refl _)Limit))]].
- rewrite take_true in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(normal_bind _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(heap_alloc_return callee z (n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(heap_ptr_at s allocated)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(heap_next hp(n2w 32)))as WordLimit.
set(entry:=set_var (strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:has_word entry(strlit "h")hp)by apply bind_same.
assert(Hs:has_word entry(strlit "root_hash")hash)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:has_word entry(strlit "nd")node)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(seq_done _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:has_word copied(strlit "nd")node)by(unfold has_word;rewrite Loc;exact Node).
assert(Who:has_word copied(strlit "h")hp)by(unfold has_word;rewrite Loc;exact H).
destruct(stored_word copied finish _ (Var Local(strlit "h")) _ hp
(increment_eval copied _ _ (n2w 24)Nc) Who Put)as(_ & _ & Write).
destruct(store_keeps_bindings _ _ _ _ Put)as(Same & StoreG).
assert(Ret:has_word(leave_local s finish(strlit "h"))(strlit "nd")node).
{ apply leave_word;[discriminate|unfold has_word;rewrite Same;exact Nc]. }
destruct(returned_cached_local _ t (strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout & Graph & Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
split;[reflexivity|split].
+ split;[exact Layout|].
exact(witness_metadata_preserves_graph (memory copied)(memory finish)(w2n hp)kinds live node 24 lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)In
ltac:(destruct(kinds node);cbn[trie_block_bytes];lia)(or_intror(or_intror eq_refl))
(preserve_older_witness_graph _ _ hp _ _ Layout Graph OldHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values OldHeap)Write).
+ exists(heap_next hp(n2w 32));split;[|lia].
change(heap_ptr_at finish(heap_next hp(n2w 32))).
unfold heap_ptr_at;rewrite StoreG,CopyG.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32)))).
rewrite Global,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc5e.

Module Qzc5f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzc44 Qzc5d Qzc5e Qz5f Qz4b Qzc03 Qzc14 Qzc48 Qz97 Qzc3f Qz8d4 Qz89a Qzc01 Qz39b Qzc3e Qz17 Qz3 Qz1 Qz40a Qz9ad Qz162.

Open Scope N_scope.

Theorem decoded_witness_root_returns_forest {F}(s t:state 64 F)
(hp fp sp db hash arr:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->
has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists bound kinds live root,ret=ValWord root /\allocated_through(w2n bound)(globals t) /\
witness_forest t bound lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(public_decoder_heap_floor s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node []|now left]].
split;[split;[intros node []|intros a b []]|split;[intros node []|intros node off []]].
- destruct(returned_witness_root_input s t db hash arr n lo hi ret
(proj1 M)D Hash(owned_witness_database_lookup s db arr n lo hi Db)Run Nonzero)
as(en & decoded & p & length & child & post & closed & _ & DbWord & P & N & Low & High & Decode &
Frame & Nd & H & C & Mem & G & Tail & Memory & GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:owned_witness_database en db arr n lo hi).
{ exact(rlp_frame_keeps_registered_database s en hp fp sp db arr n lo hi
(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map & Ord & Pointers & _ & _).
destruct(returning_witness_node_graph en decoded hp fp sp db arr p length n lo hi child
Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)
as(next & kinds & live & root & -> & Ptrs & O & Forest & Sep & In).
assert(Heap:heap_ptr_at post next)by(unfold heap_ptr_at;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:witness_forest post next lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(returning_root_hash_suffix post closed next root hash lo hi kinds live ret
C Heap (proj1(proj2 O))Nd H In AtPost Tail)as(-> & End & Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|exact(conj Sep In)].
unfold witness_forest;rewrite Memory;exact End.
Qed.
End Qzc5f.

Module Qzc60.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc3f Qz89a Qzc3e Qzc40 Qz40a Qz162 Qz46.

Open Scope N_scope.

Definition published_witness_forest {F}(s:state 64 F)(ws:word 64)lo hi:Prop:=
exists bound kinds live child,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
memory s(ws+n2w 24)%w=panSem.Word child /\
allocated_through(N.max(w2n ws+40)(w2n bound))(globals s) /\
witness_forest s bound lo hi kinds live /\
witness_range_separated 0 (w2n ws+40)kinds live /\
live_child live child.

Lemma published_witness_forest_frame {F}(s t:state 64 F)(ws hp:word 64)lo hi:
published_witness_forest s ws lo hi ->heap_ptr_at s hp ->
allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
published_witness_forest t ws lo hi.
Proof.
intros (bound & kinds & live & child & Ws & Root & Alloc & Forest & Sep & In)
Heap (stop & Stop & NoShrink & Ceiling) Key Keep.
destruct Alloc as(base & Base & Space & _).
unfold heap_ptr_at in Heap;rewrite Heap in Base;injection Base as <-.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Root| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exists stop;split;[exact Stop|lia]|split;[|exact(conj Sep In)]].
apply(preserve_witness_forest_in_region s t bound (w2n ws+40) lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
End Qzc60.

Module Qzc61.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc60 Qz40a Qz162.

Open Scope N_scope.

Definition protected_witness_forest {F}(s:state 64 F)(ws hp:word 64)lo hi:Prop:=
forall t:state 64 F,allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
published_witness_forest t ws lo hi.




Lemma protected_witness_forest_frame {F}(s t:state 64 F)(ws hp:word 64)lo hi:
protected_witness_forest s ws hp lo hi ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
protected_witness_forest t ws hp lo hi.
Proof.
intros Forest Key Keep u Alloc UKey UKeep.
apply(Forest u Alloc (eq_trans UKey Key)).
intros a Lo Hi;rewrite UKeep,Keep by assumption;reflexivity.
Qed.
End Qzc61.

Module Qzc62.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzc61 Qzc60 Qzc40 Qzc3f Qz89a Qzc3e Qz40a Qz162 Qz46.

Open Scope N_scope.

Definition block_witness_forest {F}(s:state 64 F) ws bs lo hi:Prop:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
allocated_through(w2n bs)(globals s) /\
protected_witness_forest s ws bs lo hi /\hi<=w2n ws.

Theorem protect_block_witness_forest {F}(s:state 64 F) ws bs bound kinds live child lo hi:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
allocated_through(w2n bs)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
memory s(ws+n2w 24)%w=panSem.Word child ->
N.max(w2n ws+40)(w2n bound)<=w2n bs ->
witness_forest s bound lo hi kinds live ->
witness_range_separated 0 (w2n ws+40)kinds live ->
live_child live child ->hi<=w2n ws ->
block_witness_forest s ws bs lo hi.
Proof.
intros Bs Backed Ws Cell Extent Forest Sep Live InputEnd.
split;[exact Bs|split;[exact Backed|split;[|exact InputEnd]]].
intros t (hp & Hp & Grow & Limit) Key Keep.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- split;[exists hp;split;[exact Hp|lia]|split;[|exact(conj Sep Live)]].
apply(preserve_witness_forest_in_region s t bound (w2n ws+40) lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.

Lemma block_witness_forest_at_state {F}(s:state 64 F) ws bs lo hi:
block_witness_forest s ws bs lo hi ->published_witness_forest s ws lo hi.
Proof. intros(_ & Alloc & Forest & _);exact(Forest s Alloc eq_refl(fun _ _ _=>eq_refl)). Qed.

Theorem block_witness_forest_frame {F}(s t:state 64 F) ws bs hp lo hi:
block_witness_forest s ws bs lo hi ->heap_ptr_at s hp ->
allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
block_witness_forest t ws bs lo hi.
Proof.
intros(Bs & (base & Base & Older & _) & Forest & InputEnd) Ptr (next & Next & Grow & Limit) Key Ws Keep.
unfold heap_ptr_at in Ptr;rewrite Ptr in Base;injection Base as <-.
split;[now rewrite Key|split].
- exists next;split;[exact Next|lia].
- split;[|exact InputEnd].
apply(protected_witness_forest_frame s t ws bs lo hi Forest Ws).
intros a Low High;apply Keep;lia.
Qed.
End Qzc62.

Module Qzc63.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz9a9 Qzc31 Qz5d1 Qz40a Qz400 Qz778 Qz196 Qz1 Qz2a0 Qz4d Qz6ae Qz9cc Qz2f5 Qz17 Qz5 Qz3 Qz162 Qz7e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma allocated_block_frontier {F}(s t:state 64 F) low ret:
mapped s ->allocated_through low(globals s) ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs /\
allocated_through(w2n bs)(globals t).
Proof.
intros M (bs & Heap & Low & Ceiling) Run.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields
s t ret eq_refl Run)as(mid & Alloc & Fields).
destruct(allocate_global_layout s mid (strlit "bs")80 bs (proj1 M)Heap Ceiling eq_refl Alloc)
as(_ & _ & _ & Globals).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Map.
exists bs;split;[|split;[exact Low|]].
2:exact(table_run_floor s t block_creation _ _ ltac:(vm_compute;reflexivity) M
(ex_intro _ bs(conj Heap(conj(N.le_refl _)Ceiling))) Run (or_intror(ex_intro _ ret eq_refl))).
rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Map)
ltac:(vm_compute;reflexivity) _ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem world_fields_back_allocation_before_block {F}(s t:state 64 F) low ret:
mapped s ->allocated_through low(globals s) ->
evaluate(world_state_fields,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs /\
allocated_through(w2n bs)(globals t).
Proof.
intros M Floor Run.
rewrite witness_cache_initializer_shape in Run.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer s t ret eq_refl Run)as(cache & Install & Cache).
destruct(store_keeps_bindings _ _ _ _ Install)as(_ & RootGlobals).
pose proof(mapped_preserved _ _ _ _ Install M)as MapCache.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ cache)Cache)
as(args & body & ls & shape & val & z & last & _ & Lookup & _ & Call & Scalar & _ & Tail & ->).
destruct(shaped_one val Scalar)as(tab & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 MapCache),Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(continued:=set_var (strlit "t")(ValWord tab)(set_locals(locals cache)z))in Tail.
assert(Alloc:allocated_through low(globals continued)).
{ exact(table_run_floor callee z (function_body guestFn_htab_new) _ low
eq_refl MapCache ltac:(change(allocated_through low(globals cache));now rewrite RootGlobals)
Call (or_intror(ex_intro _ _ eq_refl))). }
destruct(returning_sequence install_witness_cache block_creation continued last ret eq_refl Tail)
as(block & Store & RunBlock).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & CacheGlobals).
assert(Mb:mapped block)by exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call MapCache)).
exact(allocated_block_frontier block last low ret Mb ltac:(rewrite CacheGlobals;exact Alloc) RunBlock).
Qed.
End Qzc63.

Module Qzc64.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qz40a Qzc14 Qz5f Qz4b Qz162 Qz3 Qz1 Qz17 Qz8d4 Qz89a Qzc3f Qzc3e Qz2f5 Qzc62 Qzc63 Qz46.

Open Scope N_scope.

Theorem state_init_places_witness_forest_before_block {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:
mapped s ->arena_pointers s ws fp sp ->ordered_arenas ws fp sp ->
owned_witness_database s db descriptors n lo hi ->
w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,block_witness_forest t ws bs lo hi /\memory t ws=panSem.Word db.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(state_init_witness_entry s t ws db hash descriptors n lo hi ret
M (proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)
as(en & decoded & value & post & closed & _ & DB & H & Owned & Decode & Map & Frame &
Room & Ws & DbCell & LocalRoot & MapPost & Mem & G & Finish & FinalMem & FinalG).
set(base:=heap_next ws(n2w 40))in *.
destruct(Frame fp sp Arena Order)as(Old & Ord).
destruct(decoded_witness_root_returns_forest en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia) ltac:(lia) DB H Decode)
as(bound & kinds & live & root & -> & Alloc & Forest & Sep & In).
assert(W:allocated_through(w2n ws+40)(globals post)).
{ rewrite G.
destruct(public_decoder_heap_floor en decoded base fp sp _ Map Old Ord Decode)as(top & Ptr & Grow & Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:allocated_through(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:has_word post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed & Check).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:witness_forest post bound lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(world_fields_install_witness_forest post closed bound ws root (w2n base) lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored & FinalForest & Keeps).
assert(Floor:allocated_through(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h & Heap & WH & Limit);destruct A as(h' & OldHeap & Bound & _).
rewrite Heap in OldHeap;injection OldHeap as <-.
exists h;split;[exact Heap|lia]. }
destruct(world_fields_back_allocation_before_block post closed _ ret MapPost Floor Finish)
as(bs & Bs & Older & Backed).
assert(DbCellFinal:memory t ws=panSem.Word db).
{ assert(Apart:forall off,0<off<40 ->ws<>(ws+n2w off)%w).
{ intros off SeparatedRanges E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(w2n_lt base);lia);lia. }
assert(BackedWs:allocated_through(w2n ws+8)(globals post)).
{ destruct W as(front & HeapFront & Fit & CapTop);exists front;split;[exact HeapFront|lia]. }
assert(NonNull:ws<>(n2w 0+n2w 24)%w).
{ intro E;apply(f_equal w2n)in E;change(w2n ws=24)in E.
pose proof(proj1 Order)as Base;change(2701131776<=w2n ws)in Base;lia. }
rewrite FinalMem,(Keeps ws BackedWs (Apart 24 ltac:(lia))(Apart 32 ltac:(lia))),Mem.
rewrite(public_decoder_old_heap en decoded base fp sp(ValWord root)ws Map Old Ord Decode
ltac:(lia) NonNull);exact DbCell. }
exists bs;split;[|exact DbCellFinal].
apply(protect_block_witness_forest t ws bs bound kinds live root lo hi).
- rewrite FinalG;exact Bs.
- rewrite FinalG;exact Backed.
- rewrite FinalG.
rewrite(run_keeps_key (strlit "ws") _ world_state_unchanged_by_tables
(world_state_fields,post)(proj1 MapPost)ltac:(vm_compute;reflexivity) _ _ Finish);exact Where.
- rewrite FinalMem;exact Stored.
- exact Older.
- unfold witness_forest;rewrite FinalMem;exact FinalForest.
- intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
- exact In.
- exact Cap.
Qed.
End Qzc64.

Module Qzc65.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc42 Qzc14 Qzc03 Qz9b3 Qz2ff Qz162 Qz4b Qz17 Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz4d Qz60 Qz63 Qz51 Qz29f Qz7e Qz8c Qz7 Qzc44 Qz29e Qz1a0 Qz9b4 Qz1a3 Qzc64 Qz40a Qz5f Qz89a Qzc3f Qz8d4 Qzc3e Qzc62.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.

Theorem returning_setup_witness_decoder {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->hi<=w2n hp ->
w2n descriptors+16*n<=w2n hp ->has_word s(strlit "nodedb")db ->
owned_witness_database s db descriptors n lo hi ->
evaluate(discard "state_init"state_setup_args,s)=(None,t) ->
exists en last hash root,
reached(discard "state_init"state_setup_args)s witness_root_body en /\
code en=guest_table /\has_word en(strlit "db")db /\has_word en(strlit "root_hash")hash /\
owned_witness_database en db descriptors n lo hi /\
evaluate(witness_root_body,en)=(Some(panSem.Return root),last) /\
exists bs,block_witness_forest t hp bs lo hi /\memory t hp=panSem.Word db.
Proof.
intros M (base & fp & sp & Arena & Ord) Hp Top Hi Descs Db Owner Run.
assert(base=hp) by (pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
pose proof Args as ActualArgs.
cbn [state_setup_args extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval s(header_load(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ H)as(hash & ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as <-.
pose proof Look as EntryLook.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(state_init_witness_entry entry u hp db hash descriptors n lo hi val
M Hp Top Descs eq_refl eq_refl Owner Call)as(en & last & root & post & closed & At & D & Hash & Owned & Decode & _).
assert(First:reached(discard "state_init"state_setup_args)s (function_body guestFn_state_init)entry).
{ eapply reached_child;[apply reached_root|eapply called_run].
exists[ValWord db;ValWord hash;c];split.
- exact ActualArgs.
- split;[exact EntryLook|exact(returned_discard_has_clock _ _ _ _ Run)]. }
assert(Visit:reached(discard "state_init"state_setup_args)s witness_root_body en)
by(exact(reached_trans _ _ _ _ _ _ First At)).
exists en,last,hash,root.
split;[exact Visit|split;[exact(proj1(path_mapped _ _ _ _ M Visit))|]].
split;[exact D|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]].
destruct(state_init_places_witness_forest_before_block entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call)as(bs & Forest & Pointer).
exists bs;exact(conj Forest Pointer).
Qed.
End Qzc65.

Module Qzc66.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qzc14 Qzc15 Qz40a Qz162.

Open Scope N_scope.

Definition protected_registered_database {F}(s:state 64 F)
(floor db arr:word 64)(low count lo hi:N):Prop:=
forall t:state 64 F,
allocated_through(w2n floor)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
owned_witness_database t db arr count lo hi.

Theorem protect_registered_database {F}(s:state 64 F) floor db arr low count lo hi:
heap_ptr_at s floor ->low<=w2n db ->
(0<count ->low<=w2n arr) ->w2n arr+16*count<=w2n floor ->
owned_witness_database s db arr count lo hi ->
protected_registered_database s floor db arr low count lo hi.
Proof.
intros Heap TableBase RowsBase RowsEnd Owner t Allocated Dom Endian Keep.
pose proof(owned_witness_database_lookup s db arr count lo hi Owner)as(_ & Rows).
refine(owned_witness_database_keeps s t db arr count lo hi floor Owner Heap Allocated Dom Endian _ _).
- intros a Above Below;apply Keep;lia.
- destruct(N.eq_dec count 0)as[->|Positive];[intros i Below;lia|].
apply(descriptor_rows_stay s t arr floor count lo hi RowsEnd Rows).
specialize(RowsBase ltac:(lia));intros a Above Below;apply Keep;lia.
Qed.

Theorem protected_registered_database_frame {F}(s t:state 64 F) floor db arr low count lo hi:
protected_registered_database s floor db arr low count lo hi ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,low<=w2n a ->w2n a+8<=w2n floor ->memory t a=memory s a) ->
protected_registered_database t floor db arr low count lo hi.
Proof.
intros Registry Dom Byte Keep u Alloc EqDom EqByte Words.
refine(Registry u Alloc (eq_trans EqDom Dom)(eq_trans EqByte Byte) _).
intros a Low High;rewrite Words,Keep by assumption;reflexivity.
Qed.
End Qzc66.

Module Qzc67.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz9ae Qz9b2 Qzc14 Qzc66 Qz5f Qz4b Qz40a Qz162 Qz17 Qz5 Qz3 Qz8c Qz1a2 Qz7 Qz9b3.

Open Scope N_scope.

Lemma state_init_keeps_earlier_words {F}(s t:state 64 F) hp ret:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\memaddrs t=memaddrs s /\be t=be s /\
forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Arena Heap Limit Run.
assert(Allocated:allocated_through(w2n hp)(globals s)).
{ exists hp;split;[exact Heap|lia]. }
destruct(state_init_allocation_floor s t (w2n hp) ret Map Arena Allocated Run)as(_ & Backed).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Keep:forall a,sourceBase<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low Fit;refine(state_init_preserves_input s t a ret Map Arena Low _ Run).
exists hp;split;[exact Heap|lia]. }
exact(conj Backed(conj Domain(conj Byte Keep))).
Qed.




Local Opaque evaluate guest_table.

Theorem returned_state_setup_protects_registered_database {F}(s t:state 64 F)
hp db arr low n lo hi:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
sourceBase<=low ->low<=w2n db ->(0<n ->low<=w2n arr) ->w2n arr+16*n<=w2n hp ->
owned_witness_database s db arr n lo hi ->
evaluate(discard "state_init"state_setup_args,s)=(None,t) ->
owned_witness_database t db arr n lo hi /\protected_registered_database t hp db arr low n lo hi.
Proof.
intros Map Arena Heap Limit Base DbLow RowsLow RowsEnd Owner Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & u & Args & Lookup & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock s))in Call.
destruct(state_init_keeps_earlier_words entry u hp ret Map Arena Heap Limit Call)
as(Backed & Domain & Byte & Keep).
pose proof(protect_registered_database s hp db arr low n lo hi Heap DbLow RowsLow RowsEnd Owner)as Registry.
assert(Scoped:forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)
by(intros a Above Below;apply Keep;lia).
change(owned_witness_database u db arr n lo hi /\protected_registered_database u hp db arr low n lo hi).
exact(conj(Registry u Backed Domain Byte Scoped)
(protected_registered_database_frame s u hp db arr low n lo hi Registry Domain Byte Scoped)).
Qed.
End Qzc67.

Module Qzc68.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc2a Qzc14 Qzc2b Qzc65 Qzc67 Qzc66 Qz9a8 Qzc27 Qzc24 Qz99b Qz9b3 Qz9a6 Qz9a7 Qz99f Qzc03 Qz40a Qz162 Qz5f Qz4b Qz17 Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qzdb Qz29f Qz60 Qz1a0 Qz7e Qz7 Qzc3f Qz89a Qzc3e Qzc62.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma witness_workspace_frontier {F}(s:state 64 F) low st pad out:
database_workspace s low st pad out ->
exists hp,heap_ptr_at s hp /\sourceBase<=w2n hp<=w2n heap_limit /\low<=w2n hp /\w2n hp mod 8=0.
Proof.
intros((hp & fp & sp & (Hp & _) & Base & _ & _ & _ & _ & Al & _) & (q & Q & Floor & Top) & _).
rewrite Hp in Q;injection Q as <-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj (conj Base Top)(conj Floor Al))).
Qed.

Theorem setup_decodes_registered_witness {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 40=panSem.Word descriptors ->gas_cell s si 48=panSem.Word(n2w n) ->
gas_cell s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->
bounded_witness_rows s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->
aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists tab z finish en last hash root,
evaluate(discard "state_init"state_setup_args,z)=(None,finish) /\
reached after_state_setup finish p u /\code finish=guest_table /\
reached(discard "state_init"state_setup_args)z(function_body guestFn_decode_witness_to_mpt)en /\
code en=guest_table /\has_word en(strlit "db")tab /\has_word en(strlit "root_hash")hash /\
owned_witness_database en tab descriptors n lo hi /\
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
exists ws bs,block_witness_forest finish ws bs lo hi /\memory finish ws=panSem.Word tab /\
owned_witness_database finish tab descriptors n lo hi /\ w2n descriptors+16*n<=w2n ws /\
sourceBase<=w2n tab /\(0<n ->sourceBase<=w2n descriptors) /\
protected_registered_database finish ws tab descriptors (w2n si)n lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab & Tab & TabRange & High & Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG & PadG & OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u (strlit "nodedb")40 _ p (proj1 M)Marker At)
as(pc & ls & rt & val & t & Entry & Run & R1).
destruct(returned_registered_database_call s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia) Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia) Entry Run)as(-> & Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out(strlit "nodedb")
pc ls rt (ValWord tab) M W Si N SmallN As Ap St Pad Out Entry Run)
as(Mb & Wb & Frame & Locals).
assert(Sib:has_word b(strlit "si")si)by(unfold has_word;rewrite Locals by discriminate;exact Si).
assert(Count:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Frame;[exact Code| |];rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase & Base & CodeRange & CodeHigh & CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB & PadB & OutB).
destruct(setup_database_binding b u (strlit "codedb")56 _ p (proj1 Mb)Marker R1)
as(pc2 & ls2 & rt2 & codevalue & t2 & Entry2 & Run2 & R2).
pose proof(code_database_retains_witness_owner b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v) in * end.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Run2 Mb).
pose proof(database_workspace_return b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")
Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp & Hp & HpRange & HpHigh & _).
assert(DbZ:has_word z(strlit "nodedb")tab).
{ apply bind_other;[discriminate|].
unfold has_word;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply bind_same. }
rewrite state_setup_shape in R2.
destruct(setup_suffix (discard "state_init"state_setup_args) after_state_setup z p u
eq_refl (proj1 Mz) eq_refl R2 Marker)as(finish & Init & Rest).
destruct(returning_setup_witness_decoder z finish hp tab descriptors n lo hi Mz (proj1 Wz) Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en & last & hash & root & Visit & C & Db & Hash & Owned & Decode & bs & Forest & Pointer).
exists tab,z,finish,en,last,hash,root.
split;[exact Init|split;[exact Rest|split]].
- exact(proj1(mapped_preserved _ _ _ _ Init Mz)).
- split;[exact Visit|split;[exact C|split;[exact Db|split;[exact Hash|split;[exact Owned|split;[exact Decode|]]]]]].
assert(DbLow:sourceBase<=w2n tab)by exact(proj1 TabRange).
assert(RowsLow:0<n ->sourceBase<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
assert(RowsFit:w2n descriptors+16*n<=w2n hp)by lia.
assert(SiTab:w2n si<=w2n tab)by lia.
assert(SiRows:0<n ->w2n si<=w2n descriptors)by(intro Positive;specialize(Older Positive);lia).
destruct(returned_state_setup_protects_registered_database z finish hp tab descriptors(w2n si)n lo hi
Mz (proj1 Wz) Hp (proj2 HpRange) InputBase SiTab SiRows RowsFit Owner2 Init)as(Registry & Protect).
exists hp,bs;exact(conj Forest(conj Pointer(conj Registry(conj RowsFit(conj DbLow(conj RowsLow Protect)))))).
Qed.
End Qzc68.

Module Qzc69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qz5 Qz3 Qz1 Qz46 Qz70 Qz191 Qz195 Qz159 Qz3e Qz7f Qz7e Qz17 Qz4b Qz464 Qz123 Qz757 Qz758 Qz759 Qz75a Qz746 Qz31 Qz465 Qz60 Qz1b Qz3d Qz387 Qz4be Qz19b Qz76f Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz76b Qz51 Qz782 Qz781 Qz783 Qz191 Qza5 Qz8c Qz49 Qz3c.
Import Qz63 Qz76c Qz76d Qz2ff Qz2a0 Qz123 Qz778 Qz4b Qz4d Qz162.
Import Qz29f Qzdb Qz76e Qz769 Qz767 Qz19d Qz46 Qz1c1 Qz75f Qz75e.
Import Qz60 Qz76f.
Import Qz794 Qz8de Qz7ae Qz793 Qz812 Qz8f0 Qz8ef.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz8f1 Qz787 Qz770 Qze8 Qze Qz786 Qz778 Qz1a0.
Import Qz8f2 Qz78a Qz789 Qz788 Qz18b Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qzbd5 Qz7b2 Qz790 Qz791 Qz78f Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431 Qz7b7 Qz7b6 Qz2f5 Qz2a5 Qz1b.
Import Qzbd6 Qzbd7 Qz7c8 Qz74c Qz8ef Qz805 Qz7dd Qz7c6 Qz72 Qz40a.
Local Opaque guestAst evaluate_decls.
Import Qzbd8 Qz7b5 Qz7b4 Qz7b3.
Import Qzbdb Qz400 Qz436 Qz5f.
Import Qzbe0 Qz890 Qz2f5 Qz2a0.
Import Qzbf9 Qzbf3 Qzbfa Qzbfb Qz99b Qz891 Qz798.
Import Qzc19 Qzc1d Qzc1c Qzc26 Qzc27 Qzc28 Qz9b3 Qz99a Qz9a6 Qzc16 Qzc68 Qzc14 Qzc66 Qzc3f Qz89a Qzc3e Qzc62.
Theorem initialized_setup_descriptors_with_registry input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\decoded_tx_descriptors u pl fin /\
(exists lo ws bs,sourceBase<=lo /\block_witness_forest u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab /\owned_witness_database u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws /\sourceBase<=w2n tab /\(0<count ->sourceBase<=w2n arr) /\
protected_registered_database u ws tab arr (w2n si)count lo(w2n si) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1d.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_decodes_registered_witness db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(transport_decoded_descriptors b u pl fin fin Desc (N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros hash_ptr Binding.
change(FLOOKUP(globals(startup_mpt_state(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord hash_ptr))in Binding.
rewrite OutStart in Binding;injection Binding as <-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.

Theorem initialized_setup_descriptors_with_witness input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\decoded_tx_descriptors u pl fin /\
(exists lo ws bs,sourceBase<=lo /\block_witness_forest u ws bs lo(w2n si)).
Proof.
intros D start At.
destruct(initialized_setup_descriptors_with_registry input ctxt s0 k u D At)
as(si & pl & fin & key & Si & Pl & Obj & Span & Key & Front & Room & Alloc & Desc & lo & ws & bs & Base & Forest & Registry).
exists si,pl,fin,key;repeat first[assumption|split].
exists lo,ws,bs;exact(conj Base Forest).
Qed.

Import Qzb8f.
Definition initialized_descriptor_geometry {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\raw_descriptor_values s arr hp n.

Theorem initialized_setup_descriptors input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1d.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\initialized_descriptor_geometry u pl fin.
Proof.
intros D start At.
destruct(initialized_setup_descriptors_with_witness input ctxt s0 k u D At)
as(si & pl & fin & key & Si & Pl & Obj & Span & Key & Front & Room & Alloc & Desc & _).
destruct Desc as(Size & arr & n & Pa & Nu & N & Order & Fit & [Raw Bounds]).
exists si,pl,fin,key;repeat first[assumption|split];exists arr,n;repeat first[assumption|split].
Qed.
End Qzc69.

Module Qzc6a.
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
Import Qz74e.
Import Qz74f Qz58.

Import Qz750 Qz751 Qz752 Qz1a0.
Import Qz2a0 Qz70.
Import Qz753.
Import Qz384.
Import Qz754 Qz29f.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz755 Qz243.
Import Qz123 Qz464 Qz52 Qz33e Qz341 Qz342.

Import Qz3d Qz46 Qz70.
Import Qz31 Qz757 Qz758 Qz746.
Import Qz759 Qz465.
Import Qz75a Qz49.
Import Qz75d Qz75e Qz180 Qza5.
Import Qz75f Qz760 Qz75c.
Import Qz762.
Import Qz767 Qz768.
Import Qz769.
Import Qz76a.
Import Qz76c Qz76b.
Import Qz76d.
Import Qz76e Qz763.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz76f Qz770 Qze8 Qze Qz12e.
Import Qz785 Qz781 Qz786 Qz778.
Import Qz787 Qz789 Qz788 Qz18b.
Import Qz78a Qz6e9 Qza Qz1ce Qz9 Qza1.
Import Qz78b Qz790 Qz791 Qz78c Qz78d Qz22 Qz437 Qz1db Qz230 Qz6ed Qz431.
Import Qz7b2 Qz7b5 Qz792 Qz7b3 Qz7b4 Qz5dc Qz5db Qz78e Qz5dd Qz31a Qz317 Qz318 Qz316.
Import Qz7b6 Qz78f Qzb1.
Import Qz7c5 Qz43c Qz5da Qz4d1 Qz7c6.
Import Qz7c8.
Import Qz7c9 Qz1c.
Import Qz7cf Qz7bc Qz7b7.
Import Qz19f Qz7b8 Qz7ba Qz7c3.
Import Qz7d3 Qz7cc Qz7ce Qz7c7 Qz7d2.
Import Qz7d4 Qz7d5.
Import Qz7d6.
Import Qz7d7.
Import Qz7d8 Qz3d Qz33d.
Import Qz7d9 Qz7bd Qz6 Qz31.
Import Qz7db Qz7dc Qz7de Qz7dd.
Import Qz7df.
Import Qz7e2 Qz75e.
Import Qzd Qz763 Qz764 Qz765.

Import Qz7e4 Qz387 Qz8c.
Import Qz7e5 Qz766.
Import Qz37f Qz4c Qz771.
Import Qz7e3 Qz7e6.
Import Qz7e7.
Import Qz7e8.
Import Qz7e9 Qz7ea Qz776.
Import Qz7eb Qz772.
Import Qz7ec.
Import Qz7ed Qz7dd Qz7ef.
Import Qz7f0.
Import Qz7f1 Qz7f2.
Import Qz7f3.
Import Qz7f4 Qz7de.
Import Qz7f5.
Import Qz7d4.
Import Qz7f6 Qz7f7.
Import Qz7f8.
Import Qz7da Qz7d9 Qz7b Qzc Qz10.
Import Qz7f9 Qz7d8.
Import Qz7fa Qz29f Qzdb Qz60 Qz6f2 Qz61.
Definition nonempty_tx_guard:exp 64:=Cmp Less (Var Local(strlit "i"))(Var Local(strlit "ntx")).
Definition reject_empty_tx:prog 64:=If(Cmp Equal (panLang.Load One tx_len_addr)(panLang.Const(n2w 0)))
(Raise(strlit "BlockErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition nonempty_tx_step:prog 64:=Seq reject_empty_tx (Assign Local(strlit "i")(Op Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition nonempty_tx_scan:prog 64:=While nonempty_tx_guard nonempty_tx_step.
Definition positive_tx_lengths {F}(s:state 64 F)arr n:=
forall j,j<n ->exists w,memory s(tx_length_cell arr j)=Word w /\ w<>n2w 0.
Lemma nonempty_tx_guard_value {F}(s:state 64 F)i n:i<=n ->n<9223372036854775808 ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "ntx")(n2w n) ->
eval s nonempty_tx_guard=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I K;cbn [nonempty_tx_guard eval];rewrite I,K;cbn [word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia || reflexivity.
Qed.
Lemma nonempty_tx_row {F}(s t:state 64 F)arr i:
has_word s(strlit "txs")arr ->has_word s(strlit "i")(n2w i) ->evaluate(nonempty_tx_step,s)=(None,t) ->
exists w,memory s(tx_length_cell arr i)=Word w /\w<>n2w 0 /\t=set_var(strlit "i")(ValWord(n2w(i+1)))s.
Proof.
intros A I E;destruct(seq_done _ _ _ _ E)as(u & Check & Inc).
unfold reject_empty_tx in Check;rewrite evaluate_eqn in Check;cbn [evaluate_body] in Check.
assert(U:forall e:exp 64,eval s(Cmp Equal e (panLang.Const(n2w 0)))=
match eval s e with Some(Val(Word w))=>Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0))|_=>None end).
{ intro e;cbn [eval];destruct(eval s e)as[[[w]| |]|];reflexivity. }
rewrite U in Check.
destruct(eval s(panLang.Load One tx_len_addr))as[v|]eqn:R;[|discriminate Check].
destruct(scalar_load_word _ _ _ R)as(w & ->);cbn [ValWord word_cmp]in Check.
destruct(bool_decide(w=n2w 0))eqn:Z.
- change(evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 4)),s)=(None,u))in Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval]in Check;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));repeat match type of Check with context[if ?b then _ else _]=>destruct b eqn:? end;discriminate Check.
- change(evaluate(panLang.Skip,s)=(None,u))in Check;rewrite evaluate_eqn in Check;injection Check as <-.
exists w;split;[exact(read_cell_word _ _ _ _ (tx_len_address s arr i A I) R)|split;[intro Eq;subst w;discriminate Z|]].
destruct(assignment_state _ _ _ _ Inc)as(val & Read & ->);cbn [eval extra.OPT_MMAP]in Read;rewrite I in Read;injection Read as <-;rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Theorem normal_nonempty_tx_scan {F}(s t:state 64 F)arr n:
n<9223372036854775808 ->has_word s(strlit "txs")arr ->has_word s(strlit "ntx")(n2w n) ->has_word s(strlit "i")(n2w 0) ->
evaluate(nonempty_tx_scan,s)=(None,t) ->positive_tx_lengths t arr n /\memory t=memory s.
Proof.
intros Cap;assert(All:forall fuel st i,clock st=fuel ->i<=n ->has_word st(strlit "txs")arr ->has_word st(strlit "ntx")(n2w n) ->has_word st(strlit "i")(n2w i) ->
positive_tx_lengths st arr i ->evaluate(nonempty_tx_scan,st)=(None,t) ->positive_tx_lengths t arr n /\memory t=memory st).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st i <- Le A K I Prior E.
unfold nonempty_tx_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(nonempty_tx_guard_value st i n Le Cap I K)in E.
destruct(N.ltb_spec i n)as[Less|Done].
- cbn [ValWord bool_decide]in E;destruct(clock st=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(nonempty_tx_step,dec_clock st))as[[o|]u]eqn:Row;[pose proof(byte_flow_sound nonempty_tx_step eq_refl _ _ _ Row)as Fw;destruct o;try contradiction;discriminate E|].
destruct(nonempty_tx_row (dec_clock st)u arr i A I Row)as(w & Cell & Nz & ->).
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock st))in *.
apply(IH (clock next) ltac:(change(clock st-1<clock st);lia) next (i+1) eq_refl ltac:(lia)).
+ unfold has_word,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
+ unfold has_word,next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
+ reflexivity.
+ intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists w;auto|exact(Prior j ltac:(lia))].
+ exact E.
- assert(i=n)by lia;subst i;injection E as <-;auto. }
intros A K I E;exact(All(clock s)s 0 eq_refl (N.le_0_l _) A K I ltac:(intros j J;lia) E).
Qed.
End Qzc6a.

Module Qzc6b.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzbe1 Qzbe2 Qz80d Qz761 Qz80e Qz8e6 Qz7fa Qz162 Qz40a Qz80a.
Import Qzc6a Qzb90 Qzb8f.
Theorem validate_scanned_descriptors {F}(before after:state 64 F)arr h next n:
raw_descriptor_values before arr h n ->positive_tx_lengths after arr n ->
w2n h<=w2n next ->w2n arr+16*n<=w2n next ->
(forall j,j<n ->memory after(arr+n2w(16*j))%w=memory before(arr+n2w(16*j))%w /\memory after(tx_length_cell arr j)=memory before(tx_length_cell arr j)) ->
indexed_descriptor_values after arr next n.
Proof.
intros Raw Positive Grow Room Words j J;destruct(Raw j J)as(ptr & len & P & L & V);destruct(Positive j J)as(w & Cell & Nz);destruct(Words j J)as(Pj & Lj).
rewrite Lj,L in Cell;injection Cell as <-;exists ptr,len;rewrite Pj,Lj;exact(conj P(conj L(conj(indexed_values_raise h next ptr len Grow V)Nz))).
Qed.
End Qzc6b.

Module Qzc6c.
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
Import Qz9e2 Qz46b Qz996 Qz9e3 Qz9b5.
Example block_pointer_after_init:
forallb(Qz2f5.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz9e4 Qz9c4 Qz3e Qz4da Qz52 Qz99f Qz194 Qz9a8 Qz9bf Qz50 Qz51 Qz9b3 Qz317 Qz31 Qz19d.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qzc6a Qz1 Qz30c Qz29f Qzdb.
Definition checked_header_scan:=Seq panLang.Skip
(Dec(strlit "txs")One(panLang.Load One(increment(strlit "pl")(n2w 32)))
(Dec(strlit "ntx")One(panLang.Load One(increment(strlit "pl")(n2w 40)))
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq nonempty_tx_scan(Seq panLang.Skip header_binding))))).
Example checked_header_scan_shape:initialized_attempt_tail=checked_header_scan.
Proof. reflexivity. Qed.
Lemma system_scan_sequence {F} p q (s sys:state 64 F):
system_body_marker(Seq p q)=false ->excludes_site system_body_marker(fun _=>false)p=true ->
code s=guest_table ->reached(Seq p q)s system_body sys ->
exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t /\reached q t system_body sys.
Proof.
intros Off Ex C Visit;destruct(reach_first _ _ _ _ Visit)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:system_body_marker system_body=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach system_body_marker(fun _=>false) ltac:(vm_compute;reflexivity) _ _ _ _ C Ex Sub);discriminate|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma system_scan_binding {F} k e p (s sys:state 64 F):
system_body_marker(Dec k One e p)=false ->reached(Dec k One e p)s system_body sys ->
exists v,eval s e=Some v /\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)system_body sys.
Proof.
intros Off Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(r & st & Edge & Sub)].
{ assert(Bad:system_body_marker system_body=true)by reflexivity;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem system_scan_validates_header_layout {F}(s sys:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->reached initialized_attempt_tail s system_body sys ->
exists h,reached initialized_attempt_tail s header_binding h /\reached header_binding h system_body sys /\positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl C Path)as(s1 & Skip & R1 & P1)end;rewrite evaluate_eqn in Skip;injection Skip as <-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P1)as(v & Read & R2 & P2)end.
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P2)as(v & ReadN & R3 & P3)end.
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(system_scan_binding k e b st sys eq_refl P3)as(v & [= <-] & R4 & P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in * end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl C P4)as(mid & Scan & R5 & Suffix)end.
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(system_scan_sequence a b st sys eq_refl eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) Suffix)as(h & Final & R6 & End)end;rewrite evaluate_eqn in Final;injection Final as <-.
exists mid;split;[rewrite checked_header_scan_shape;unfold checked_header_scan;eapply reached_trans;[exact R1|];eapply reached_trans;[exact R2|];eapply reached_trans;[exact R3|];eapply reached_trans;[exact R4|];eapply reached_trans;[exact R5|exact R6]|].
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc6c.

Module Qzc6d.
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
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qzc69 Qzbf3 Qzc6b Qzc6c Qz99a Qzc6a.
Theorem initialized_header_descriptor_binding input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr si pl arr n,reached Qz1d.entry_call start header_binding h /\
reached header_binding h (function_body guestFn_process_unchecked_system_transaction) sys /\
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(system_scan_validates_header_layout st sys pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
exists h,hdr,si,pl,arr,n;split;[exact(reached_trans _ _ _ _ _ _ Reach Here)|split;[exact Rest|split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]]]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qzc6d.

Module Qzc6e.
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
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Theorem returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists u last,reached payload_header_body en after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\sponge_block_table u hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(returning_header_transaction_table input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)as(b & end_ & wd & To & Phase & W & Low & Fit & Floor & Tab).
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,Phase in Cut;cbn[snd]in Cut.
destruct(returning_withdrawals_table input ctxt s0 k b end_ hdr wd ret lower D (reached_trans _ _ _ _ _ _ Site To)Floor W Low ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved Phase ltac:(lia))as(u & last & Next & End & Credit & Final).
exists u,last;split;[exact(reached_trans _ _ _ _ _ _ To Next)|auto].
Qed.
End Qzc6e.

Module Qzc6f.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz384.
Import Qzb50 Qzb30 Qzb2d.
Definition hash_suffix_mark(p:prog 64):=match p with
| Seq(panLang.Call(Some(None,None)) f _) _=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Example early_hash_suffix_exclusion:forallb(excluded_entry hash_suffix_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_hash_suffix {F} a b(s u:state 64 F):code s=guest_table ->hash_suffix_mark(Seq a b)=false ->excludes_site hash_suffix_mark early_calls a=true ->
reached(Seq a b)s after_request_encoding u ->exists t,evaluate(a,s)=(None,t) /\reached b t after_request_encoding u.
Proof.
intros C NotHere Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)].
{ rewrite Eq in NotHere;discriminate NotHere. }
inversion Edge;subst;[pose proof(excluded_reach _ _ early_hash_suffix_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem request_hash_sha_globals {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1d.entry_call s after_request_encoding u ->
sha_globals u sha_state_address sha_pad_address.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
exact(fixed_sha_runtime entry a b M Base Mem Sha _ u T2).
Qed.
End Qzc6f.

Module Qzc70.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz5dc Qz5db.
Import Qz384.
Import Qzb50 Qzb30 Qzb2d.
Import Qzc6f Qz400 Qz436.
Theorem request_hash_keccak_layout {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz1d.entry_call s after_request_encoding u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x after_request_encoding u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
destruct(before_hash_suffix first_initializer _ entry u (proj1 M) eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;change(code a=code entry)in Ca.
destruct(before_hash_suffix sha_start _ a u (eq_trans Ca(proj1 M)) eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_hash_suffix sponge_start _ b u (eq_trans Cb(proj1 M)) eq_refl eq_refl T2)as(c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qzc70.

Module Qzc71.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb38 Qzb3e Qzb50 Qzb1a Qza14 Qz384 Qz191 Qzb19 Qz2f4 Qz7e.
Definition header_hash_marker(p:prog 64):=match p with
|Seq(Call(Some(None,None))f(RField 0 _::_))_=>bool_decide(f=strlit "compute_requests_hash")|_=>false end.
Definition digest_keys:=map strlit ["rh";"bh";"h"].
Example header_hash_spine:
forallb(excluded_entry header_hash_marker header_trie_leaf)(functions guestAst)=true /\
checked_spine header_hash_marker header_trie_leaf payload_header_body=true /\
checked_spine header_hash_marker header_trie_leaf indexed_transactions=true /\
forallb(fun key=>spine_slot header_hash_marker key indexed_transactions)digest_keys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_hash_caller_slots {F}(pre u:state 64 F):
mapped pre ->reached indexed_transactions pre after_request_encoding u ->same_slots digest_keys pre u.
Proof.
intros M P;destruct header_hash_spine as(Closed & _ & Spine & Keys).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed indexed_transactions Spine pre u after_request_encoding (proj1 M) P eq_refl)as Path.
intros key In;apply(spine_slot_sound _ _ _ _ _ _ Path);rewrite forallb_forall in Keys;exact(Keys key In).
Qed.
End Qzc71.

Module Qzc72.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qz9ed Qz400 Qz6a3 Qz191 ProtectedGlobal Qz2a5 Qz29e Qz8c.
Definition header_keccak_args:list(exp 64):=[header_load(strlit "pl")64;header_load(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).
Theorem header_final_keccak_table {F}(s t:state 64 F) hdr dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\sponge_block_table t hdr.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Low Fit Table E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|change(sponge_block_table u hdr);apply(sponge_block_table_frame s u hdr hdr Table(N.le_refl _))].
- exact(full_globals_sound (strlit "bs") _ (@preserves_key_sound F _ 6) (discard "keccak256" header_keccak_args) eq_refl s u None (proj1 M) Hash).
- exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a Above Before;eapply(keccak_preserves_low_cell s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n a (proj1 M) St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
End Qzc72.

Module Qzc73.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb3e Qzc72 Qzb50 Qz400 Qz9ed Qz162.
Theorem header_hash_suffix {F}(s t:state 64 F) base hp n rh bh hdr ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->sponge_block_table s hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\sponge_block_table t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Table E.
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(header_request_hash_call s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Table Hash)as(G & Tu).
pose proof(discard_call_locals _ _ _ _ Hash)as L.
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite L;exact B).
assert(LayoutU:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_table u t hdr bh ret (mapped_preserved _ _ _ _ Hash M) LayoutU Bu Blow Bfit Tu End)as(K & T);rewrite L in K;auto.
Qed.
End Qzc73.

Module Qzc74.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.

Import Qza02 Qz19f.
Import Qza14 Qza05 Qz191 Qza15 Qza0a Qz384 Qz2ff.
Import Qzb19 Qzb18 Qzb1a.
Definition digest_key(which:bool):=if which then strlit "rh" else strlit "bh".
Definition digest_binding which (p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=digest_key which /\ f=strlit "alloc")|_=>false end.
Definition digest_body which:=match prefix_target (digest_binding which) [] byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition digest_allocation which:=DecCall(digest_key which)One(strlit "alloc")[panLang.Const(n2w 32)](digest_body which).
Example digest_steps which:prefix_target (digest_binding which) [] byte_tail=Some (digest_allocation which) /\
prefix_target at_tx_trie [digest_key which] (digest_body which)=Some indexed_transactions /\
forallb(excluded_entry (digest_binding which) writer_family)(functions guestAst)=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem header_late_digest_buffer {F} which(s t:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached payload_header_body s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\has_word pre(digest_key which)dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run;destruct(digest_steps which) as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ (digest_binding which) Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity.
Qed.
Theorem late_digest_at_transaction_trie {F} which(s t pre:state 64 F)hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->reached payload_header_body s indexed_transactions pre ->
exists dst,has_word pre(digest_key which)dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M Hp Cap E Site.
destruct(header_late_digest_buffer which s t hdr ret M Hp Cap E)as(p & last & dst & At & Tail & Facts).
assert(U:p=pre)by(eapply(spine_site_unique at_tx_trie header_trie_leaf (proj1 header_trie_single_site) payload_header_body s p pre indexed_transactions (proj2 header_trie_single_site)(proj1 M) eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qzc74.

Module Qzc75.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qzb18.
Import Qzb35 Qzb1a.
Import Qza15 Qz60f Qz29e Qzb34 Qzb4d Qzb49 Qzb50 Qzc6f Qzc70 Qzc71 Qzc73 Qzc74 Qzb19 Qz321 Qz9ff Qz921 Qz191.
Theorem returning_header_with_request_table input ctxt s0 k en fin hdr ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre post,reached payload_header_body en indexed_transactions pre /\reached indexed_transactions pre after_header_trie post /\
((exists u,reached payload_header_body en after_request_encoding u /\sponge_block_table u hdr) \/ ((eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w 0)) /\eval post(header_load(strlit "pl")56)=Some(ValWord(n2w 0))) \/
(unpaired_releases_from Qz1d.entry_call start lower /\saved_pair_words Qz1d.entry_call start lower /\
(forall h,w2n hdr<=w2n h ->indexed_finish_inputs start h hdr lower))) ->sponge_block_table fin hdr).
Proof.
intros D start Site Ptr Upper Table Run Clock;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) Site)as Layout.
destruct(payload_copy_block_table en fin ret hdr _ _ Me Ptr Upper Table Layout Run)as(p & z & At & Tail & Key & Row).
pose proof(header_copy_heap_floor en p (w2n hdr) (proj1 Me) ltac:(exists hdr;split;[exact Ptr|lia]) At)as Floor.
destruct(block_table_at_indexed_transactions p z hdr ret (path_mapped _ _ _ _ Me At) Key Upper Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Ptr Upper Run To)as(dst & Dest & Low & End32).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Ptr Upper Run To)as(wd & W & WL & WF).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Pre.
pose proof(reached_return_time _ _ _ _ To)as Ct;rewrite Run,End in Ct;cbn[snd]in Ct.
destruct(header_transaction_phase input ctxt s0 k pre last hdr dst wd ret lower D Pre End Credit T Dest Low End32 W ltac:(lia))
as(post & A & B & Wpost & Fpost & Empty & Filled).
pose proof(reached_trans _ _ _ _ _ _ Pre A)as Post.
destruct(returning_withdrawals_trie input ctxt s0 k post last hdr wd ret D Post Fpost Wpost WL ltac:(pose proof(w2n_lt heap_limit);lia) B)
as(b & lastb & Hit & Phase & Fb & Transfer).
pose proof(reached_trans _ _ _ _ _ _ Post Hit)as Bs.
destruct(reached_request_hash b lastb hdr ret (path_mapped _ _ _ _ M Bs) Fb Phase)
as(base & hp & n & u & lastu & HitU & U & SmallN & Reqs & Hp & LowBase & Space & Prefix & _ & Keep).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ A Hit)HitU)as PU.
pose proof(header_hash_caller_slots pre u (path_mapped _ _ _ _ M Pre) PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Ptr Upper Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Ptr Upper Run To)as(bh & BH & BL & BF).
assert(Ru:has_word u(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
exists pre,post;split;[exact To|split;[exact A|]];intro Cases.
assert(Tu:sponge_block_table u hdr).
{ destruct Cases as[(v & AtV & Tv)|Cases].
- destruct header_hash_spine as(Closed & Spine & _).
assert(Eq:v=u) by(eapply(spine_site_unique header_hash_marker header_trie_leaf Closed payload_header_body en v u after_request_encoding Spine (proj1 Me) eq_refl);[exact AtV|exact(reached_trans _ _ _ _ _ _ To PU)]).
subst v;exact Tv.
- apply Keep;destruct Cases as[(X & Y)|(Prior & Saved & Inputs)].
+ exact(proj1(Transfer(Empty X))Y).
+ pose proof(Filled Prior Saved(fun h L=>timed_fill_from_finish_inputs start h hdr lower M(declaration_base _ _ _ D) L Prior Saved(Inputs h L)))as Tp.
exact(proj2(Transfer Tp) lower ltac:(lia) Prior Saved Inputs). }
destruct(header_hash_suffix u lastu base hp n rh bh hdr ret (path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u M (declaration_base _ _ _ D) Us)(request_hash_keccak_layout start u M (declaration_base _ _ _ D) Us)
Hp (proj2 Space) Reqs Ru Bu SmallN LowBase (proj1 Space) RL ltac:(pose proof(w2n_lt heap_limit);lia) BL ltac:(pose proof(w2n_lt heap_limit);lia) Prefix Tu U)as(_ & Out).
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u after_request_encoding (proj1 Me) (reached_trans _ _ _ _ _ _ To PU) eq_refl)as Path.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
apply(sponge_block_table_frame lastu fin hdr hdr Out(N.le_refl _));[rewrite G;reflexivity|rewrite(proj2(mapped_preserved _ _ _ _ Run Me)),(proj2(mapped_preserved _ _ _ _ U(path_mapped _ _ _ _ M Us)));reflexivity|intros;rewrite Mem;reflexivity].
Qed.
End Qzc75.

Module Qzc76.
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
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qzc6e Qzc75 Qzb50.
Theorem returning_validated_header_table input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
sponge_block_table fin hdr.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time.
destruct(returning_header_tries_table input ctxt s0 k en fin hdr si pl arr n ret lower D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved Run Time)
as(b & last & To & Phase & Floor & Tb).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site To)as Bs.
destruct(reached_request_hash b last hdr ret (path_mapped _ _ _ _ M Bs) Floor Phase)
as(base & hp & count & u & lastu & Hit & U & Small & Requests & H & Low & Space & Prefix & _ & Keep).
destruct(returning_header_with_request_table input ctxt s0 k en fin hdr ret lower D Site Hp Cap Table Run Time)as(pre & post & _ & _ & Out).
apply Out;left;exists u;split;[exact(reached_trans _ _ _ _ _ _ To Hit)|exact(Keep Tb)].
Qed.
End Qzc76.

Module Qzc77.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.

Import Qza02 Qz384 Qz19f.
Import Qz5da Qz5d9 Qz43b Qza0a.
Theorem returning_marked_heap_floor {F} p(s t:state 64 F) low ret:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Logic.I (N.le_0_l _) Init).
Qed.
Corollary returning_payload_header_floor {F}(s t:state 64 F)low ret:code s=guest_table ->allocated_through low(globals s) ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof. intros C Floor Run;destruct payload_floor_checks as(_ & Marks & Pure & No);exact(returning_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run). Qed.
End Qzc77.

Module Qzc78.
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
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Theorem initialized_validated_header_return input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists h hdr ret fin,reached Qz1d.entry_call start header_binding h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin) in
reached Qz1d.entry_call start constructor_tail out /\reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals out) /\
(forall lower,lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
sponge_block_table out hdr).
Proof.
intros D start Root;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_header_descriptor_binding input ctxt s0 k sys D Root)
as(h & hp & si & pl & arr & n & Site & Path & H & Hi & Table & Si & Obj & PlLo & PlHi & Arr & Count & Bound & Ord & Room & V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h (function_body guestFn_process_unchecked_system_transaction) sys)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mh) Fn L)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body (set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction) sys (proj1 Mh) (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(payload_header_body,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en) in *;exists h,hp,rv,last;
assert(At:reached Qz1d.entry_call start payload_header_body entry) by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]);
assert(S:has_word entry(strlit "si")si)by reflexivity;
split;[exact Site|];split;[eapply reached_child;[exact Site|exact Edge]|];split;[exact Tail|split;[exact(returning_payload_header_floor entry last (w2n hp) rv (proj1 Mh) ltac:(exists hp;split;[exact H|lia]) E)|]];
intros lower Cut Prior Saved;pose proof(path_clock_bound _ _ _ _ Tail) as Cl;change(clock sys<=clock last) in Cl;
exact(returning_validated_header_table input ctxt s0 k entry last hp si pl arr n rv lower D At H Hi Table S Obj PlLo PlHi Arr Count Bound Ord Room V Prior Saved E ltac:(lia)) end.
Qed.
End Qzc78.

Module Qzc79.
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
Import Qz1c7 Qz320 Qz2f4 Qz46b Qz34f Qz46c Qz31c Qz19d Qz1c6 Qz6f Qzf.
Definition decode_binding(p:prog 64):=match p with DecCall k _ f _ (Seq panLang.Skip(Seq(panLang.Call _ g _) _))=>bool_decide(k=strlit "tx")&&bool_decide(f=strlit "decode_transaction")&&bool_decide(g=strlit "process_transaction")|_=>false end.
Definition installed_tx_loop(p:prog 64):=match p with While _ b=>decode_binding b|_=>false end.
Example transaction_loop_origins:
sole_parent decode_binding tx_loop /\
origins_checked installed_tx_loop (immediate_mark installed_tx_loop) no_origin /\
guest_sites(immediate_mark installed_tx_loop) Qz1d.entry_call=[Seq tx_loop tx_loop_tail;tx_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.

Inductive earlier_transactions {F}:state 64 F ->state 64 F ->nat ->Prop:=
| first_transaction s:earlier_transactions s s O
| next_transaction initial prior s j:earlier_transactions initial prior j ->
enters_loop tx_guard prior=true ->evaluate(tx_iteration,dec_clock prior)=(None,s) ->
earlier_transactions initial s (S j).

Theorem reached_loop_prefix {F}(start s:state 64 F):mapped start ->reached Qz1d.entry_call start tx_loop s ->
exists initial j,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial s j.
Proof.
intros M Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct transaction_loop_origins as(_ & (Decl & Parents) & Listed).
destruct(reached_incoming installed_tx_loop (immediate_mark installed_tx_loop) no_origin Decl Parents Qz1d.entry_call start s tx_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Listed in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity).
subst s;exists before,O;split;[exact At|constructor].
- inversion Edge;subst.
assert(Eval:evaluate(tx_iteration,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (tx_iteration_flow _ _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Eval) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Cap.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as(initial & j & First & Prior).
exists initial,(S j);split;[exact First|eapply next_transaction;[exact Prior| |exact Eval]].
unfold enters_loop;match goal with G:eval before tx_guard=Some _ |- _=>rewrite G end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
Qed.
End Qzc79.

Module Qzc7a.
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
Definition tx_dispatch_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Example iteration_dispatch_route:unique_route[binding_tail;seq_second;seq_first]tx_dispatch_mark tx_iteration tx_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem decoder_before_dispatch_path {F}(start u:state 64 F):mapped start ->reached Qz1d.entry_call start tx_call u ->
exists iter ls rv last,reached Qz1d.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz7e.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
globals u=globals last /\memory u=memory last /\memaddrs u=memaddrs last /\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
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
repeat split;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzc7a.

Module Qzc7b.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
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
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Definition transaction_init_observer(p:prog 64):=match p with Seq(panLang.Call _ f []) _=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example tx_init_external:forallb(excluded_entry transaction_init_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example tx_init_after_entry:forallb(excluded_entry transaction_init_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start tx_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena transaction_init_observer start u tx_body 0 tx_init_external tx_init_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qzc7b.

Module Qzc7c.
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
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Definition process_body_mark(p:prog 64):=match p with Seq(panLang.Call _ f [])(Seq(Assign Global k _) _)=>bool_decide(f=strlit "state_fresh_tx") && bool_decide(k=strlit "bal_index")|_=>false end.
Definition process_name(f:mlstring):=bool_decide(f=strlit "process_transaction").
Definition bad_process_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>process_name f &&negb(bool_decide(p=tx_call))|_=>false end.
Example process_entry_origins:
forallb(declaration_origin process_body_mark process_name)(functions guestAst)=true /\
forallb(excluded_entry (disallowed_parent process_body_mark no_origin)(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry bad_process_call(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;try reflexivity;match goal with |-context[?d (?left = ?right)] => let P := constr:(left = right) in destruct (d P);[reflexivity|congruence] end. Qed.
Lemma only_process_call p args:calls_here p (strlit "process_transaction") args ->
bad_process_call p=false ->p=tx_call /\args=[loc "tx";loc "i"].
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> <-] Check;
unfold bad_process_call,process_name in Check;change(bool_decide(strlit "process_transaction"=strlit "process_transaction")) with true in Check;rewrite Bool.andb_true_l in Check;
apply Bool.negb_false_iff in Check;apply bool_decide_spec in Check;first [discriminate Check|split;[exact Check|injection Check;auto]].
Qed.
Theorem reached_transaction_caller_edge {F}(start en:state 64 F):mapped start ->
reached Qz1d.entry_call start tx_body en ->
exists u,reached Qz1d.entry_call start tx_call u /\child_run tx_call u tx_body en /\
globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "index")=FLOOKUP(locals u)(strlit "i").
Proof.
intros M Site;destruct process_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming process_body_mark no_origin process_name Decl Parents Qz1d.entry_call start en tx_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach bad_process_call (fun _=>true) Calls Qz1d.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_process_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[exact Edge|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "tx")) as[tx|] in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "i")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Ix;reflexivity.
Qed.
End Qzc7c.

Module Qzc7d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c7 Qz1c8 Qz31 Qz2 Qz1 Qzf Qz5 Qz3 Qz4b Qz195.
Open Scope N_scope.

Lemma tx_guard_value {F} (s:state 64 F) i n :
has_word s (strlit "i") i -> has_word s (strlit "ntx") n ->
eval s tx_guard=Some(ValWord(if Z.ltb (Zs i) (Zs n) then n2w 1 else n2w 0)).
Proof.
intros I Ntx;unfold tx_guard,loc;cbn [eval];rewrite I,Ntx;cbn [word_cmp ValWord];rewrite word_lt_Zs;
destruct (Z.ltb _ _);reflexivity.
Qed.
Theorem trace_count_exact {F} (s t:state 64 F) ds js i n :
block_transactions s t ds js -> has_word s (strlit "i") i -> has_word s (strlit "ntx") n ->
N.of_nat(List.length ds)=signed_index n-signed_index i.
Proof.
intro Trace;revert i;induction Trace;intros i I Ntx;
pose proof(tx_guard_value _ _ _ I Ntx) as G;
pose proof(signed_index_Z i);pose proof(signed_index_Z n).
- rewrite G in H;destruct (Z.ltb_spec (Zs i) (Zs n));[discriminate H|cbn;lia].
- unfold enters_loop in H;rewrite G in H;destruct (Z.ltb_spec (Zs i) (Zs n));[|discriminate H].
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock s) i I) as A.
pose proof(nested_stride_sound (strlit "ntx") tx_iteration 0 eq_refl (dec_clock s) n Ntx) as B.
rewrite H0 in A,B;rewrite (proj1 WORD_ADD_0) in B.
specialize(IHTrace _ A B).
assert (Cap:signed_index n<dimword 64) by (apply N.mod_lt;discriminate).
rewrite (signed_index_step i 1 (signed_index n)) in IHTrace by lia.
cbn [List.length];rewrite Nat2N.inj_succ;lia.
Qed.

Definition array_bytes (n:word 64) := (n*n2w 16+n2w 16)%w.





(** A returning loop that started at zero rules out wraparound of a positive
    transaction count in the allocation expression. A negative signed count
    produces an empty trace. *)
End Qzc7d.

Module Qzc7e.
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
Import SourceSemantics.
Import Qzc7d Qz1c7 Qz1c8 Qz194 Qz191 Qz7e Qz19b Qz7f Qz4d Qz4b Qz162 Qz15d Qz63 Qz3 Qz1 Qz5 Qz195 Qz1a3 Qzc Qz10 Qz17.
Open Scope N_scope.
Local Opaque guest_table evaluate.
(** Both array allocations use the declared transaction count. *)
Definition count_bytes:exp 64:=Op Add [Panop Mul [loc "ntx";Const(n2w 16)];Const(n2w 16)].
Definition receipt_tail:=match find_binding (strlit "rcs") block_body with
| Some(DecCall _ _ _ _ q)=>q | _=>Skip end.
Definition receipt_alloc:=DecCall(strlit "rcs") One (strlit "alloc") [count_bytes] receipt_tail.
Definition tx_store:=Store (Op Add [Var Global(strlit "bo");Const(n2w 24)]) (loc "txs").


Definition bind_key key (p:prog 64):=match p with DecCall k _ _ _ _ =>bool_decide(k=key)|_=>false end.


Definition index_site:=Dec(strlit "i") One (Const(n2w 0)) (Seq tx_loop tx_loop_tail).




Lemma count_bytes_read {F} (s:state 64 F) vs :
extra.OPT_MMAP (eval s) [count_bytes]=Some vs ->
exists n,has_word s (strlit "ntx") n /\ vs=[ValWord(array_bytes n)].
Proof.
cbn [extra.OPT_MMAP count_bytes eval loc];destruct(FLOOKUP (locals s) (strlit "ntx")) as [[[w]|fs|nm fs]|] eqn:L;try discriminate.
intros [= <-];exists w;split;[exact L|].
change ([ValWord((w*n2w 16)+(n2w 16+n2w 0))%w]=[ValWord(array_bytes w)]).
unfold array_bytes;rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.



Import Qz49.
End Qzc7e.

Module Qzc7f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6 Qz1a3.
Open Scope N_scope.
Definition block_tx_spine(p:prog 64):=match p with Seq loop _=>installed_tx_loop loop|_=>false end.
Example txn_zero_origin:sole_parent block_tx_spine index_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_first_ordinal {F}(start s:state 64 F):mapped start ->
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)s ->has_word s(strlit "i")(n2w 0).
Proof.
intros M At;destruct(recover_sole_parent _ _ _ _ _ txn_zero_origin (proj1 M) At eq_refl) as(x & _ & Edge).
unfold index_site in Edge;inversion Edge;subst.
match goal with C:eval _ (Const _) = Some _ |- _=>injection C as <- end.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma prefix_ordinal {F}(s t:state 64 F) j:earlier_transactions s t j ->
has_word s(strlit "i")(n2w 0) ->has_word t(strlit "i")(n2w(N.of_nat j)).
Proof.
intro P;induction P;intro I;[exact I|].
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock prior)(n2w(N.of_nat j)) (IHP I)) as A.
rewrite H0,word_add_n2w in A;rewrite Nat2N.inj_succ;replace(N.succ(N.of_nat j)) with (N.of_nat j+1) by lia;exact A.
Qed.
Lemma prefix_rank {F}(s t:state 64 F) j:earlier_transactions s t j ->memaddrs s=ordinaryDomain ->
memaddrs t=ordinaryDomain /\N.of_nat j+transaction_rank t<=transaction_rank s.
Proof.
intro P;induction P;intro D;[split;[exact D|lia]|].
destruct(IHP D) as(Dp & Bound);pose proof(transaction_rank_step prior s Dp H0) as Step.
split;[exact(eq_trans(proj1(evaluate_invariants _ _ _ _ H0)) Dp)|rewrite Nat2N.inj_succ;lia].
Qed.
Lemma prefix_loop_path {F}(s t:state 64 F) j:earlier_transactions s t j ->reached tx_loop s tx_loop t.
Proof.
intro P;induction P as[st|initial prior finish j Past IH H H0];[apply reached_root|].
unfold enters_loop in H;destruct(eval prior tx_guard)as[[[w]| | ]|]eqn:E;try discriminate H.
apply andb_true_iff in H as(Nz & Tick);apply negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(W:w<>n2w 0)by(intro Eq;subst;discriminate Nz).
eapply reached_child;[exact IH|eapply while_next_run;[exact E|exact W|exact Tick|exact H0|now left]].
Qed.
Theorem reached_transaction_history_path {F}(start en:state 64 F):mapped start ->reached Qz1d.entry_call start tx_body en ->
exists initial head j ls rv last,
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail) initial /\reached (Seq tx_loop tx_loop_tail)initial tx_body en /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
Qz7e.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M Site;destruct(reached_transaction_caller_edge start en M Site) as(u & Dispatch & CallEdge & G & Mem & Dom & Index).
destruct(decoder_before_dispatch_path start u M Dispatch) as(iter & ls & rv & last & At & DispatchPath & Call & Run & G2 & Mem2 & Dom2 & I).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins) (proj1 M) At eq_refl) as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop) as(initial & j & Init & Earlier).
pose proof(prefix_ordinal _ _ _ Earlier (reached_first_ordinal _ _ M Init)) as Ordinal.
destruct(prefix_rank _ _ _ Earlier (proj2(path_mapped _ _ _ _ M Init))) as(_ & Rank).
exists initial,head,j,ls,rv,last;split;[exact Init|split;[|split;[exact Earlier|]]].
{ eapply reached_child;[|exact CallEdge]. eapply reached_trans;[|exact DispatchPath].
eapply reached_child;[|exact Edge]. eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(prefix_loop_path _ _ _ Earlier)]. }
assert(Guard:enters_loop tx_guard head=true).
{ unfold enters_loop;match goal with E:eval head tx_guard=Some _ |- _=>rewrite E end.
apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption]. }
split;[exact Guard|split;[unfold has_word;rewrite Index,I;exact Ordinal|split;[pose proof(transaction_rank_cap initial);lia|]]].
repeat split;try assumption;congruence.
Qed.

Theorem reached_transaction_history {F}(start en:state 64 F):mapped start ->reached Qz1d.entry_call start tx_body en ->
exists initial head j ls rv last,
reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail) initial /\earlier_transactions initial head j /\
enters_loop tx_guard head=true /\
has_word en(strlit "index")(n2w(N.of_nat j)) /\N.of_nat j<=transaction_capacity /\
Qz7e.entry_call (dec_clock head)(strlit "decode_transaction")decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock(dec_clock head)))=(Some(panSem.Return rv),last) /\
globals en=globals last /\memory en=memory last /\memaddrs en=memaddrs last.
Proof.
intros M R;destruct(reached_transaction_history_path start en M R)as(initial & head & j & ls & rv & last & At & _ & Fields).
exists initial,head,j,ls,rv,last;exact(conj At Fields).
Qed.
End Qzc7f.
