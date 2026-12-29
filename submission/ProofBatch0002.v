From Candidate Require Import ProofBatch0000 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.string Require string.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qa0J.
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
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg Qc2.
Local Opaque Yi guestAst.



Import Qa03 QQ Qa06 Qa0 Qa02 QG.
Import SourceSemantics.
Import HostMemory.
Import QN9.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yo7 Y8p.

Import QfG Qat Qa4 Qzn.

Import Qa07 Qaj.

Import QpB Q4g Qa08 Qa09 Q2U QA6 Qa0A Qeg Qa0B Qx3.
Local Transparent Yi guestAst.
Import QtC Qa0E.
Definition count_guard:=Cmp Lower(Var Local(strlit "off")) (Var Local(strlit "len")) :exp 64.
Definition count_body:=match Yh guestFn_rlp_list_count with
|Dec _ _ _(Dec _ _ _(Seq(While _ body)_))=>body|_=>panLang.Skip end.
Definition Ya7l {F} (s:state 64 F) :=Yuv w2n s(strlit "off").
Definition Ya7m {F} :=forall(s u:state 64 F)v r,
mapped s ->eval s count_guard=Some(ValWord v) ->v<>n2w 0 ->
evaluate(count_body,dec_clock s)=(r,u) ->r=None \/r=Some panSem.Continue ->
Ya7l s<Ya7l u.
Lemma Ya7n {F} (s:state 64 F) :Ya7l s<dimword 64.
Proof. unfold Ya7l,Yuv;destruct(FLOOKUP _ _)as[[[w]|a|x a]|];try apply w2n_lt;vm_compute;reflexivity. Qed.
Theorem Ya7o {F} cost:
@Y4e F(strlit "rlp_item_total")cost -> @Ya7m F ->
@Y4e F(strlit "rlp_list_count") ((2+cost)*dimword 64).
Proof.
intros Total Advance. eapply(Ya4e _[(strlit "p",One);(strlit "len",One)] (Yh guestFn_rlp_list_count)One).
- unfold Yi;vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_rlp_list_count body]. apply Ya4d,Ya4d.
replace((2+cost)*dimword 64)with((2+cost)*dimword 64+0)by lia.
apply Ya4c;[|apply Ya4P;intros st _;apply YDQ;reflexivity].
change(@YsN F(While count_guard count_body) ((2+cost)*dimword 64)).
assert(Body:@YsN F count_body(1+cost)).
{ replace(1+cost)with(1+cost+0)by lia. unfold count_body,Yh;cbn[guestFn_rlp_list_count body].
apply Ya4f;[exact Total|apply Ya4P;intros st _;apply YDQ;reflexivity]. }
intros s r t M E good. set(fuel:=fun st:state 64 F=>(2+cost)*(dimword 64-Ya7l st)).
enough(B:clock s<=fuel s+clock t)by(unfold fuel in B;nia).
eapply(Ya6x count_guard count_body mapped fuel);[|exact M|exact E|exact good].
intros st v o u P G nz pos exec nt.
pose proof(Body(dec_clock st)o u P exec nt)as B;cbn[clock dec_clock set_clock]in B.
assert(nonzero:0<dimword 64-Ya7l st)by(pose proof(Ya7n st);lia).
unfold fuel. destruct o as[res|];[destruct res|];try solve[nia].
all:split;[exact(YQ _ _ _ _ exec P)|];
pose proof(Advance _ _ _ _ P G nz exec ltac:(auto))as grows;pose proof(Ya7n u);split;nia.
Qed.
End Qa0J.

Module Qa0K.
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
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg Qc2.
Local Opaque Yi guestAst.



Import Qa03 QQ Qa06 Qa0 Qa02 QG.
Import SourceSemantics.
Import HostMemory.
Import QN9.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yo7 Y8p.

Import QfG Qat Qa4 Qzn.

Import Qa07 Qaj.

Import QpB Q4g Qa08 Qa09 Q2U QA6 Qa0A Qeg Qa0B Qx3.
Local Transparent Yi guestAst.
Import QtC Qa0E Qa0J Qwf.
Local Abbreviation off:= (strlit "off").
Local Abbreviation total:= (strlit "total").
Local Abbreviation count_name:= (strlit "count").
Definition Ya7p:prog 64:=Seq
(Assign Local off(Op Add[Var Local off;Var Local total]))
(Assign Local count_name(Op Add[Var Local count_name;Const(n2w 1)])).
Lemma Ya7q {F} (s:state 64 F)i j x y:
Ya s i x ->Ya s j y ->eval s(Op Add[Var Local i;Var Local j])=Some(ValWord(x+y)%w).
Proof. intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord(x+y)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ya7r {F} (s t:state 64 F)x y r:
Ya s off x ->Ya s total y ->evaluate(Ya7p,s)=(r,t) ->
r=None \/r=Some panSem.Continue ->Ya t off(x+y)%w.
Proof.
intros X Y E ok. unfold Ya7p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite(Ya7q _ _ _ _ _ X Y)in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as<- <-;intuition discriminate].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[match ?e with Some _=>_|None=>_ end] =>destruct e end;[match type of E with context[if ?b then _ else _]=>destruct b end|];injection E as<- <-;try solve[intuition discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ya7s {F} (s:state 64 F)old x:
Ya s off x ->Ya(set_locals(res_var(locals s) (total,old))s)off x.
Proof. intro H;unfold Ya;cbn[set_locals locals res_var];destruct old.
- rewrite FLOOKUP_UPDATE;exact H.
- rewrite DOMSUB_FLOOKUP_NEQ;[exact H|discriminate].
Qed.
Definition Ya7t {F} :=forall paddr rem pc ls sh(s t:state 64 F)value,
mapped s ->lookup_code Yi(strlit "rlp_item_total") [paddr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
exists w,value=ValWord w/\ 0<w2n w/\ w2n w<=w2n rem.
Lemma Ya7u {F} : @Ya7t F -> @Ya7m F.
Proof.
intros Total s u v r M G nz E ok.
destruct(lower_true s off(Var Local(strlit "len"))v G nz)as(x&len&X&L&lt).
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in L.
set(st:=dec_clock s).
change(evaluate(DecCall total One(strlit "rlp_item_total")
[Op Add[Var Local(strlit "p");Var Local off];Op Sub[Var Local(strlit "len");Var Local off]]Ya7p,st)=(r,u))in E.
assert(sub:eval st(Op Sub[Var Local(strlit "len");Var Local off])=Some(ValWord(len-x)%w)).
{ cbn[eval extra.OPT_MMAP];unfold st;cbn[dec_clock set_clock locals];rewrite L,X;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
cbn[extra.OPT_MMAP]in E;rewrite sub in E.
destruct(eval st(Op Add _))as[addr|]eqn:addrE;[|injection E as<- <-;intuition discriminate].
change(code st)with(code s)in E;rewrite(proj1 M)in E.
cbn[OPTION_BIND]in E. destruct(lookup_code Yi(strlit "rlp_item_total") [addr;ValWord(len-x)%w])as[[pc[ls sh]]|]eqn:lookup;[|injection E as<- <-;intuition discriminate].
destruct(clock st=?0);[injection E as<- <-;intuition discriminate|].
rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock st)))as[[res|]endst]eqn:run;
[destruct res|];try solve[injection E as<- <-;intuition discriminate].
match type of run with context[panSem.Return ?ret] =>
destruct(Total addr(len-x)%w pc ls sh(dec_clock st)endst ret M lookup run)as(w& -> &pos&B)end.
match type of E with context[if ?b then _ else _]=>destruct b end;[|injection E as<- <-;intuition discriminate].
match type of E with context[evaluate(Ya7p,?entry)]=>set(t:=entry)in*;destruct(evaluate(Ya7p,t))as[res z]eqn:tail end.
injection E as<- <-.
assert(X':Ya t off x)by(unfold t,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(T':Ya t total w)by(unfold t,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya7r _ _ _ _ _ X' T' tail ok)as post.
change(Ya7l s<Ya7l(set_locals(res_var(locals z) (total,FLOOKUP(locals st)total))z)). unfold Ya7l;rewrite(Yv9 _ _ _ _ X),(Yv9 w2n _ _ _(Ya7s z(FLOOKUP(locals st)total)_ post)).
rewrite word_sub_w2n in B by(apply WORD_LS;lia).
unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt len);lia);lia.
Qed.
End Qa0K.

Module Qa0L.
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
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg Qc2.
Local Opaque Yi guestAst.



Import Qa03 QQ Qa06 Qa0 Qa02 QG.
Import SourceSemantics.
Import HostMemory.
Import QN9.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yo7 Y8p.

Import QfG Qat Qa4 Qzn.

Import Qa07 Qaj.

Import QpB Q4g Qa08 Qa09 Q2U QA6 Qa0A Qeg Qa0B Qx3.
Local Transparent Yi guestAst.
Import QtC Qa0E Qa0J Qwf Qa0K.
Lemma Ya7v:FLOOKUP Yi(strlit "rlp_fail")=
Some([(strlit "code",One)],(Yh guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Lemma Ya7w {F} tag e tail(s t:state 64 F)value:
evaluate(Seq(Raise tag e)tail,s)<>(Some(panSem.Return value),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body]. destruct(FLOOKUP(eshapes s)tag), (eval s e);try discriminate;destruct(_&&_)%bool;discriminate.
Qed.
Lemma Ya7x {F} args(s t:state 64 F)r:
code s=Yi ->evaluate(Call(Some(None,None)) (strlit "rlp_fail")args,s)=(r,t) ->
match r with None|Some(panSem.Return _)=>False|_=>True end.
Proof.
intros C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|intros[= <- <-];exact Logic.I].
rewrite C;unfold lookup_code;rewrite Ya7v;destruct(_&&_)%bool;[|intros[= <- <-];exact Logic.I].
destruct(clock s=?0);[intros[= <- <-];exact Logic.I|];rewrite fix_clock_evaluate.
destruct(evaluate _)as[[res|]u]eqn:B;[destruct res|];try solve[intros[= <- <-];exact Logic.I].
exfalso;eapply Ya7w;exact B.
Qed.
Lemma Ya7y {F} g args tail(s t:state 64 F)value:
code s=Yi ->
evaluate(Seq(If g(Call(Some(None,None)) (strlit "rlp_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|]eqn:G;[|discriminate|discriminate|discriminate].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;split;[reflexivity|exact E].
- destruct(evaluate(Call _ _ _,s))as[r u]eqn:B;pose proof(Ya7x _ _ _ _ C B)as bad.
destruct r as[res|];[destruct res|];try contradiction;discriminate.
Qed.
End Qa0L.

Module Qa0M.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import QN Qa0L.
Open Scope N_scope.

Definition checks {F} (s:state 64 F)p(fall:state 64 F->Prop) (ret:panSem.v 64->Prop) :=
forall r t,evaluate(p,s)=(r,t) ->match r with None=>fall t|Some(panSem.Return v)=>ret v|_=>True end.
Lemma Ya7z {F} s p q fall ret: @checks F s p(fun u=>checks u q fall ret)ret ->checks s(Seq p q)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:U;specialize(P _ _ U);destruct o;[injection E as<- <-;exact P|exact(P _ _ E)]. Qed.
Lemma Ya80 {F} (s:state 64 F)g p q fall ret:
(forall w,eval s g=Some(ValWord w) ->w<>n2w 0 ->checks s p fall ret) ->
(eval s g=Some(ValWord(n2w 0)) ->checks s q fall ret) ->checks s(If g p q)fall ret.
Proof. intros P Q r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;[|injection E as<- <-;exact Logic.I|injection E as<- <-;exact Logic.I|injection E as<- <-;exact Logic.I].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;exact(Q eq_refl _ _ E).
- refine(P w eq_refl _ _ _ E);intro eq;apply(proj2(bool_decide_spec _))in eq;congruence.
Qed.
Lemma Ya81 {F} (s:state 64 F) (fall:state 64 F->Prop) (ret:panSem.v 64->Prop) :fall s ->checks s panLang.Skip fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;injection E as<- <-;exact P. Qed.
Lemma Ya82 {F} (s:state 64 F)args fall ret:code s=Yi ->
checks s(Call(Some(None,None)) (strlit "rlp_fail")args)fall ret.
Proof. intros C r t E;pose proof(Ya7x _ _ _ _ C E);destruct r as[[| | | |v| |]|];contradiction||exact Logic.I. Qed.
Lemma Ya83 {F} (s:state 64 F)e fall(ret:panSem.v 64->Prop) :
(forall v,eval s e=Some v ->ret v) ->checks s(panLang.Return e)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(_<=?_)|];injection E as<- <-;auto. Qed.
Lemma Ya84 {F} (s:state 64 F)name sh e p(fall:state 64 F->Prop)ret:
(forall v,eval s e=Some v ->
checks(set_var name v s)p
(fun t=>fall(set_locals(res_var(locals t) (name,FLOOKUP(locals s)name))t))ret) ->
checks s(Dec name sh e p)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;exact Logic.I].
destruct(bool_decide _);[|injection E as<- <-;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:B. injection E as<- <-.
specialize(P v eq_refl _ _ B);destruct o;exact P.
Qed.
Lemma Ya85 {F} (s:state 64 F)name sh f args p(fall:state 64 F->Prop)ret:
(forall v z,code z=code s ->checks(set_var name v(set_locals(locals s)z))p
(fun t=>fall(set_locals(res_var(locals t) (name,FLOOKUP(locals s)name))t))ret) ->
checks s(DecCall name sh f args p)fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;exact Logic.I].
destruct(lookup_code _ _ _)as[[q[ls rt]]|];[|injection E as<- <-;exact Logic.I].
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as<- <-;exact Logic.I].
destruct(_&&_)%bool;[|injection E as<- <-;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
specialize(P _ _(evaluate_code_invariant _ _ _ _ B)_ _ U);destruct o;exact P.
Qed.
End Qa0M.

Module QlH.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qa0M.
Open Scope N_scope.
Definition Ya86 {F} p:=forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma Ya87 {F} p q: @Ya86 F p -> @Ya86 F q -> @Ya86 F(Seq p q).
Proof. intros P Q s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ _ B)|exact(Q _ _ _ E)]. Qed.
Lemma Ya88 {F} tag e: @Ya86 F(Raise tag e).
Proof. intros s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_&&_)%bool;discriminate. Qed.
Ltac case_evals H:=repeat match type of H with context[eval ?s ?e] =>
destruct(eval s e)as[[[?w]|?fs|?n ?fs]|];try discriminate H end.
Lemma Ya89 {F} op a v: @Ya86 F(ShMemStore op a v).
Proof. intros s t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate.
Qed.
Lemma Ya8A {F} f a b c d: @Ya86 F(ExtCall f a b c d).
Proof. intros s t x E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate.
Qed.
Lemma YMR:FLOOKUP Yi(strlit "trap_with")=
Some([(strlit "code",One)],(Yh guestFn_trap_with,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YOS {F} : @Ya86 F(Yh guestFn_trap_with).
Proof. unfold Yh;cbn[guestFn_trap_with body];repeat apply Ya87;
apply Ya88||apply Ya8A||apply Ya89. Qed.
Local Opaque Yi evaluate.
Lemma Ya8B {F} (s t:state 64 F)args r:code s=Yi ->
evaluate(Call(Some(None,None)) (strlit "trap_with")args,s)=(r,t) ->
match r with None|Some(panSem.Return _)=>False|_=>True end.
Proof.
intros C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|intros[= <- <-];exact Logic.I].
rewrite C;unfold lookup_code;rewrite YMR;destruct(_&&_)%bool;[|intros[= <- <-];exact Logic.I].
destruct(clock s=?0);[intros[= <- <-];exact Logic.I|];rewrite fix_clock_evaluate.
destruct(evaluate _)as[[res|]u]eqn:B;[destruct res|];try solve[intros[= <- <-];exact Logic.I].
exfalso;exact(YOS _ _ _ B).
Qed.
End QlH.

Module QZ.
Import Base Classical.
Import words.
Import lemmas.
Import Qwf Qxq.
Open Scope N_scope.

Definition Ya8C(p:word 64) :=
word_and(p-n2w 24)%w(n2w 0-n2w 8)%w.
Lemma Ya8D p(lower:word 64) :
w2n lower<=w2n p ->24<=w2n(p-lower)%w ->
w2n(Ya8C p)+24<=w2n p.
Proof.
intros L space. rewrite word_sub_w2n in space by(apply WORD_LS;assumption).
assert(sz:w2n(n2w 24:word 64)=24)by reflexivity.
assert(lt24:w2n(n2w 24:word 64)<=w2n p)by lia.
unfold Ya8C,word_and;rewrite w2n_n2w,N.mod_small by
(eapply N.le_lt_trans;[apply N.land_le_l|apply w2n_lt]).
pose proof(N.land_le_l(w2n(p-n2w 24)%w) (w2n(n2w 0-n2w 8:word 64)%w)).
rewrite word_sub_w2n in*by(apply WORD_LS;assumption). lia.
Qed.
Lemma Yq(q:word 64)i:w2n q+i<dimword 64 ->
w2n(q+n2w i)%w=w2n q+i.
Proof. intros B;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia.
rewrite N.mod_small;lia. Qed.
Lemma Ya8E mem mem' floor base limit top outer ends q finish:
frames mem floor base limit top outer ends ->
q<>n2w 0 ->w2n q+16<dimword 64 ->
(ends<>[] ->w2n q+16<floor) ->
(forall a,a<>q ->a<>(q+n2w 8)%w ->a<>(q+n2w 16)%w ->mem' a=mem a) ->
mem' q=panSem.Word finish ->mem' (q+n2w 8)%w=panSem.Word outer ->
mem' (q+n2w 16)%w=panSem.Word top ->
YrB base finish<=YrB base outer ->
frames mem' (w2n q)base limit q finish(outer::ends).
Proof.
intros chain nz room below same M0 M8 M16 order.
assert(S8:w2n(q+n2w 8)%w=w2n q+8)by(apply Yq;lia).
assert(S16:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
cbn[frames];repeat split;try assumption;try lia. exists top;split;[exact M16|].
destruct ends as[|e rest];[exact chain|].
assert(sep:w2n q+16<floor)by(apply below;discriminate).
apply(Ya5b mem mem' floor(w2n q)base limit top outer(e::rest));[lia| |exact chain].
intros a A;apply same;intro E;subst a;lia.
Qed.
End QZ.

Module Qa0N.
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
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg Qc2.
Local Opaque Yi guestAst.



Import Qa03 QQ Qa06 Qa0 Qa02 QG.
Import SourceSemantics.
Import HostMemory.
Import QN9.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yo7 Y8p.

Import QfG Qat Qa4 Qzn.

Import Qa07 Qaj.

Import QpB Q4g Qa08 Qa09 Q2U QA6 Qa0A Qeg Qa0B Qx3.
Local Transparent Yi guestAst.
Import QtC Qa0E Qa0J Qwf Qa0K.
Local Abbreviation h:= (strlit "h").
Definition Ya8F(a b flag:word 64) :panSem.v 64:=RStruct[ValWord a;ValWord b;ValWord flag].
Definition Ya8G {F} :=forall addr rem pc ls sh(s u:state 64 F)value,
mapped s ->lookup_code Yi(strlit "rlp_item_header") [addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->
exists a b flag,value=Ya8F a b flag/\ YPj rem a b.
Lemma Ya8H {a F} (s t:state a F)f args r:
evaluate(Call(Some(None,None))f args,s)=(r,t) ->
match r with None=>locals t=locals s|Some(panSem.Return _)=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|intros[= <- <-];exact Logic.I]. destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|intros[= <- <-];exact Logic.I].
destruct(clock s=?0);[intros[= <- <-];exact Logic.I|]. rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]u];[destruct res|];try(intros[= <- <-];exact Logic.I).
destruct(negb _);intros[= <- <-];simpl;auto.
Qed.
Lemma Ya8I {F} (s t:state 64 F)g f args r:
evaluate(If g(Call(Some(None,None))f args)panLang.Skip,s)=(r,t) ->
match r with None=>locals t=locals s|Some(panSem.Return _)=>False|_=>True end.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|fs|n fs]|];try(intros[= <- <-];exact Logic.I).
destruct(negb _);[apply Ya8H|rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];reflexivity].
Qed.
Definition Ya8J:=match Yh guestFn_rlp_item_total with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma Ya8K {F} (s u:state 64 F)a b flag v:
FLOOKUP(locals s)h=Some(Ya8F a b flag) ->
evaluate(Ya8J,s)=(Some(panSem.Return v),u) ->v=ValWord(a+b)%w.
Proof.
intros H E;unfold Ya8J,Yh in E;cbn[guestFn_rlp_item_total body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(If ?g(Call _ ?f ?args)_,s)] =>
destruct(evaluate(If g(Call(Some(None,None))f args)panLang.Skip,s))as[r t]eqn:branch;
pose proof(Ya8I _ _ _ _ _ _ branch)as post end.
destruct r as[res|];[destruct res;injection E as<- <- ||discriminate;contradiction|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite post,H in E.
cbn[Ya8F]in E.
change((if size_of_sh_with_ctxt(structs t)One<=? 32 then(Some(panSem.Return(ValWord(a+(b+n2w 0))%w)),empty_locals t)else(Some Error,t))=(Some(panSem.Return v),u))in E.
destruct(_<=? _)in E;[injection E as<- _;rewrite(proj1 WORD_ADD_0);reflexivity|discriminate].
Qed.
Lemma total_lookup:FLOOKUP Yi(strlit "rlp_item_total")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ya8L {F} : @Ya8G F -> @Ya7t F.
Proof.
intros Header addr rem pc ls sh s u value M L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY|+ (strlit "p",addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]Ya8J,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate].
destruct(clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context[panSem.Return ?v] =>
destruct(Header addr rem q lc rt(dec_clock entry)z v M L run)as(a&b&flag& -> &fit)end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(Ya8J,?t)]=>set(st:=t)in*;destruct(evaluate(Ya8J,st))as[r tail_end]eqn:tail end.
injection E as ->_. assert(H:FLOOKUP(locals st)h=Some(Ya8F a b flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists(a+b)%w;split;[exact(Ya8K _ _ _ _ _ _ H tail)|].
destruct fit as[P B]. unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt rem);lia);auto.
Qed.
End Qa0N.

Module QoV.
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
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Definition Ya8M rem v:=exists a b flag,v=Ya8F a b flag/\ YPj rem a b/\ (flag=n2w 0 \/0<w2n a).
Lemma Ya8N(rem width:word 64) :rem<>n2w 0 ->
w2n width<=w2n(rem-n2w 1)%w ->0<w2n(n2w 1+width)%w.
Proof. intros nz B;pose proof(Ya5V rem nz)as K;change(0<1/\ 1<=w2n rem)in K.
rewrite word_sub_w2n in B by(apply WORD_LS;exact(proj2 K)).
change(w2n(n2w 1:word 64))with 1 in B.
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
pose proof(w2n_lt rem);rewrite N.mod_small by lia;lia.
Qed.
Lemma YOa {F} (s:state 64 F)l r:
eval s(Cmp Lower l r)=Some(ValWord(n2w 0)) ->
exists x y,eval s l=Some(ValWord x) /\ eval s r=Some(ValWord y) /\ w2n y<=w2n x.
Proof. cbn[eval];destruct(eval s l)as[[[x]|fs|n fs]|], (eval s r)as[[[y]|ys|m ys]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n x<? w2n y)eqn:O;[discriminate|];intro;exists x,y;apply N.ltb_ge in O;auto.
Qed.
Lemma Ya8O {F} (s:state 64 F)e x:
eval s e=Some(ValWord x) ->eval s(Cmp Equal e(Const(n2w 0)))=Some(ValWord(n2w 0)) ->x<>n2w 0.
Proof. intros V;cbn[eval];rewrite V;intros E ->;discriminate. Qed.
Lemma Ya8P {F} (s:state 64 F)rem:
code s=Yi ->Ya s(strlit "len")rem ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (Ya8M rem).
Proof.
intros C Len;unfold Yh;cbn[guestFn_rlp_item_header body].
Ltac descend:=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Ya7z;descend
| |- checks _(If _ _ _)_ _=>apply Ya80;[intros ? ? ?|intro];descend
| |- checks _(Dec _ _ _ _)_ _=>apply Ya84;intros ? ?;descend
| |- checks _(DecCall _ _ _ _ _)_ _=>apply Ya85;intros ? ? ?;descend
| |- checks _(Call _ _ _)_ _=>apply Ya82;cbn[set_var set_locals code]in*;congruence
| |- checks _ panLang.Skip _ _=>apply Ya81;descend
| |- checks _(panLang.Return _)_ _=>apply Ya83;intros result Val
end.
descend.
all:assert(Nonzero:rem<>n2w 0)by(exact(Ya8O s(Var Local(strlit "len"))rem Len H)).
all:repeat match goal with
|G:eval _(Cmp Lower(Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _=>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct(YOa _ _ _ G)as(x&y&X&Y&B);clear G
end.
all:unfold Ya in Len.
Ltac local_evals Len E:=cbn[eval extra.OPT_MMAP set_var set_locals locals]in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context[decide(?x= ?y)]=>destruct(decide(x=y))in E;try congruence end;try rewrite Len in E;cbn[OPTION_BIND]in E.
all:repeat match goal with G:eval _(Var Local _) =Some(ValWord _) |- _=>local_evals Len G end.
all:repeat match goal with G:Some ?v=Some(ValWord ?w) |- _=>is_var v;injection G as ->end.
all:repeat match goal with G:eval _(Op Sub _) =Some(ValWord _) |- _=>local_evals Len G end.
all:local_evals Len Val.
all:repeat match goal with
|G:_=Some(ValWord ?available) |- _=>is_var available;
first[change(Some(ValWord(rem-n2w 1)%w)=Some(ValWord available))in G;injection G as<-
|match goal with D:w2n ?width<=_|- _=>change(Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available))in G;injection G as<- end]
end.
all:first[
change(Some(Ya8F(n2w 0) (n2w 1) (n2w 0))=Some result)in Val;injection Val as<-;
exists(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|split;[apply Ya5V,Nonzero|left;reflexivity]]
|match goal with B:w2n ?size<=_|- _=>
first[change(Some(Ya8F(n2w 1)size(n2w 0))=Some result)in Val
|change(Some(Ya8F(n2w 1)size(n2w 1))=Some result)in Val];
injection Val as<-;do 3 eexists;split;[reflexivity|split;[apply Ya5X;assumption|right;reflexivity]]end
|match goal with B:w2n ?size<=_,W:w2n ?width<=_|- _=>
first[change(Some(Ya8F(n2w 1+(width+n2w 0))%w size(n2w 0))=Some result)in Val
|change(Some(Ya8F(n2w 1+(width+n2w 0))%w size(n2w 1))=Some result)in Val];
injection Val as<-;rewrite(proj1 WORD_ADD_0);do 3 eexists;split;[reflexivity|split;[apply Ya5W;assumption|right;exact(Ya8N rem width Nonzero W)]]end].
Qed.

Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ya8Q {F} :forall addr rem pc ls sh(s u:state 64 F)value,
QQ.mapped s ->lookup_code Yi(strlit "rlp_item_header") [addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->Ya8M rem value.
Proof.
intros addr rem pc ls sh s u v M L E. unfold lookup_code in L;rewrite header_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?t)=_=>set(entry:=t)in*end.
assert(V:Ya entry(strlit "len")rem).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",addr) |+ (strlit "len",ValWord rem)) (strlit "len")=Some(ValWord rem));rewrite FLOOKUP_UPDATE;reflexivity. }
exact(Ya8P entry rem(proj1 M)V _ _ E).
Qed.
Theorem Ya8R {F} : @Ya8G F.
Proof. intros a l pc ls sh s u v M L E;destruct(Ya8Q a l pc ls sh s u v M L E)as(x&y&z&V&B&_);exists x,y,z;auto. Qed.
Theorem Ya8S {F} : @Ya7m F.
Proof. apply Ya7u,Ya8L,Ya8R. Qed.
End QoV.

Module QaG.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ Qxq Qit.
Open Scope N_scope.

Lemma YbH {F} (s t:state 64 F)a e addr w:
eval s a=Some(ValWord addr) ->eval s e=Some(ValWord w) ->
evaluate(Store a e,s)=(None,t) ->
memaddrs s addr/\ memory t addr=Word w/\
(forall x,x<>addr ->memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,W in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec(pred_set.IN addr(memaddrs s)))as[inside|];[|discriminate E].
injection E as<-. split;[exact inside|]. cbn[memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.

Lemma Ya8T {F} (s u v t:state 64 F)a0 a8 a16 v0 v8 v16
q finish outer top floor base limit ends:
memaddrs s=ordinaryDomain ->
frames(memory s)floor base limit top outer ends ->
(ends<>[] ->w2n q+16<floor) ->
YrB base finish<=YrB base outer ->
eval s a0=Some(ValWord q) ->eval s v0=Some(ValWord finish) ->
evaluate(Store a0 v0,s)=(None,u) ->
eval u a8=Some(ValWord(q+n2w 8)%w) ->eval u v8=Some(ValWord outer) ->
evaluate(Store a8 v8,u)=(None,v) ->
eval v a16=Some(ValWord(q+n2w 16)%w) ->eval v v16=Some(ValWord top) ->
evaluate(Store a16 v16,v)=(None,t) ->
frames(memory t) (w2n q)base limit q finish(outer::ends).
Proof.
intros dom chain sep order A0 V0 E0 A8 V8 E8 A16 V16 E16.
destruct(YbH _ _ _ _ _ _ A0 V0 E0)as[in0[M0 U0]].
destruct(YbH _ _ _ _ _ _ A8 V8 E8)as[_[M8 U8]].
destruct(YbH _ _ _ _ _ _ A16 V16 E16)as[_[M16 U16]].
rewrite dom in in0. destruct(YB5 _ in0)as[lo hi].
change(2701131776<=w2n q)in lo. change(w2n q+8<=33806089704)in hi.
assert(room:w2n q+16<dimword 64)by(change(w2n q+16<18446744073709551616);lia).
assert(S8:w2n(q+n2w 8)%w=w2n q+8)by(apply Yq;lia).
assert(S16:w2n(q+n2w 16)%w=w2n q+16)by(apply Yq;lia).
assert(D08:q<>(q+n2w 8)%w)by(intros E;apply(f_equal w2n)in E;lia).
assert(D016:q<>(q+n2w 16)%w)by(intros E;apply(f_equal w2n)in E;lia).
assert(D816:(q+n2w 8)%w<>(q+n2w 16)%w)by(intros E;apply(f_equal w2n)in E;lia).
apply(Ya8E _ _ _ _ _ _ _ _ _ _ chain);try assumption.
- intro Z;subst q;discriminate lo|| (change(2701131776<=0)in lo;lia).
- intros x X Y Z;rewrite U16,U8,U0 by assumption;reflexivity.
- rewrite U16,U8 by assumption;exact M0.
- rewrite U16 by assumption;exact M8.
Qed.
End QaG.

Module QaK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QU Qxq QaG Qa0H Qa0 Qa0F.
Open Scope N_scope.

Definition local_word name:exp 64:=Var Local(strlit name).
Definition Ya8U:=Seq(Store(local_word "rec") (local_word "after"))
(Seq(Store(increment(strlit "rec") (n2w 8)) (local_word "end"))
(Seq(Store(increment(strlit "rec") (n2w 16)) (local_word "top"))
(Seq(Assign Local(strlit "top") (local_word "rec"))
(Seq(Assign Local(strlit "pos") (local_word "payload"))
(Assign Local(strlit "end") (local_word "after")))))).



Lemma Ybj {F} (s t:state 64 F)a e:
evaluate(Store a e,s)=(None,t) ->locals t=locals s/\ globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s a)as[[[w]|fs|nm fs]|],(eval s e)as[val|];try discriminate.
destruct(mem_stores _ _ _ _);[intros[= <-];auto|discriminate].
Qed.
Lemma YN4 {F} (s t:state 64 F)dst src w:
Ya s src w ->
evaluate(Assign Local dst(Var Local src),s)=(None,t) ->
t=set_var dst(ValWord w)s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite H in E.
destruct(is_valid_value _ _ _ _);[injection E as<-;reflexivity|discriminate E].
Qed.

Theorem Ya8V {F} (s t:state 64 F)q payload after finish top floor base limit ends:
memaddrs s=ordinaryDomain ->frames(memory s)floor base limit top finish ends ->
(ends<>[] ->w2n q+16<floor) ->Ya78 s(w2n q) ->
YrB base payload<=YrB base after ->
YrB base after<=YrB base finish ->
Ya s(strlit "rec")q ->Ya s(strlit "after")after ->
Ya s(strlit "end")finish ->Ya s(strlit "top")top ->
Ya s(strlit "payload")payload ->
evaluate(Ya8U,s)=(None,t) ->
YBj t base limit payload after q(w2n q) (finish::ends).
Proof.
intros D Fm gap Fl PA AF Q A E T P B.
destruct(Ya4 _ _ _ _ B)as(s1&W0&B1).
destruct(Ya4 _ _ _ _ B1)as(s2&W8&B2).
destruct(Ya4 _ _ _ _ B2)as(s3&W16&B3).
destruct(Ya4 _ _ _ _ B3)as(s4&Top&B4).
destruct(Ya4 _ _ _ _ B4)as(s5&Pos&End).
destruct(Ybj _ _ _ _ W0)as[L1 G1].
destruct(Ybj _ _ _ _ W8)as[L2 G2].
destruct(Ybj _ _ _ _ W16)as[L3 G3].
assert(S:frames(memory s3) (w2n q)base limit q after(finish::ends)).
{ eapply(Ya8T s s1 s2 s3(local_word "rec") (increment(strlit "rec") (n2w 8)) (increment(strlit "rec") (n2w 16)) (local_word "after") (local_word "end") (local_word "top"));try eassumption;try exact Q;try exact A.
- apply Ybd;unfold Ya;rewrite L1;exact Q.
- change(Ya s1(strlit "end")finish);unfold Ya;rewrite L1;exact E.
- apply Ybd;unfold Ya;rewrite L2,L1;exact Q.
- change(Ya s2(strlit "top")top);unfold Ya;rewrite L2,L1;exact T. }
apply(YN4 _ _ _ _ q)in Top;[subst s4|unfold Ya;rewrite L3,L2,L1;exact Q].
apply(YN4 _ _ _ _ payload)in Pos;[subst s5|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L3,L2,L1;exact P].
apply(YN4 _ _ _ _ after)in End;[subst t|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L3,L2,L1;exact A].
unfold YBj,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact PA|split;[exact S|]]]]]. intros _. unfold Ya78 in*.
cbn[set_var set_locals globals];rewrite G3,G2,G1;exact Fl.
Qed.
End QaK.

Module QaZ.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Lemma returned_decl {F} name sh e p(s t:state 64 F)value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v/\ evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
t=set_locals(res_var(locals u) (name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _);[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:B.
intros[= -> <-];exists v,u;auto.
Qed.

Local Opaque Yi evaluate.
Lemma Y2m {F} g args tail(s t:state 64 F)value:
code s=Yi ->
evaluate(Seq(If g(Call(Some(None,None)) (strlit "trap_with")args)panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;split;[reflexivity|exact E].
- destruct(evaluate(Call _ _ _,s))as[r u]eqn:B;pose proof(Ya8B _ _ _ _ C B)as bad.
destruct r as[res|];[destruct res|];try contradiction;discriminate E.
Qed.

Lemma Ya8W {F} (s t:state 64 F)q value:
Ya s(strlit "q")q ->
evaluate(Seq(Assign Global(strlit "scratch_ptr") (Var Local(strlit "q")))
(panLang.Return(Var Local(strlit "q"))),s)=(Some(panSem.Return value),t) ->
value=ValWord q/\ memory t=memory s/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Q in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_kvar set_global globals locals set_globals]in E.
rewrite Q in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate E].
Qed.

Lemma Ya8X {F} (s:state 64 F)x y z:
eval s(Op Sub[x;y])=Some(ValWord z) ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ z=(a-b)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],
(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;auto.
Qed.

Theorem Ya8Y {F} (s t:state 64 F)value:
code s=Yi ->Ya s(strlit "n") (n2w 24) ->
evaluate(Yh guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->
exists p low,let q:=Ya8C p in
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q/\ (w2n low<=w2n p ->w2n q+24<=w2n p) /\
value=ValWord q/\ memory t=memory s/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Table Narg E;unfold Yh in E;cbn[guestFn_scratch_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P0&U& ->).
apply Y2m in U;[|exact Table];destruct U as[first D].
destruct(YOa _ _ _ first)as(avail&size&Diff&Size&space).
destruct(Ya8X _ _ _ _ Diff)as(p&low&P&Low& ->).
cbn[eval set_var set_locals locals]in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change(Some pv=Some(ValWord p))in P;injection P as ->.
change(FLOOKUP(locals s) (strlit "n")=Some(ValWord size))in Size.
rewrite Narg in Size;injection Size as<-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(qv&v&Q&V& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q.
rewrite !FLOOKUP_UPDATE in Q.
cbn in Q;rewrite Narg in Q.
change(Some(ValWord(Ya8C p))=Some qv)in Q;injection Q as<-.
apply Y2m in V;[|exact Table];destruct V as[second R].
destruct(YOa _ _ _ second)as(q&low' &Qv&L' &guard).
cbn[eval set_var set_locals locals]in Qv;rewrite FLOOKUP_UPDATE in Qv.
change(Some(ValWord(Ya8C p))=Some(ValWord q))in Qv;injection Qv as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low'))in L';rewrite Low in L';injection L' as<-.
apply(Ya8W _ _(Ya8C p)_)in R.
- exists p,low;cbn zeta;split;[exact P0|split;[exact Low|split;[exact guard|split;[|exact R]]]].
intro lp;apply(Ya8D _ low lp);exact space.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaZ.

Module Qa0O.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import Qa0H QaK QaZ QaD Qxq QQ.
Definition Ya8Z:=DecCall(strlit "rec")One(strlit "scratch_alloc") [Const(n2w 24)]Ya8U.
Lemma Ya8a:FLOOKUP Yi(strlit "scratch_alloc")=
Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Ya8b {F} (s t:state 64 F)base limit pos finish top floor ends payload after:
mapped s ->YBj s base limit pos finish top floor ends ->
Ya s(strlit "payload")payload ->Ya s(strlit "after")after ->
YrB base payload<=YrB base after ->
YrB base after<=YrB base finish ->
evaluate(Ya8Z,s)=(None,t) ->
exists q,YBj t base limit payload after q(w2n q) (finish::ends).
Proof.
intros M(Pos&End&Top&ord&chain&Floor)Payload After PA AF E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
change(Some[ValWord(n2w 24)]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Ya8a in Look.
destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
match type of B with evaluate(_,?s)=_=>set(entry:=s)in B end.
assert(Narg:Ya entry(strlit "n") (n2w 24)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Ya8Y entry z ret(proj1 M)Narg B)as
(p&low&Ptr&Low&safe&space& -> &Mem&Globals).
set(q:=Ya8C p)in*.
assert(sep:ends<>[] ->w2n q+16<floor).
{ intro nonempty;destruct(Floor nonempty)as(ptr&lower&Hp&Hl&Eq&Le).
cbn[entry globals set_locals dec_clock set_clock]in Ptr,Low;rewrite Hp in Ptr;injection Ptr as ->.
rewrite Hl in Low;injection Low as ->. specialize(space ltac:(lia));lia. }
exists q;apply Ya7F;[repeat split;discriminate|].
match type of U with evaluate(_,?s)=_=>set(start:=s)in U end.
assert(Dom:mapped z)by(eapply YQ;[exact B|exact M]).
apply(Ya8V start u q payload after finish top floor base limit ends);try assumption.
- exact(proj2 Dom).
- change(frames(memory z)floor base limit top finish ends);rewrite Mem;exact chain.
- exists q,low;cbn[start globals set_var set_locals];rewrite Globals.
cbn[entry globals set_locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;auto.
- unfold Ya,start;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa0O.

Module Qa0P.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import Qa0H QaK QaZ QaD Qxq QQ Qa0O Qa0N Qwf.
Definition Ya8c:=If(Cmp NotEqual(RField 2(local_word "h")) (Const(n2w 0)))
Ya8Z(Assign Local(strlit "pos") (local_word "after")).


Theorem Ya8d {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:
mapped s ->YBj s base limit pos finish top floor ends ->
FLOOKUP(locals s) (strlit "h")=Some(Ya8F h b flag) ->
Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->
YPj(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->
evaluate(Ya8c,s)=(None,t) ->
exists pos' finish' top' floor' ends',
YBj t base limit pos' finish' top' floor' ends' /\
Ya79 base limit pos' ends'<Ya79 base limit pos ends.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5a _ _ _ _ _ _ _ stack)as U.
destruct(Ya5c _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5Z _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8c)in E;cbn[Ya8c evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))
then evaluate(Ya8Z,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YN4 _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|exact skip].
unfold YBj,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Ya8Z,s)=(None,t))in E.
destruct(Ya8b s t base limit pos finish top floor ends _ _ M ltac:(unfold YBj;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
unfold Ya79;cbn[List.length];rewrite Nat2N.inj_succ.
specialize(push nz);unfold Ya5Y in*;lia.
Qed.
End Qa0P.

Module Qac.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.

Fixpoint Ylx allow(p:prog 64) :bool:=
match p with
|Skip|Assign Local _ _|panLang.Return _|Raise _ _=>true
|Seq p q|If _ p q=>Ylx allow p&&Ylx allow q
|While _ p|Dec _ _ _ p=>Ylx allow p
|Call(Some(None,None))f _=>allow f
|DecCall _ _ f _ p=>allow f&&Ylx allow p
|_=>false end.

Definition Yl {F} (s:state 64 F) :=set_clock 0(set_locals FEMPTY s).
Section Observation.
Context {F Obs:Type} (observe:state 64 F->Obs).
Definition Ya8e p:=forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) ->observe(Yl t)=observe(Yl s).
Definition Ya8f f:=forall(vs:list(v 64))p ls sh,
lookup_code Yi f vs=Some(p,(ls,sh)) ->Ya8e p.
Definition Ya8g(allow:mlstring->bool) :=forall f,allow f=true ->Ya8f f.
Lemma Ya8h g body:Ya8e body ->Ya8e(While g body).
Proof.
intros P s;remember(clock s)as fuel eqn:rank;revert s rank.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s rank t r C E;subst fuel.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|fs|n fs]|];[|injection E as<- <-;reflexivity|injection E as<- <-;reflexivity|injection E as<- <-;reflexivity].
destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;reflexivity|apply N.eqb_neq in Z].
destruct(evaluate(body,dec_clock s))as[o u]eqn:B.
pose proof(P(dec_clock s)_ _ C B)as Data.
assert(Sm:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B)as T;cbn[clock dec_clock set_clock]in T;lia).
pose proof(evaluate_code_invariant _ _ _ _ B)as CU.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Data].
all:rewrite(IH _ Sm u eq_refl t r(eq_trans CU C)E);exact Data.
Qed.
Ltac readonly_exit E:=injection E as<- <-;reflexivity.
Local Opaque Yi evaluate.
Theorem YB9 allow(env:Ya8g allow)p:Ylx allow p=true ->Ya8e p.
Proof.
induction p.
all:cbn[Ylx].
all:try solve[match goal with|- false=true ->_=>intros bad;discriminate bad end].
- intros _ start final result0 C E;rewrite evaluate_eqn in E;readonly_exit E.
- intros A start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e);[destruct(bool_decide _)|];try solve[readonly_exit E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp A(set_locals _ start)_ _ C B).
- destruct v;[|intro bad;discriminate bad];intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e);[destruct(is_valid_value _ _ _ _)|];readonly_exit E.
- intros A start final result0 C E;apply andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start))as[o u]eqn:B;pose proof(IHp1 P _ _ _ C B)as D;destruct o;[injection E as<- <-;exact D|].
rewrite(IHp2 Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact D.
- intros A start final result0 C E;apply andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[[[w]|fs|n fs]|];try solve[readonly_exit E].
destruct(negb _);[exact(IHp1 P _ _ _ C E)|exact(IHp2 Q _ _ _ C E)].
- intro A;apply Ya8h,IHp,A.
- destruct o as[[[dest|] [handler|]]|];try solve[intro bad;discriminate bad].
intros A start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|readonly_exit E].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|readonly_exit E].
destruct(clock start=?0);[readonly_exit E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock start))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact D].
destruct(negb _);injection E as<- <-;exact D.
- intros A start final result0 C E;apply andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|readonly_exit E].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|readonly_exit E].
destruct(clock start=?0);[readonly_exit E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ P _ _ _ _ L(set_locals ls(dec_clock start))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool;[|injection E as<- <-;exact D].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
pose proof(IHp Q(set_var m v(set_locals(locals start)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)as D2.
exact(eq_trans D2 D).
- intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP(eshapes start)_),(eval start e);try solve[readonly_exit E];destruct(_&&_)%bool;readonly_exit E.
- intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e);[destruct(_<=?_)|];readonly_exit E.
Qed.
End Observation.
End Qac.

Module Qag.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.


Definition Ylx:=Qac.Ylx.
Definition Yy {F} (s:state 64 F) := (memory s,globals s).
Definition Y3z {F} p:=forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) ->Yy t=Yy s.
Definition Y1y {F} f:=forall(vs:list(v 64))p ls sh,
lookup_code Yi f vs=Some(p,(ls,sh)) -> @Y3z F p.
Definition read_env {F} (allow:mlstring->bool) :=forall f,allow f=true -> @Y1y F f.


Lemma Ya8i {F} g body: @Y3z F body -> @Y3z F(While g body).
Proof. exact(@Qac.Ya8h F _ Yy g body). Qed.
Theorem Yf5 {F} allow(env:@read_env F allow)p:Ylx allow p=true -> @Y3z F p.
Proof. exact(@Qac.YB9 F _ Yy allow env p). Qed.
End Qag.

Module QcD.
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
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import Qag Qa0L QoV.
Local Opaque Yi evaluate.
Lemma Ya8j {F} allow f args b shape:
FLOOKUP Yi f=Some(args,(b,shape)) -> @read_env F allow ->
Ylx allow b=true -> @Y1y F f.
Proof. intros L Env Price vs p ls sh Look. unfold lookup_code in Look;rewrite L in Look.
destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(Yf5 _ Env _ Price).
Qed.
Definition grant f(allow:mlstring->bool)g:=if decide(f=g)then true else allow g.
Lemma Ya8k {F} allow f: @read_env F allow -> @Y1y F f -> @read_env F(grant f allow).
Proof. intros A B g;unfold grant;destruct(decide _)as[<-|];auto. Qed.
Definition no_reads(_:mlstring):=false.
Lemma Yg5 {F} : @read_env F no_reads.
Proof. intros f bad;discriminate bad. Qed.
Definition Ya8l:=grant(strlit "rlp_fail")no_reads.
Lemma Ya8m {F} : @read_env F Ya8l.
Proof. apply Ya8k;[apply Yg5|]. eapply(Ya8j no_reads);[exact Ya7v|apply Yg5|reflexivity]. Qed.
Lemma Ya8n:FLOOKUP Yi(strlit "rlp_read_length")=
Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ya8o:=grant(strlit "rlp_read_length")Ya8l.
Lemma Ya8p {F} : @read_env F Ya8o.
Proof. apply Ya8k;[apply Ya8m|]. eapply(Ya8j Ya8l);[exact Ya8n|apply Ya8m|vm_compute;reflexivity]. Qed.
Theorem Ya8q {F} : @Y1y F(strlit "rlp_item_header").
Proof. eapply(Ya8j Ya8o);[exact header_lookup|apply Ya8p|vm_compute;reflexivity]. Qed.
End QcD.

Module Qa0Q.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import Qa0H QaK QaZ QaD Qxq QQ Qa0O Qa0N Qwf Qa0P Qa0F QcD Qag.
Definition Ya8r:=match snd Yul with If _ _ p=>p|_=>panLang.Skip end.
Definition Ya8s:=Op Add[local_word "pos";RField 0(local_word "h")].
Definition Ya8t:=Op Add[local_word "payload";RField 1(local_word "h")].
Lemma Ya8u:Ya8r=DecCall(strlit "h") (Comb[One;One;One]) (strlit "rlp_item_header")
[local_word "pos";Op Sub[local_word "end";local_word "pos"]]
(Dec(strlit "payload")One Ya8s(Dec(strlit "after")One Ya8t Ya8c)).
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem Ya8v {F} (s t:state 64 F)base limit pos finish top floor ends:
mapped s ->YBj s base limit pos finish top floor ends ->
evaluate(Ya8r,s)=(None,t) ->
exists n,n<Ya79 base limit pos ends/\ Ya7A base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E;rewrite Ya8u in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8Q _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
pose proof(Ya8q _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yy in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YQ;[exact B|exact M]).
set(s1:=set_var(strlit "h") (Ya8F h len flag) (set_locals(locals s)z))in*.
destruct(YdU _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8s local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdU _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:YBj s3 base limit pos finish top floor ends).
{ unfold YBj,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya78 in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(Ya8d s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)
as(pos' &end' &top' &floor' &ends' &post&decrease).
exists(Ya79 base limit pos' ends');split;[exact decrease|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7F;[repeat split;discriminate|]);exact post.
Qed.
End Qa0Q.

Module Qa0R.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import Qa0H QaK QaZ QaD Qxq QQ Qa0O Qa0N Qwf Qa0P Qa0F QcD Qag Qa0Q QnN.
Fixpoint falls_without_continue(p:prog 64) :bool:=
match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>falls_without_continue q
|Seq a b|If _ a b=>falls_without_continue a&&falls_without_continue b
|Assign _ _ _|Store _ _=>true
|_=>false end.
Lemma Ya8w {F} p:falls_without_continue p=true ->
forall(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;intros ok st t E;try discriminate ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp ok _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- destruct(eval st e)as[[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct(mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U.
+injection E as -> ->;exact(IHp1 A _ _ U).
+exact(IHp2 B _ _ E).
- apply Bool.andb_true_iff in ok as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:U;injection E as ->_;exact(IHp ok _ _ U).
Qed.
Lemma Ya8x:snd Yul=
If(Cmp Equal(local_word "pos") (local_word "end"))Ya7C Ya8r.
Proof. reflexivity. Qed.
Lemma Ya8y {F} (s t:state 64 F)base limit pos finish top floor ends:
mapped s ->YBj s base limit pos finish top floor ends ->evaluate(snd Yul,s)=(None,t) ->
exists n,n<Ya79 base limit pos ends/\ Ya7A base limit t n.
Proof.
intros M I E;rewrite Ya8x,evaluate_eqn in E;cbn[evaluate_body eval local_word]in E.
destruct I as[P[End rest]];rewrite P,End in E;cbn[ValWord word_cmp]in E.
destruct(bool_decide(pos=finish))eqn:Z.
- apply bool_decide_spec in Z;apply(Ya7D s t base limit pos finish top floor ends);auto.
unfold YBj;auto.
- apply(Ya8v s t base limit pos finish top floor ends);auto. unfold YBj;auto.
Qed.

Definition Ya8z:=1+Ya70.
Lemma Ya90:fst Yul=Cmp NotEqual(local_word "go") (Const(n2w 0)).
Proof. reflexivity. Qed.
Theorem Ya91 {F} base limit n(s t:state 64 F)r:
mapped s ->Ya7A base limit s n ->
evaluate(While(fst Yul) (snd Yul),s)=(r,t) ->
r<>Some TimeOut ->clock s<=Ya8z*n+clock t.
Proof.
intros M Inv E good. eapply(Ya5U _ _(fun s n=>mapped s/\ Ya7A base limit s n)Ya8z);
[|split;assumption|exact E|exact good].
intros st k w res u[Map I]G nz clk B nt.
pose proof(Ya73(dec_clock st)res u Map B nt)as spent.
split;[cbn[dec_clock set_clock clock]in spent;unfold Ya8z;lia|].
destruct I as[[Go _]|(pos&finish&top&floor&ends&Run& ->)].
- rewrite Ya90 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord w))in G;injection G as<-;contradiction.
- destruct res as[res|];[destruct res|];try solve[unfold Ya79,Ya5Y;lia].
+exfalso;exact(Ya8w(snd Yul)eq_refl _ _ B).
+destruct(Ya8y(dec_clock st)u base limit pos finish top floor ends Map Run B)as(m&lt&post).
exists m;split;[exact lt|split;[eapply YQ;[exact B|exact Map]|exact post]].
Qed.
End Qa0R.

Module Qa0S.
Import Base.
Import finite_map.
Import panLang.
Import QN Qg1 QU Qyi Qc2.
Open Scope N_scope.

Definition present {A} (v:option A) :=match v with Some _=>true|None=>false end.
Definition Ya92(m t:Yox) :=forall f,present(FLOOKUP m f)=present(FLOOKUP t f).
Lemma Ya93 op l r:present(YAz op l r)=andb(present l) (present r).
Proof. destruct l,r;reflexivity. Qed.
Lemma Ya94 i limit body b b' :present(Ya1r i limit body b)=present(Ya1r i limit body b').
Proof. unfold Ya1r;destruct(counter_effect i body);[destruct(_&&_)%bool|];reflexivity. Qed.
Lemma Ya95 f(v:option N) :present(option_map(N.add f)v)=present v.
Proof. destruct v;reflexivity. Qed.
Lemma Ya96 i lim body x y:present x=present y ->
present(match x with Some b=>Ya1r i lim body b|None=>None end)=
present(match y with Some b=>Ya1r i lim body b|None=>None end).
Proof. destruct x,y;try discriminate;intro;[apply Ya94|reflexivity]. Qed.
Local Opaque Ya1U source_cost.
Theorem Ya97 m t:Ya92 m t ->forall p,present(summarize m p)=present(summarize t p).
Proof.
intros eq;fix IH 1;intro p;destruct p;cbn[summarize];
match goal with|- context[Ya1U ?x] =>destruct(Ya1U x);[reflexivity|]end;
try reflexivity;try apply IH;try solve[rewrite !Ya93,!IH;reflexivity].
- destruct e;try reflexivity;destruct c;try reflexivity;destruct e1;try reflexivity;destruct v;try reflexivity;apply Ya96,IH.
- destruct o as[[dest[[tag[slot h]]|]]|];try solve[rewrite !Ya95;apply eq].
rewrite !Ya93,(IH h),eq;reflexivity.
- rewrite !Ya93,(IH p),eq;reflexivity.
Qed.
Lemma Ya98 m t key a b:Ya92 m t ->Ya92(m|+ (key,a)) (t|+ (key,b)).
Proof. intros eq f;rewrite !FLOOKUP_UPDATE;destruct(decide _);[reflexivity|apply eq]. Qed.
Lemma Ya99 f m t:Ya92 m t ->Ya92(Ya1x m f) (Ya1x t f).
Proof.
intros eq;unfold Ya1x. pose proof(eq f)as E;destruct(FLOOKUP m f),(FLOOKUP t f);try discriminate;try exact eq.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|];[|exact eq].
pose proof(Ya97 _ _ eq p)as H;destruct(summarize m p),(summarize t p);try discriminate;[apply Ya98|];exact eq.
Qed.
Lemma Ya9A fs m t:Ya92 m t ->Ya92(fold_left Ya1x fs m) (fold_left Ya1x fs t).
Proof. revert m t;induction fs;intros m t E;[exact E|apply IHfs,Ya99,E]. Qed.
End Qa0S.

Module Qa0T.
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
Import Qg1.
Open Scope N_scope.

Import QU.

Import Qdl.
Import Ast.
Import string.

Import panProps.
Import QT QN QtG Qp8.

Import Qa1 Qyi.


Import Qk2 Qmg Qc2.
Local Opaque Yi guestAst.



Import Qa03 QQ Qa06 Qa0 Qa02 QG.
Import SourceSemantics.
Import HostMemory.
Import QN9.
Import ffi.
Import semanticsProps.
Local Opaque Yi guestAst Yo7 Y8p.

Import QfG Qat Qa4 Qzn.

Import Qa07 Qaj.

Import QpB Q4g Qa08 Qa09 Q2U QA6 Qa0A Qeg Qa0B Qx3.
Local Transparent Yi guestAst.
Import QtC Qa0S.
Definition Ya9B:=List.map strlit["trap_with";"alloc";"rlp_fail";"rlp_read_length";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"hdr_bytes_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"hdr_raw_field";"decode_header";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"memeq";"validate_headers"].
Definition Ya9C list_count:=fold_left Ya1x Ya9B(Ya6t|+ (strlit "rlp_list_count",list_count)).
Lemma Ya9D {F} list_count: @Y4e F(strlit "rlp_list_count")list_count -> @YLT F(Ya9C list_count).
Proof.
intro C;unfold Ya9C. assert(seed:@YLT F(Ya6t|+ (strlit "rlp_list_count",list_count)))by(apply Ya4u;[exact Ya6u|exact C]).
generalize seed;generalize(Ya6t|+ (strlit "rlp_list_count",list_count)).
induction Ya9B as[|f fs IH];intros m sound;cbn[fold_left];[exact sound|apply IH,Ya4s,sound].
Qed.
Definition Ya9E list_count:=FLOOKUP(Ya9C list_count) (strlit "validate_headers").
Lemma Ya9F list_count:exists n,Ya9E list_count=Some n.
Proof.
assert(Q:present(Ya9E list_count)=true).
{ transitivity(present(Ya9E 0)).
- exact(Ya9A Ya9B _ _(Ya98 Ya6t Ya6t(strlit "rlp_list_count")list_count 0(fun f=>eq_refl)) (strlit "validate_headers")).
- vm_compute;reflexivity. }
destruct(Ya9E list_count);[eauto|discriminate].
Qed.
Local Opaque Ya9C.
Theorem Ya9G {F} list_count:
@Y4e F(strlit "rlp_list_count")list_count ->
exists n,Ya9E list_count=Some n/\ @Y4e F(strlit "validate_headers")n.
Proof.
intro C;destruct(Ya9F list_count)as[n E];exists n;split;[exact E|exact(Ya9D list_count C(strlit "validate_headers")n E)].
Qed.
End Qa0T.

Module Qa0U.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qc2 QfG QpB Qa0T Qa0S Qa0D Qa0J QoV.
Open Scope N_scope.
Open Scope hol_string_scope.

Definition Ya9H:=List.map strlit["scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total"].
Definition Ya9I body_ticks:=fold_left Ya1x Ya9H
(Ya6v|+ (strlit "_rlp_validate_items_body",body_ticks)).
Lemma Ya9J {F} body_ticks:
@Y4e F(strlit "_rlp_validate_items_body")body_ticks ->
@YLT F(Ya9I body_ticks).
Proof. intro C;unfold Ya9I,Ya9H;cbn[List.map fold_left].
apply Ya4s,Ya4s,Ya4s,Ya4s,Ya4u;[apply Ya6w|exact C]. Qed.
Lemma Ya9K body_ticks:exists Ya9L,FLOOKUP(Ya9I body_ticks) (strlit "rlp_item_total")=Some Ya9L.
Proof.
assert(P:present(FLOOKUP(Ya9I body_ticks) (strlit "rlp_item_total"))=true).
{ transitivity(present(FLOOKUP(Ya9I 0) (strlit "rlp_item_total"))).
- exact(Ya9A Ya9H _ _(Ya98 Ya6v Ya6v _ body_ticks 0(fun f=>eq_refl)) (strlit "rlp_item_total")).
- vm_compute;reflexivity. }
destruct(FLOOKUP _ _);[eauto|discriminate].
Qed.
Definition Ya9M body_ticks:=
match FLOOKUP(Ya9I body_ticks) (strlit "rlp_item_total")with
|Some i=>Ya9E((2+i)*18446744073709551616)
|None=>None end.
Local Opaque Ya9I.
Theorem Ya9N {F} body_ticks:
@Y4e F(strlit "_rlp_validate_items_body")body_ticks ->
exists n,Ya9M body_ticks=Some n/\ @Y4e F(strlit "validate_headers")n.
Proof.
intro Body;destruct(Ya9K body_ticks)as[i E].
pose proof(Ya9J body_ticks Body _ _ E)as Item.
pose proof(Ya7o i Item Ya8S)as Count.
unfold Ya9M;rewrite E;apply Ya9G,Count.
Qed.
End Qa0U.

Module Qe5.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import Qa0H QaK QaZ QaD Qxq QQ Qa0O Qa0N Qwf Qa0P Qa0F QcD Qag Qa0Q QnN Qa0R QfG Qzn Qa0U.
Definition Ya9O:=18446744073709551615.
Definition Ya9P:=Ya8z*(1+2*Ya9O).
Lemma Ya9Q {F} name sh e p(s t:state 64 F)r n:
(forall v,eval s e=Some v ->forall u o,evaluate(p,set_var name v s)=(o,u) ->
o<>Some TimeOut ->clock s<=n+clock u) ->
evaluate(Dec name sh e p,s)=(r,t) ->r<>Some TimeOut ->clock s<=n+clock t.
Proof.
intros Next E good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;lia].
destruct(bool_decide _);[|injection E as<- <-;lia]. destruct(evaluate(p,_))as[o u]eqn:L.
injection E as<- <-;exact(Next v eq_refl _ _ L good).
Qed.
Lemma YAX {F} (s:state 64 F)x y val:eval s(Op Add[x;y])=Some val ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ val=ValWord(a+b)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intro H;change(Some(ValWord(a+(b+n2w 0))%w)=Some val)in H;rewrite(proj1 WORD_ADD_0)in H.
injection H as<-;exists a,b;auto.
Qed.
Lemma Ya9R:Yh guestFn__rlp_validate_items_body=
Dec(strlit "top")One(Const(n2w 0)) (Dec(strlit "pos")One(local_word "p")
(Dec(strlit "end")One(Op Add[local_word "p";local_word "len"])
(Dec(strlit "go")One(Const(n2w 1)) (Seq(While(fst Yul) (snd Yul)) (panLang.Return(Const(n2w 0))))))).
Proof. reflexivity. Qed.
Lemma Ya9S {F} : @YsN F(Yh guestFn__rlp_validate_items_body)Ya9P.
Proof.
intros s r t M E nt;rewrite Ya9R in E.
eapply Ya9Q;[|exact E|exact nt];intros top T u o U good;injection T as<-.
refine(Ya9Q _ _ _ _ _ _ _ _ _ U good);intros pos P v r' V good'.
refine(Ya9Q _ _ _ _ _ _ _ _ _ V good');intros finish End y ry Y gy.
destruct(YAX _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(Ya9Q _ _ _ _ _ _ _ _ _ Y gy);intros go Go z rz Z gz;injection Go as<-.
match type of Z with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YrB base(base+len)%w).
assert(off:YrB base base=0)by(unfold YrB;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:Ya7A base limit entry(Ya79 base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YBj,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn[evaluate_body]in Z;rewrite fix_clock_evaluate in Z.
destruct(evaluate(While(fst Yul) (snd Yul),entry))as[res st]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Z as<- _;contradiction).
pose proof(Ya91 base limit _ entry st res M ranked L ng)as spent.
assert(upper:Ya79 base limit base[]<=1+2*Ya9O).
{ unfold Ya79,Ya5Y;rewrite off;unfold limit,YrB,Ya9O.
pose proof(w2n_lt((base+len)-base)%w)as lt;change(w2n((base+len)-base)%w<18446744073709551616)in lt;cbn[List.length];lia. }
assert(budget:clock entry<=Ya9P+clock st).
{ unfold Ya9P;pose proof(N.mul_le_mono_l _ _ Ya8z upper);lia. }
destruct res;[injection Z as<- <-;exact budget|].
rewrite evaluate_eqn in Z;cbn[evaluate_body eval]in Z;destruct(_<=?_)in Z;injection Z as<- <-;exact budget.
Qed.

Lemma Ya9T {F} : @Y4e F(strlit "_rlp_validate_items_body")Ya9P.
Proof.
eapply(Ya4e _[(strlit "p",One);(strlit "len",One)] (Yh guestFn__rlp_validate_items_body)One);
[vm_compute;reflexivity|apply Ya9S].
Qed.

Definition Ya9U:=26400596346108092567320582752962840457653267407799792201514281607723417508589781.
Lemma Ya9V:Ya9M Ya9P=Some Ya9U.
Proof. vm_compute;reflexivity. Qed.
Theorem Ya9W {F} : @Y4e F(strlit "validate_headers")Ya9U.
Proof.
destruct(Ya9N Ya9P(@Ya9T F))as(n&price&cost).
rewrite Ya9V in price;injection price as<-;exact cost.
Qed.
End Qe5.

Module Qa0V.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qe5 Qa0U QoV Qa0J Qc2 QfG QpB.
Open Scope N_scope.
Definition Ya9X:=Ya9I Ya9P.
Definition lookup_ticks m(f:mlstring) :=match FLOOKUP m f with Some n=>n|None=>0:N end.
Definition Ya9L:=lookup_ticks Ya9X(strlit "rlp_item_total").
Definition Ya9Y:= (2+Ya9L)*18446744073709551616.
Lemma Ya9Z:FLOOKUP Ya9X(strlit "rlp_item_total")=Some Ya9L.
Proof. unfold Ya9L,lookup_ticks,Ya9X;destruct(Ya9K Ya9P)as[n E];rewrite E;reflexivity. Qed.
Lemma Ya9a {F} : @YLT F Ya9X.
Proof. exact(Ya9J Ya9P Ya9T). Qed.
Definition Ya9b:=Ya9X|+ (strlit "rlp_list_count",Ya9Y).
Lemma Ya9c {F} : @YLT F Ya9b.
Proof. apply Ya4u;[apply Ya9a|]. apply Ya7o;[exact(Ya9a _ _ Ya9Z)|apply Ya8S]. Qed.
Definition Ya9d:=List.map strlit["rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";"tx_scalar_word";"bswap64";"u256_from_be";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item";"memcpy";"decode_blob_hashes";"tx_is_blob";"memeq"].
Definition Ya9e:=fold_left Ya1x Ya9d Ya9b.
End Qa0V.

Module QTv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Definition Ya9f(p:prog 64) :=match p with
|Dec _ _(LoadByte a)_|DecCall _ _ _(LoadByte a::_)_=>Some(true,a)
|Dec _ _(panLang.Load One a)_|DecCall _ _ _((panLang.Load One a)::_)_=>Some(false,a)
|_=>None end.
Lemma Ya9g {F} p a byte(s t:state 64 F)r:Ya9f p=Some(byte,a) ->
evaluate(p,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->exists v,eval s(Ya7I byte a)=Some v.
Proof.
destruct p;try discriminate.
- destruct e;try discriminate;try(destruct s1;try discriminate);intros[= <- <-]E active;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:match type of E with context[eval ?st ?e]=>destruct(eval st e)eqn:V;
[eexists;exact V|destruct active as[->| ->];discriminate E]end.
- destruct l as[|e es];[discriminate|];destruct e;try discriminate;try(destruct s1;try discriminate);
intros[= <- <-]E active;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
all:match type of E with context[eval ?st ?e]=>destruct(eval st e)eqn:V;
[eexists;exact V|destruct active as[->| ->];discriminate E]end.
Qed.

Definition Y05 {F} base key scale stride(s:state 64 F) :=
match eval s(indexed_address base key scale)with Some(Val(Word w))=>Ywk w(stride*scale)|_=>0 end.
Lemma Ya9h p i scale stride:
Ygp p(i+n2w stride)%w scale= (Ygp p i scale+n2w(stride*scale))%w.
Proof. unfold Ygp;rewrite<- word_mul_n2w;stack_removeProof.wring. Qed.

Lemma Ya9i {F} guard body base key scale stride byte b:
Ya9f body=Some(byte,indexed_address base key scale) ->
nested_stride base body=Some 0 ->nested_stride key body=Some stride ->
0<stride*scale<=32 -> @YsN F body b ->
@YsN F(While guard body) ((1+b)*Yjo(stride*scale)).
Proof.
intros read base_fixed step range price s r t M E good.
set(rank:=fun st:state 64 F=>1+Y05 base key scale stride st).
assert(bound:clock s<=(1+b)*rank s+clock t).
{ eapply(Ya5U _ _(fun st k=>mapped st/\ k=rank st) (1+b));
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u[Map ->]G nz clk B nt.
pose proof(price(dec_clock st)res u Map B nt)as spent.
split;[cbn[clock dec_clock set_clock]in spent;lia|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all:destruct(Ya9g _ _ _ _ _ _ read B ltac:(auto))as[val V];
destruct(Y7y _ _(dec_clock st)_(proj2 Map)V)as(w&A&inside);
destruct(Ya7H _ _ _ _ _ A)as(p&i&P&I&Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YQ _ _ _ _ B Map)|reflexivity]].
unfold rank,Y05;rewrite(Yus _ _ _ _ _ scale p' i'),Ya9h.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Ya24;assumption.
}
unfold rank,Y05 in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_r,N.mul_le_mono_l.
unfold Yjo;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywk;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End QTv.

Module Qa0W.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QTv QN QT Qg1.
Import Ast.

Definition Ya9j:= (1+0)*Yjo 4+((1+0)*Yjo 1+0).
Lemma Ya9k {F} : @Y4e F(strlit "key_to_nibbles")Ya9j.
Proof.
eapply(Ya4e _[(strlit "key",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_key_to_nibbles)One).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_key_to_nibbles body];unfold Ya9j.
apply Ya4d,Ya4c;[|apply Ya4c].
+apply(Ya9i _ _(strlit "key") (strlit "i")1 4 true 0);try reflexivity;
try solve[split;reflexivity||discriminate].
intros st r t M E _;match type of E with evaluate(?p,_)=_=>pose proof(YDQ p 0 eq_refl st)as bound end;rewrite E in bound;exact bound.
+apply(Ya9i _ _(strlit "key") (strlit "i")1 1 true 0);try reflexivity;
try solve[split;reflexivity||discriminate].
intros st r t M E _;match type of E with evaluate(?p,_)=_=>pose proof(YDQ p 0 eq_refl st)as bound end;rewrite E in bound;exact bound.
+intros st r t M E _;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as<- <-;apply N.le_refl.
Qed.
End Qa0W.

Module Qa0X.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qe5 Qa0U QoV Qa0J Qc2 QfG QpB.
Open Scope N_scope.
Import Qqb Qa0V Qa0W.
Definition Ya9l:=List.map strlit["trap_with";"alloc";"memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail";"scratch_mark";"scratch_release";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"compact_to_nibbles";"node_new_leaf";"memzero";"node_new_branch";"_decode_step";"node_new_hashed";"_resolve_step";"node_new_ext";"memcpy";"htab_new"].
Definition Ya9m:=fold_left Ya7O Ya9l(Ya9b|+ (strlit "key_to_nibbles",Ya9j)).
Lemma Ya9n {F} : @YLT F Ya9m.
Proof. unfold Ya9m;assert(S:@YLT F(Ya9b|+ (strlit "key_to_nibbles",Ya9j)))by
(apply Ya4u;[apply Ya9c|apply Ya9k]).
generalize S;generalize(Ya9b|+ (strlit "key_to_nibbles",Ya9j)).
induction Ya9l as[|f fs IH];intros m A;cbn[fold_left];[exact A|apply IH,Ya7P,A].
Qed.

Import QN QT.
Import Ast.
Import panLang.
Definition Ylq:=match Yh guestFn__decode_witness_node_body with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While g b)_)))))))=>(g,b)
|_=>(Const(words.n2w 0),panLang.Skip)end.

Definition Ya9o:=175758848590827061469069871910839890882610813806793795304902.
Lemma Ya9p:nested_quote Ya9m(snd Ylq)=Some Ya9o.
Proof. vm_compute;reflexivity. Qed.
Theorem Ya9q {F} : @YsN F(snd Ylq)Ya9o.
Proof. exact(Ya7N Ya9m(@Ya9n F)_ _ Ya9p). Qed.
End Qa0X.

Module Qa0Y.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import panSem panProps.
Import QQ Qa0X Qzn QfG QpB Qqb QT QN.
Open Scope N_scope.
Definition witness_scan:=While(fst Ylq) (snd Ylq).


Definition Ya9r {F} (s:state 64 F)p b:=forall r t,
evaluate(p,s)=(r,t) ->r<>Some TimeOut ->clock s<=b+clock t.

Fixpoint after_declarations {F} (s:state 64 F) (p:prog 64) (at_body:state 64 F->Prop) :Prop:=
match p with
|Dec key _ e q=>forall v,eval s e=Some v ->after_declarations(set_var key v s)q at_body
|_=>at_body s end.
Fixpoint drop_declarations(p:prog 64) :=match p with Dec _ _ _ q=>drop_declarations q|_=>p end.
Lemma Ya9s {F} p(s:state 64 F)b:
after_declarations s p(fun u=>Ya9r u(drop_declarations p)b) ->Ya9r s p b.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn[after_declarations drop_declarations];intros H r t E nt;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;lia];destruct(bool_decide _);[|injection E as<- <-;lia].
destruct(evaluate(p,_))as[o u]eqn:L;injection E as<- <-;exact(IH p _(H v eq_refl)_ _ L nt).
Qed.
Lemma Ya9t {F} p(s:state 64 F) (P Q:state 64 F->Prop) :
(forall u,P u ->Q u) ->after_declarations s p P ->after_declarations s p Q.
Proof. revert p s;fix IH 1;intros p s mono;destruct p;try exact(mono s).
cbn[after_declarations];intros H v V;exact(IH p _ mono(H v V)).
Qed.




Definition Ya9u:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"state_init"].
End Qa0Y.

Module Qim.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import QaZ.

Definition Yp4(bytes p:word 64) :=word_and(p-bytes)%w(n2w 0-n2w 8)%w.
Lemma Ya9v bytes p low:w2n low<=w2n p ->w2n bytes<=w2n(p-low)%w ->
w2n(Yp4 bytes p)+w2n bytes<=w2n p.
Proof.
intros L space;rewrite word_sub_w2n in space by(apply WORD_LS;assumption).
unfold Yp4,word_and;rewrite w2n_n2w,N.mod_small by
(eapply N.le_lt_trans;[apply N.land_le_l|apply w2n_lt]).
pose proof(N.land_le_l(w2n(p-bytes)%w) (w2n(n2w 0-n2w 8:word 64)%w))as B.
rewrite word_sub_w2n in*by(apply WORD_LS;lia);lia.
Qed.
Theorem YyT {F} (bytes:word 64) (s t:state 64 F)value:
code s=Yi ->Ya s(strlit "n")bytes ->
evaluate(Yh guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->
exists p low,let q:=Yp4 bytes p in
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q/\ (w2n low<=w2n p ->w2n q+w2n bytes<=w2n p) /\
value=ValWord q/\ memory t=memory s/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Table Narg E;unfold Yh in E;cbn[guestFn_scratch_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P0&U& ->).
apply Y2m in U;[|exact Table];destruct U as[first D].
destruct(YOa _ _ _ first)as(avail&size&Diff&Size&space).
destruct(Ya8X _ _ _ _ Diff)as(p&low&P&Low& ->).
cbn[eval set_var set_locals locals]in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change(Some pv=Some(ValWord p))in P;injection P as ->.
change(FLOOKUP(locals s) (strlit "n")=Some(ValWord size))in Size.
rewrite Narg in Size;injection Size as<-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(qv&v&Q&V& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q.
rewrite !FLOOKUP_UPDATE in Q.
cbn in Q;rewrite Narg in Q.
change(Some(ValWord(Yp4 bytes p))=Some qv)in Q;injection Q as<-.
apply Y2m in V;[|exact Table];destruct V as[second R].
destruct(YOa _ _ _ second)as(q&low' &Qv&L' &guard).
cbn[eval set_var set_locals locals]in Qv;rewrite FLOOKUP_UPDATE in Qv.
change(Some(ValWord(Yp4 bytes p))=Some(ValWord q))in Qv;injection Qv as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low'))in L';rewrite Low in L';injection L' as<-.
apply(Ya8W _ _(Yp4 bytes p)_)in R.
- exists p,low;cbn zeta;split;[exact P0|split;[exact Low|split;[exact guard|split;[|exact R]]]].
intro lp;apply(Ya9v bytes p low lp);exact space.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YzF:FLOOKUP Yi(strlit "scratch_alloc") =
Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Ya9w {F} pc ls sh(s t:state 64 F)value:
code s=Yi ->
lookup_code Yi(strlit "scratch_alloc") [ValWord(n2w 88)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
exists p low q,
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q/\ (w2n low<=w2n p ->w2n q+88<=w2n p) /\
value=ValWord q/\ memory t=memory s/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q).
Proof.
intros C L E;unfold lookup_code in L;rewrite YzF in L;destruct(_&&_)%bool;[|discriminate];injection L as<- <- <-.
apply(YyT(n2w 88)_ _ _)in E;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 88:word 64))) (strlit "n")=Some(ValWord(n2w 88)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as(p&low&H);exists p,low,(Yp4(n2w 88)p);exact H.
Qed.
End Qim.

Module Q8i.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0Y Qa0X Qim QZ.
Inductive witness_frame:=ExtensionFrame|BranchFrame(slot:N).
Definition Ya9x f:=match f with ExtensionFrame=>1|BranchFrame i=>3*(15-i)+1 end.
Fixpoint chain_work(fs:list witness_frame) :=match fs with[]=>0|f::rest=>Ya9x f+chain_work rest end.
Definition YMl(mem:word 64->word_lab 64) (p:word 64)f:=
match f with
|ExtensionFrame=>mem(p+n2w 8)%w=panSem.Word(n2w 1)
|BranchFrame i=>i<16/\ mem(p+n2w 8)%w=panSem.Word(n2w 2) /\ mem(p+n2w 32)%w=panSem.Word(n2w i)
end.
Fixpoint witness_chain(mem:word 64->word_lab 64)lo hi(top:word 64)fs:Prop:=
match fs with
| []=>top=n2w 0
|f::rest=>top<>n2w 0/\ lo<=w2n top/\ w2n top+88<=hi/\ YMl mem top f/\
exists prev,mem top=panSem.Word prev/\ witness_chain mem(w2n top+88)hi prev rest
end.


Lemma YH9 fs mem mem' lo lo' hi top:
lo'<=lo ->hi<=dimword 64 ->
(forall a,lo<=w2n a<hi ->mem' a=mem a) ->
witness_chain mem lo hi top fs ->witness_chain mem' lo' hi top fs.
Proof.
revert top lo lo';induction fs as[|f fs IH];intros top lo lo' lower limit same chain;[exact chain|].
destruct chain as(nz&L&U&fields&prev&link&rest).
assert(off:forall i,i<88 ->w2n(top+n2w i)%w=w2n top+i)by(intros i lt;apply Yq;lia).
cbn[witness_chain];split;[exact nz|split;[lia|split;[exact U|split]]].
- destruct f;cbn[YMl]in*;rewrite(same(top+n2w 8)%w)by(rewrite off by lia;lia);[exact fields|].
rewrite(same(top+n2w 32)%w)by(rewrite off by lia;lia);exact fields.
- exists prev;split;[rewrite same by lia;exact link|].
apply(IH prev(w2n top+88));try assumption;try lia;intros a bounds;apply same;lia.
Qed.
Definition Yon free fs mode:=free+chain_work fs+mode+1.
Lemma Ya9y p q floor fs f:
floor<=q ->q+88<=p ->
Yon(q-floor) (f::fs)2<Yon(p-floor)fs 1.
Proof. unfold Yon;cbn[chain_work];destruct f;cbn[Ya9x];lia. Qed.
Lemma Ya9z free fs i:i<15 ->
Yon free(BranchFrame(i+1)::fs)2<Yon free(BranchFrame i::fs)0.
Proof. unfold Yon;cbn[chain_work Ya9x];lia. Qed.
Lemma YaA0 free fs f:
Yon free fs 0<Yon free(f::fs)0.
Proof. unfold Yon;cbn[chain_work];destruct f;cbn[Ya9x];lia. Qed.
End Q8i.

Module QbL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD.
Definition aga:=strlit "again".
Definition qhat:=strlit "qhat".
Definition YaA1:exp 64:=Cmp Equal(Var Local aga) (Const(n2w 1)).
Definition YaA2(outer lhs:exp 64)rhs change_r:=
Seq(Assign Local aga(Const(n2w 0)))
(If outer(If(Cmp Lower lhs(Panop Mul[Var Local qhat;Var Local rhs]))
(Seq(YwU qhat) (Seq(Assign Local(strlit "rhat")change_r) (Assign Local aga(Const(n2w 1)))))panLang.Skip)panLang.Skip).
Definition YaA3 {F} (s:state 64 F) :=
if bool_decide(FLOOKUP(locals s)aga=Some(ValWord(n2w 1)))then 1+Yuv w2n s qhat else 0.
Lemma YcX {F} dst e(s t:state 64 F) :
evaluate(Assign Local dst e,s)=(None,t) ->exists v,eval s e=Some v/\ t=set_var dst v s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[intros[= <-];eauto|discriminate]. Qed.
Lemma Yqd {F} g p(s t:state 64 F) :evaluate(If g p panLang.Skip,s)=(None,t) ->
(exists w,eval s g=Some(ValWord w) /\ w<>n2w 0/\ evaluate(p,s)=(None,t)) \/t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]|xs|nm xs]|];try discriminate.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb];[rewrite evaluate_eqn;intros[= <-];auto|].
intro E;left;exists w;split;[reflexivity|split;[intros ->;pose proof(proj2(bool_decide_spec _) (eq_refl(n2w 0:word 64)));congruence|exact E]].
Qed.
Lemma YaA4 {F} lhs rhs(s:state 64 F)out:
eval s(Cmp Lower lhs(Panop Mul[Var Local qhat;Var Local rhs]))=Some(ValWord out) ->
out<>n2w 0 ->exists w,Ya s qhat w/\ 0<w2n w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s lhs)as[[[l]|xs|nm xs]|],
(FLOOKUP(locals s)qhat)as[[[q]|qs|nm' qs]|]eqn:Q,
(FLOOKUP(locals s)rhs)as[[[v]|vs|n vs]|];try discriminate.
intros H nz;change(Some(ValWord(if word_cmp Lower l(q*v)%w then n2w 1 else n2w 0))=Some(ValWord out))in H.
cbn[word_cmp]in H;rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n l) (w2n(q*v)%w));[|injection H as<-;contradiction].
exists q;split;[exact Q|]. destruct(N.eqb_spec(w2n q)0);[|lia].
assert(q=n2w 0)by(apply word_eq_w2n;assumption);subst q;rewrite(proj1(WORD_MULT_CLAUSES v v))in*;change(w2n(n2w 0:word 64))with 0 in*;lia.
Qed.

Lemma YaA5 {F} (s:state 64 F)v:
eval s YaA1=Some(ValWord v) ->v<>n2w 0 ->Ya s aga(n2w 1).
Proof.
cbn[YaA1 eval];destruct(FLOOKUP(locals s)aga)as[[[w]|xs|nm xs]|]eqn:W;try discriminate.
change(Some(ValWord(if word_cmp Equal w(n2w 1)then n2w 1 else n2w 0))=Some(ValWord v) ->v<>n2w 0 ->Ya s aga(n2w 1)).
cbn[word_cmp];destruct(bool_decide(w=n2w 1))eqn:E;[apply bool_decide_spec in E;subst w;auto|intros[= <-]H;contradiction].
Qed.
Lemma YaA6 {F} outer lhs rhs ch(s t:state 64 F):
Ya s aga(n2w 1) ->evaluate(YaA2 outer lhs rhs ch,s)=(None,t) ->
YaA3 t<YaA3 s.
Proof.
intros active B;unfold YaA3;rewrite(proj2(bool_decide_spec _)active).
destruct(Ya4 _ _ _ _ B)as(m&first&rest).
destruct(YcX _ _ _ _ first)as(v& [= <-] & ->).
set(u:=set_var aga(ValWord(n2w 0))s)in*.
assert(off:bool_decide(FLOOKUP(locals u)aga=Some(ValWord(n2w 1)))=false).
{ apply Bool.not_true_is_false;rewrite bool_decide_spec;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|bad];[intros[=H];apply(f_equal(@w2n 64))in H;discriminate|contradiction]. }
destruct(Yqd _ _ _ _ rest)as[(v&_&_&inner)| ->];[|rewrite off;lia].
destruct(Yqd _ _ _ _ inner)as[(v' &cmp&nz&sub)| ->];[|rewrite off;lia].
destruct(YaA4 _ _ _ _ cmp nz)as(w&W&pos).
assert(W0:Ya s qhat w).
{ unfold Ya,u in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;destruct(decide _)in W;[discriminate|exact W]. }
pose proof(Ya7e qhat(Seq(Assign Local(strlit "rhat")ch) (Assign Local aga(Const(n2w 1))))u t w None eq_refl W sub(or_introl eq_refl))as post.
rewrite(Yv9 _ _ _ _ post),(Yv9 _ _ _ _ W0),word_sub_w2n;
[change(w2n(n2w 1:word 64))with 1;destruct(bool_decide(FLOOKUP(locals t)aga=Some(ValWord(n2w 1))));lia|apply WORD_LS;change(1<=w2n w);lia].
Qed.

Lemma YaA7 {F} outer lhs rhs ch(s t:state 64 F)r:
mapped s ->evaluate(While YaA1(YaA2 outer lhs rhs ch),s)=(r,t) ->r<>Some TimeOut ->
clock s<=1*YaA3 s+clock t.
Proof.
intros M E good;eapply(Ya5U _ _(fun st k=>mapped st/\ k=YaA3 st)1);
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u[Map ->]G nz clk B nt.
pose proof(YaA5 _ _ G nz)as active.
assert(cost:@YsN F(YaA2 outer lhs rhs ch)0).
{ apply(Ya4r Ya7j Ya7k);reflexivity. }
pose proof(cost(dec_clock st)_ _ Map B nt)as spent.
split;[cbn[clock dec_clock set_clock]in spent;lia|].
assert(pos:0<YaA3 st)by(unfold YaA3;rewrite(proj2(bool_decide_spec _)active);lia).
destruct res as[res|];[destruct res|];try exact pos.
- exfalso;exact(Ya3x(YaA2 outer lhs rhs ch)eq_refl _ _ B).
- exists(YaA3 u);split;[exact(YaA6 _ _ _ _(dec_clock st)_ active B)|split;[exact(YQ _ _ _ _ B Map)|reflexivity]].
Qed.

Fixpoint correction_site(p:prog 64) :option(prog 64) :=
match p with
|While(Cmp Equal(Var Local name) (Const w))b=>
if bool_decide(name=aga)then Some p else correction_site b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>correction_site b
|Seq a b|If _ a b=>match correction_site a with Some q=>Some q|None=>correction_site b end
|_=>None end.
Definition YaA8:=match correction_site(Yh guestFn_divmnu)with
|Some p=>p|None=>panLang.Skip end.
Lemma YaA9 {F} (s t:state 64 F)r:
mapped s ->evaluate(YaA8,s)=(r,t) ->r<>Some TimeOut ->
clock s<=1*YaA3 s+clock t.
Proof.
apply(YaA7
(Cmp Lower(Var Local(strlit "rhat")) (Const(n2w 4294967296)))
(Op Or[panLang.Shift ast.Lsl(Var Local(strlit "rhat")) (Const(n2w 32));Var Local(strlit "ujn2")])
(strlit "vsec") (Op Add[Var Local(strlit "rhat");Var Local(strlit "vtop")])).
Qed.
End QbL.

Module QfR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q8i Qa0X Qa0Y QbL.
Definition Ygv:=strlit "mode".
Definition YbJ:=strlit "top".
Definition go_key:=strlit "go".
Lemma branch_guard {F} (s:state 64 F)k w v:
Ya s k w ->eval s(Cmp Equal(Var Local k) (Const v)) =
Some(ValWord(if bool_decide(w=v)then n2w 1 else n2w 0)).
Proof. intros H;cbn[eval];rewrite H;reflexivity. Qed.
Lemma YnV {F} g p q(s:state 64 F) :
eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intros G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma YrY {F} g p q(s:state 64 F) :
eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intros G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma YaAA {F} (s:state 64 F) :
Ya s Ygv(n2w 0) ->Ya s YbJ(n2w 0) ->
evaluate(snd Ylq,s)=evaluate(Assign Local go_key(Const(n2w 0)),s).
Proof.
intros M T;cbv[Ylq snd Yh guestFn__decode_witness_node_body body].
etransitivity;[apply YnV;rewrite(branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply YnV;rewrite(branch_guard _ _ _ _ M);reflexivity|].
apply YrY;rewrite(branch_guard _ _ _ _ T);reflexivity.
Qed.
Lemma YaAB {F} (s:state 64 F) :Ya s go_key(n2w 0) ->
evaluate(witness_scan,s)=(None,s).
Proof.
intros H;unfold witness_scan;rewrite evaluate_eqn;cbn[evaluate_body].
change(eval s(fst Ylq))with(eval s(Cmp NotEqual(Var Local go_key) (Const(n2w 0)))).
cbn[eval];rewrite H;reflexivity.
Qed.
End QfR.

Module Qa0Z.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i QZ QaG QaK QfR QbL.
Definition YaAC:exp 64:=RField 1(Var Local(strlit "d")).
Definition YaAD:=match snd Ylq with
|If _(DecCall _ _ _ _(If _ _ p))_=>p|_=>panLang.Skip end.
Lemma YaAE {F} (s t:state 64 F)addr rhs q top lo hi fs f:
eval s addr=Some(ValWord q) ->eval s rhs=Some(ValWord top) ->q<>n2w 0 ->
w2n q+88<=lo ->lo<=hi ->hi<=dimword 64 ->
YMl(memory s)q f ->witness_chain(memory s)lo hi top fs ->
evaluate(Store addr rhs,s)=(None,t) ->witness_chain(memory t) (w2n q)hi q(f::fs).
Proof.
intros A V nz before valid bound fields chain E.
destruct(YbH _ _ _ _ _ _ A V E)as(_&link&other).
assert(sep:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i range eq;apply(f_equal w2n)in eq;rewrite Yq in eq by lia;lia. }
cbn[witness_chain];split;[exact nz|split;[lia|split;[lia|split]]].
- destruct f;cbn[YMl]in*;rewrite other by(apply sep;lia);[exact fields|].
rewrite(other(q+n2w 32)%w)by(apply sep;lia);exact fields.
- exists top;split;[exact link|];apply(YH9 fs(memory s) (memory t)lo);try assumption.
intros a range;apply other;intros ->;lia.
Qed.
Definition YaAF f:word 64:=match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 0 end.
Lemma YaAG {F} (s t:state 64 F)q f:Ya s YbJ q ->YMl(memory s)q f ->
evaluate(If(Cmp Equal(panLang.Load One(increment YbJ(n2w 8))) (Const(n2w 1)))
(Assign Local(strlit "slot") (Const(n2w 1))) (Assign Local(strlit "slot") (Const(n2w 0))),s)=(None,t) ->
t=set_var(strlit "slot") (ValWord(YaAF f))s.
Proof.
intros W K E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
change(eval s(increment YbJ(n2w 8)))with(eval s(increment YbJ(n2w 8)))in E.
rewrite(Ybd _ _ _ _ W)in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(classical_dec(pred_set.IN(q+n2w 8)%w(memaddrs s)));[|discriminate E].
destruct f;cbn[YMl]in K;[rewrite K in E|destruct K as(_&kind&_);rewrite kind in E].
change(evaluate(Assign Local(strlit "slot") (Const(n2w 1)),s)=(None,t))in E.
2:change(evaluate(Assign Local(strlit "slot") (Const(n2w 0)),s)=(None,t))in E.
all:
destruct(YcX _ _ _ _ E)as(v& [= <-] & ->);reflexivity.
Qed.

Theorem YaAH {F} (s t:state 64 F)tag q top floor lo hi fs f:
FLOOKUP(locals s) (strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
Ya s YbJ top ->q<>n2w 0 ->floor<=w2n q ->w2n q+88<=lo ->lo<=hi ->hi<=dimword 64 ->
YMl(memory s)q f ->witness_chain(memory s)lo hi top fs ->
evaluate(YaAD,s)=(None,t) ->
witness_chain(memory t) (w2n q)hi q(f::fs) /\
Ya t YbJ q/\ Ya t Ygv(n2w 2) /\ Ya t(strlit "slot") (YaAF f) /\
globals t=globals s/\ Yon(w2n q-floor) (f::fs)2<Yon(lo-floor)fs 1.
Proof.
intros D T nz floor_le before valid limit fields chain E.
destruct(Ya4 _ _ _ _ E)as(u&link&U);destruct(Ya4 _ _ _ _ U)as(v&top_set&V);
destruct(Ya4 _ _ _ _ V)as(z&choose&mode_set).
assert(A:eval s(Op Add[YaAC;Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaAC eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(YaAE s u _(Var Local YbJ)q top lo hi fs f A T nz before valid limit fields chain link)as extended.
destruct(Ybj _ _ _ _ link)as(L&G).
destruct(YcX _ _ _ _ top_set)as(p&P& ->).
cbn[eval]in P;rewrite L,D in P;injection P as<-.
set(entry:=set_var _ _ u)in choose.
assert(new_top:Ya entry YbJ q)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(new_fields:YMl(memory entry)q f)by exact(proj1(proj2(proj2(proj2 extended)))).
pose proof(YaAG entry z q f new_top new_fields choose)as ->.
destruct(YcX _ _ _ _ mode_set)as(v& [= <-] & ->).
split;[exact extended|];unfold Ya,entry,Ygv,YbJ;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;try exact G;apply Ya9y;assumption.
Qed.
End Qa0Z.
