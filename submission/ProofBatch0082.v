From Candidate Require Import ProofBatch0012 ProofBatch0007 ProofBatch0059 ProofBatch0000 ProofBatch0013 ProofBatch0062 ProofBatch0051 ProofBatch0040 ProofBatch0055 ProofBatch0009 ProofBatch0003 ProofBatch0002 ProofBatch0025 ProofBatch0045 ProofBatch0035 ProofBatch0023 ProofBatch0066 ProofBatch0056 ProofBatch0014 ProofBatch0046 ProofBatch0034 ProofBatch0021 ProofBatch0064 ProofBatch0072 ProofBatch0039 ProofBatch0024 ProofBatch0057 ProofBatch0022 ProofBatch0049 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0006 ProofBatch0018 ProofBatch0011 ProofBatch0037 ProofBatch0036 ProofBatch0008 ProofBatch0010 ProofBatch0058 ProofBatch0005 ProofBatch0032 ProofBatch0063 ProofBatch0075 ProofBatch0073 ProofBatch0074 ProofBatch0078 ProofBatch0019 ProofBatch0077 ProofBatch0076 ProofBatch0067 ProofBatch0071 ProofBatch0065 ProofBatch0026 ProofBatch0001 ProofBatch0060 ProofBatch0069 ProofBatch0081 ProofBatch0052 ProofBatch0053 ProofBatch0061 ProofBatch0044 ProofBatch0050 ProofBatch0038 ProofBatch0020 ProofBatch0029 ProofBatch0041 ProofBatch0042 ProofBatch0043 ProofBatch0068 ProofBatch0070 ProofBatch0079 ProofBatch0080 ProofBatch0017 ProofBatch0015 ProofBatch0027 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module QbAP.
Import Base.
Import words.
Import mlstring.
Import panLang.
Import panSem.
Import QaN QJ Qa2 QN QT.

Open Scope N_scope.

Section LinearPrefix.
Variables(mark atom:prog 64->bool) (binding:funname->bool).

Fixpoint lexical_spine_frame_check(p:prog 64):bool:=
if mark p then true else
match p with
|Seq a b=>atom a&&lexical_spine_frame_check b
|Dec _ _ _ b=>lexical_spine_frame_check b
|DecCall _ _ f _ b=>binding f&&lexical_spine_frame_check b
|_=>false
end.

Context {F:Type}(root:prog 64)(start:state 64 F)(cell:word 64).
Hypothesis atoms:forall p s t,
lreach root start p s ->atom p=true ->
evaluate(p,s)=(None,t) ->memory t cell=memory s cell.
Hypothesis calls:forall k sh f args tail s b ls rt value mid,
lreach root start(DecCall k sh f args tail)s ->binding f=true ->
QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
memory mid cell=memory s cell.

Theorem YfCJ p(s finish:state 64 F)target:
lexical_spine_frame_check p=true ->lreach root start p s ->
caller_path mark target finish p s ->memory finish cell=memory s cell.
Proof.
intros Check Visit Path;induction Path as[
|key sh e body st val Unmarked Eval Shape Tail IH
|left right st mid Unmarked Eval Tail IH
|key sh f args body st pc ls rt val mid Unmarked Entry Eval Shape Ret Tail IH].
- reflexivity.
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
assert(At:lreach root start body(set_var key val st)).
{ exact(lrs _ _ _ _ _ _ Visit(l_dec _ _ _ _ _ _ Eval Shape)). }
exact(IH Check At).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Left&Right).
pose proof(atoms left st mid(lrs _ _ _ _ _ _ Visit(l_seql _ _ _))Left Eval)as Before.
exact(eq_trans(IH Right(lrs _ _ _ _ _ _ Visit(l_seqr _ _ _ _ Eval)))Before).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Call&Rest).
pose proof(calls key sh f args body st pc ls rt val mid Visit Call Entry Eval)as Before.
exact(eq_trans(IH Rest(lrs _ _ _ _ _ _ Visit(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Eval Shape Ret)))Before).
Qed.
End LinearPrefix.
End QbAP.

Module QbAQ.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa Qaio Qfd Qbo Qaag Qa2b QeY Qay Qa0 QfI Qag QcD Qa0M QaZ QaK Qam Qac QJ Qao Qaf QN QT QU QG QcH.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition YfCK:=Yh guestFn_move_ether.
Local Definition YfCL key:list(exp 64):=
[panLang.Load Yg9(Op asm.Add[Var Local key;Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition YfCM key addr tail:prog 64:=
DecCall key One(strlit "get_account")[Var Local addr]tail.
Local Definition YfCN key addr:prog 64:=
panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local addr;Var Local key].
Local Definition YfCO:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YfCP:prog 64:=
panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")(YfCL(strlit "r")).
Local Definition YfCQ:prog 64:=
YfCM(strlit "r")(strlit "recipient")
(Seq(Y89(strlit "r"))(Seq YfCP
(Seq(Ydct(strlit "r"))(Seq(YfCN(strlit "r")(strlit "recipient"))YfCO)))).
Local Definition YfCR:prog 64:=
DecCall(strlit "nb")Yg9(strlit "u256_sub")(YfCL(strlit "s"))
(Seq(Ydct(strlit "s"))(Seq(YfCN(strlit "s")(strlit "sender"))YfCQ)).
Local Definition YfCS:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition YfCT:prog 64:=
DecCall(strlit "lt")One(strlit "u256_lt")(YfCL(strlit "s"))
(Seq YfCS(Seq(Y89(strlit "s"))YfCR)).

Local Example move_ether_shape:
YfCK=YfCM(strlit "s")(strlit "sender")YfCT.
Proof. reflexivity. Qed.

Local Example get_account_decl:
FLOOKUP Yi(strlit "get_account")=
Some([(strlit "addr",One)],(Yh guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example commit_decl:
FLOOKUP Yi(strlit "modify_state_commit")=
Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example add_decl:
FLOOKUP Yi(strlit "u256_add")=
Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_u256_add,Yg9)).
Proof. vm_compute;reflexivity. Qed.
Local Example move_decl:
FLOOKUP Yi(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Yg9)],(YfCK,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi YfCK.

Definition YfCU {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->
reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Local Lemma YfCV {F} root(start s t:state 64 F)key addr tail ret a:
code s=Yi ->YfCU root start a ->
reached root start(YfCM key addr tail)s ->
evaluate(YfCM key addr tail,s)=(Some(panSem.Return ret),t) ->
exists en last:state 64 F,reached root start tail en/\
evaluate(tail,en)=(Some(panSem.Return ret),last) /\memory en a=memory s a/\
memory t a=memory last a.
Proof.
intros Code Summary At Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof(Yai s _ _ _ _ _ _ _ _ Code get_account_decl Lookup)as ->.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,last end.
split;[exact Post|split;[exact Tail|split;[|exact(f_equal(fun x=>memory x a)Frame)]]].
exact(Summary _ _ mid value(or_introl eq_refl)Read Get).
Qed.

Local Lemma YfCW {F} root(start s t:state 64 F)key addr a:
code s=Yi ->YfCU root start a ->
reached root start(YfCN key addr)s ->
evaluate(YfCN key addr,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Summary At Run.
destruct(Yc1 s t None(strlit "modify_state_commit")[Var Local addr;Var Local key]Run)
as(body&ls&rt&value&out&Enter&Body&Frame&_).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai s _ _ _ _ _ _ _ _ Code commit_decl Lookup)as ->.
assert(Visit:reached root start(Yh guestFn_modify_state_commit)
(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter)). }
change(memory(Yl t)a=memory s a);rewrite Frame.
exact(Summary _ _ out value(or_intror eq_refl)Visit Body).
Qed.

Local Lemma YfCX {F} root(start s t:state 64 F)p q ret:
no_return p=true ->reached root start(Seq p q)s ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(panSem.Return ret),t) /\
reached root start p s/\reached root start q mid.
Proof.
intros No At Run.
destruct(Ydq _ _ _ _ _
(fun s t value E=>no_return_sound(p,s)No _ _ E value eq_refl)Run)as(mid&First&Rest).
exists mid;split;[exact First|split;[exact Rest|split]].
- exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)).
Qed.

Local Lemma YfCY {F}(s t:state 64 F):
evaluate(YfCS,s)=(None,t) ->memory t=memory s.
Proof.
unfold YfCS;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body].
- repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
- intros[= <-];reflexivity.
Qed.

Local Lemma YfCZ input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start root scope ->
YfCU root scope a ->scratchStart<=w2n a ->
reached root scope YfCQ s ->
evaluate(YfCQ,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run.
pose proof(YP QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(YfCV root scope s t _ _ _ ret a
(YP root scope ScopeCode _ _ At)Summary At Run)as(en&final&En&Tail&Before&Exit).
destruct(YfCX _ _ _ _(Y89(strlit "r"))_ ret eq_refl En Tail)
as(mid&Copy&Next&AtCopy&AtNext).
destruct(Ydcv input ctxt initial k(strlit "r")en mid a D(Yn _ _ _ _ _ _ Root AtCopy)
(YP root scope ScopeCode _ _ AtCopy)Above Copy)as(base&Bound&Fit&Copied).
destruct(YfCX _ _ _ _ YfCP _ ret eq_refl AtNext Next)
as(sum&Add&StoreTail&AtAdd&AtStore).
pose proof(YP root scope ScopeCode _ _ AtAdd)as Cm.
destruct(Yc1 mid sum(Some(strlit "nb"))(strlit "u256_add")(YfCL(strlit "r"))Add)
as(body&ls&rt&value&out& (vs&Args&Lookup&Clock) &Pure&Frame&Bind).
rewrite Cm in Lookup.
pose proof(@Yta _ 8(strlit "u256_add")eq_refl vs body ls rt
Lookup(set_locals ls(dec_clock mid))out _ Cm Pure)as Same.
assert(SumMemory:memory sum=memory mid).
{ change(memory(Yl sum)=memory mid);rewrite Frame;exact(f_equal fst Same). }
assert(Ptr:Ya sum(strlit "r")base).
{ unfold Ya in*;rewrite Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Bound. }
destruct(YaUM mid sum(strlit "nb")(strlit "u256_add")(YfCL(strlit "r"))
_ _ _ ltac:(rewrite Cm;exact add_decl)Add)as(word&Value&Shape).
destruct(YfCX _ _ _ _(Ydct(strlit "r"))_ ret eq_refl AtStore StoreTail)
as(updated&Write&CommitTail&_&CommitAt).
pose proof(Ydcu sum updated(strlit "r")base word a
Ptr Value Shape Fit Above Write)as Record.
destruct(YfCX _ _ _ _(YfCN(strlit "r")(strlit "recipient"))_ ret eq_refl CommitAt CommitTail)
as(committed&Commit&Return&Reached&_).
pose proof(YfCW root scope updated committed(strlit "r")(strlit "recipient")a
(YP root scope ScopeCode _ _ Reached)Summary Reached Commit)as Cmtd.
change(evaluate(panLang.Return(Const(n2w 0)),committed)=(Some(panSem.Return ret),final))in Return.
apply Ypb in Return;subst final.
rewrite Exit;change(memory committed a=memory s a).
rewrite Cmtd,Record,SumMemory,Copied,Before;reflexivity.
Qed.

Theorem YfCa input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start root scope ->
YfCU root scope a ->scratchStart<=w2n a ->
reached root scope YfCK s ->
evaluate(YfCK,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run;rewrite move_ether_shape in At,Run.
pose proof(YP QG.entry_call start Code _ _ Root)as ScopeCode.
destruct(YfCV root scope s t _ _ _ ret a
(YP root scope ScopeCode _ _ At)Summary At Run)as(en&final&En&Tail&Before&Exit).
destruct(YeN _ _ _ _ _ _ _ _ _ _ En Tail)
as(vs&body&ls&rt&flag&out&last&A&L&_&Pure&AtTest&TestTail&Last&_).
pose proof(YP root scope ScopeCode _ _ En)as Ce.
rewrite Ce in L.
pose proof(@Yta _ 8(strlit "u256_lt")eq_refl vs body ls rt
L(set_locals ls(dec_clock en))out _ Ce Pure)as TestMem.
lazymatch type of TestTail with evaluate(_,?state)=_=>set(tested:=state)in*end.
destruct(YfCX _ _ _ _ YfCS _ ret eq_refl AtTest TestTail)
as(passed&Test&Continue&_&Passed).
destruct(YfCX _ _ _ _(Y89(strlit "s"))_ ret eq_refl Passed Continue)
as(copied&Copy&Sub&AtCopy&AtSub).
destruct(Ydcv input ctxt initial k(strlit "s")passed copied a D(Yn _ _ _ _ _ _ Root AtCopy)
(YP root scope ScopeCode _ _ AtCopy)Above Copy)as(base&Bound&Fit&CopyMem).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtSub Sub)
as(vs1&b1&ls1&rt1&word&result&post&A1&L1&_&Pure1&AtStore&StoreTail&End&_).
pose proof(YSh(strlit "nb")Yg9(strlit "u256_sub") (YfCL(strlit "s"))_ copied last ret vs1 b1 ls1 rt1 word result Sub A1 L1 Pure1)as Shape.
pose proof(YP root scope ScopeCode _ _ AtSub)as Cs.
rewrite Cs in L1.
pose proof(@Yta _ 8(strlit "u256_sub")eq_refl vs1 b1 ls1 rt1
L1(set_locals ls1(dec_clock copied))result _ Cs Pure1)as SubMem.
lazymatch type of StoreTail with evaluate(_,?state)=_=>set(bound:=state)in*end.
assert(Ptr:Ya bound(strlit "s")base).
{ unfold bound,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Value:FLOOKUP(locals bound)(strlit "nb")=Some word).
{ unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YfCX _ _ _ _(Ydct(strlit "s"))_ ret eq_refl AtStore StoreTail)
as(updated&Write&CommitTail&_&CommitAt).
pose proof(Ydcu bound updated(strlit "s")base word a
Ptr Value Shape Fit Above Write)as StoreMem.
destruct(YfCX _ _ _ _(YfCN(strlit "s")(strlit "sender"))_ ret eq_refl CommitAt CommitTail)
as(committed&Commit&Recip&Reached&R).
pose proof(YfCW root scope updated committed(strlit "s")(strlit "sender")a
(YP root scope ScopeCode _ _ Reached)Summary Reached Commit)as CommitMem.
rewrite Exit;change(memory(Yl final)a=memory s a);rewrite Last.
change(memory(Yl last)a=memory s a);rewrite End.
change(memory post a=memory s a).
rewrite(YfCZ input ctxt initial k root scope committed post ret a D Code Root Summary Above R Recip),
CommitMem,StoreMem.
change(memory result a=memory s a).
pose proof(f_equal fst SubMem)as SubSame.
change(memory result=memory copied)in SubSame.
rewrite SubSame,CopyMem,(YfCY _ _ Test).
pose proof(f_equal fst TestMem)as TestSame.
change(memory out=memory en)in TestSame.
change(memory out a=memory s a);rewrite TestSame;exact Before.
Qed.




Import Qe8 QaU Qaa.

Local Example move_ether_quiet:YeH(strlit "move_ether")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfCb input ctxt initial k site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->
reached QG.entry_call start site caller ->
YN site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
(reached QG.entry_call start YfCK(set_locals ls(dec_clock caller)) ->
YfCU YfCK(set_locals ls(dec_clock caller))a) ->
scratchStart<=w2n a ->
forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->
Yaf outcome ->memory t a=memory caller a.
Proof.
intros D start Code Visit Called Entry Summary Above outcome t Run Flow.
pose proof(YP _ _ Code _ _ Visit)as CallerCode.
destruct outcome as[[| | | |ret|tag payload|event]|];cbn[Yaf]in Flow;try contradiction.
2:{ subst tag;exfalso.
pose proof(YrU caller(strlit "move_ether")args body ls rt CallerCode Entry move_ether_quiet)as Quiet.
exact(Yjw(body,set_locals ls(dec_clock caller))CallerCode Quiet _ _ Run payload eq_refl). }
pose proof Entry as(vs&Args&Lookup&Tick).
pose proof(Yai caller _ _ _ _ _ _ _ _ CallerCode move_decl Lookup)as ->.
assert(Edge:child_run site caller YfCK(set_locals ls(dec_clock caller))).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit Edge)as Actual.
exact(YfCa input ctxt initial k YfCK
(set_locals ls(dec_clock caller))(set_locals ls(dec_clock caller))t ret a
D Code Actual(Summary Actual)Above(reached_root _ _)Run).
Qed.
End QbAQ.

Module Qj4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QwJ QdG QbAQ QjU Qjt Qap QacM QQv Qbw Qbg QaU Qag QJ Qao Qaf Qaa QG QN QT Qax Qdv.

Open Scope N_scope.
Local Opaque evaluate.

Definition YfCc(p:prog 64):bool:=
match p with Call _ f _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Definition YfCd:=
let fs:=call_closure 5000[](Qdv.callees prologue)in fun f=>existsb(fun g=>bool_decide(g=f))fs.
Local Definition YfCe f:=
prologue_reads f||bool_decide(f=strlit "move_ether").

Local Example transfer_prefix_checked:
forallb(YaG YfCc YfCd)(functions guestAst)=true/\
reached_prefix_check YfCc YfCd
(arithmetic_read_only prologue_reads)YfCe prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YfCf {F}(start en:state 64 F)a:Prop:=
forall site s args body ls rt,
reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
reached QG.entry_call start(Yh guestFn_move_ether)(set_locals ls(dec_clock s)) ->
YfCU(Yh guestFn_move_ether)(set_locals ls(dec_clock s))a.

Import Qdh.
Definition Ywz {F}(en:state 64 F)a:=forall site caller args body ls rt,
reached prologue en site caller ->YN site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->forall outcome t,
evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->Yaf outcome ->memory t a=memory caller a.

Lemma YfCg input ctxt initial k en a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start prologue en ->scratchStart<=w2n a ->
YfCf start en a ->Ywz en a.
Proof.
intros D start Pro High Sites p s args b ls sh At Here Enter.
exact(YfCb input ctxt initial k p s args b ls sh a D
(evaluate_decls_functions _ guestAst initial D)(Yn _ _ _ _ _ _ Pro At)Here Enter
(Sites p s args b ls sh At Here Enter)High).
Qed.

Theorem YfCh input ctxt initial k en s site a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->
Ywz en a ->scratchStart<=w2n a ->
reached prologue en site s ->YfCc site=true ->
memory s a=memory en a.
Proof.
intros D start Root Transfer Above Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YP _ _ C0 _ _ Root)as C.
pose proof(transfer_prefix_checked)as(Closed&Prefix).
refine(reached_prefix_sound YfCc YfCd
(arithmetic_read_only prologue_reads)YfCe prologue en
(Ymt a(memory en a))(YwX a(memory en a))_ _ Closed prologue Prefix
en site s C(reached_root _ _)eq_refl Visit Here).
- intros p Pure u outcome t At Prior Run Flow.
apply(YwX _ _ u t);[|exact Prior].
exact(Ydk prologue_reads YbMk p Pure u t outcome
(YP _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold YfCe in Summary;apply orb_true_iff in Summary as[Pure|Move].
+pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(YP _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(YwX _ _ u t);[|exact Prior].
exact(YbMk f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+apply bool_decide_spec in Move;subst f;unfold Ymt in*.
rewrite(Transfer p u args body ls rt At Called Enter outcome t Run Flow).
exact Prior.
Qed.







Theorem YfCi input ctxt initial k en site s ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->YH ev ->YgM en ev a ->
(forall cell,w2n a<w2n cell ->Ywz en cell) ->
scratchStart<=w2n a ->reached prologue en site s ->YfCc site=true ->
YgM s ev a.
Proof.
intros D start Root Record Logs Transfer Above Visit Here.
apply(Ytv en s ev a Record Logs).
intros cell Later;assert(High:scratchStart<=w2n cell)by lia.
exact(YfCh input ctxt initial k en s site cell D Root
(Transfer cell Later)High Visit Here).
Qed.
End Qj4.

Module QbAR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qax QaT Qck Qbk Qdv Qj4 QdG Qaf Qao QJ QN Qam.

Open Scope N_scope.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition emitting f:=bool_decide(f=emit_name).

Local Definition emit_mark(p:prog 64):bool:=
match p with
|DecCall k One f[Var Local amount] (Seq(If _(panLang.Return _)Skip)
(DecCall log One alloc[Const bytes]_)) =>
bool_decide(k=strlit "z")&&bool_decide(f=strlit "u256_is_zero")&&
bool_decide(amount=strlit "amount")&&bool_decide(log=strlit "log")&&
bool_decide(alloc=strlit "alloc")&&bool_decide(bytes=n2w 40)
|_=>false
end.

Local Definition append_mark(p:prog 64):bool:=
match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
|_=>false
end.

Local Definition YfCj(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>emitting f|_=>false end.

Local Definition YfCk:=
Eval vm_compute in call_closure 5000[](Qdv.callees prologue).
Local Definition YfCl f:=existsb(fun n=>bool_decide(n=f))YfCk.

Local Example append_needs_emit:
forallb(cut_entry emit_mark append_mark YfCl)(functions guestAst)=true/\
Ye7 emit_mark append_mark YfCl prologue=true/\
YeZ emit_mark prologue=[emit_body].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example append_emit_incoming:
forallb(YqF emit_mark emitting)(functions guestAst)=true/\
forallb(YaG(YhU emit_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU emit_mark(fun _=>false))(fun _=>true)prologue=true/\
emit_mark prologue=false/\
forallb(YaG YfCj YfCl)(functions guestAst)=true/\
excludes_site YfCj YfCl prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi guestAst.

Theorem YfCm {F}(en s:state 64 F)site xs:
code en=Yi ->reached prologue en site s ->YN site(strlit "log_append")xs ->
exists p caller args ls rt,
reached prologue en p caller/\YfCc p=true/\
YN p emit_name args/\QJ.entry_call caller emit_name args emit_body ls rt/\
reached emit_body(set_locals ls(dec_clock caller))site s.
Proof.
intros Code Visit Called.
assert(Target:append_mark site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct append_needs_emit as(Closed&Start&Sites).
assert(Past:Ye7 emit_mark append_mark YfCl site=false).
{ destruct site;cbn[append_mark Ye7]in*;try discriminate Target;
rewrite Target;cbn[negb andb];try reflexivity.
rewrite orb_false_r;apply bool_decide_spec in Target;subst m0.
unfold emit_mark;
repeat match goal with|-context[match ?x with _=>_ end]=>is_var x;destruct x;try reflexivity end;rewrite ?Bool.andb_false_r;reflexivity. }
destruct(Yfm _ _ _ Closed _ _ _ _ Code Start Past Visit)as(q&inner&Mark&Prefix&Suffix).
pose proof(Yc5 _ _ _ _ _ Code Prefix Mark)as Member.
rewrite Sites in Member;destruct Member as[<-|[]].
destruct append_emit_incoming as(Decl&Parents&Root&Off&NoBound&Clean).
destruct(Yf8 emit_mark(fun _=>false)emitting Decl Parents prologue en inner _
Code Root Off Prefix Mark)
as(p&caller&Path&_& [No|(f&args&ls&rt&Name&Here&Entry& ->)]);
[discriminate No|].
apply bool_decide_spec in Name;subst f.
exists p,caller,args,ls,rt;split;[exact Path|split;[|auto]].
pose proof(YaT _ _ NoBound prologue en p caller Code Clean Path)as Ordinary.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];
[reflexivity|discriminate Ordinary].
Qed.

Definition YfCn(p:prog 64):bool:=
match p with Seq head tail=>append_mark head&&negb(append_mark tail)|_=>false end.

Local Example append_parent_checked:
forallb(YqF append_mark(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhU append_mark YfCn)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU append_mark YfCn)(fun _=>true)emit_body=true/\
append_mark emit_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YfCo {F}(en s:state 64 F)site xs:
code en=Yi ->reached emit_body en site s ->YN site(strlit "log_append")xs ->
exists p,reached emit_body en p s/\YfCn p=true.
Proof.
intros Code Visit Called.
assert(Mark:append_mark site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct append_parent_checked as(Decl&Parents&Root&Off).
destruct(Yf8 append_mark YfCn(fun _=>false)Decl Parents
emit_body en s site Code Root Off Visit Mark)
as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YfCn]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YfCn;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
End QbAR.

Module QbAS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import SourceSemantics Parameters.
Import QbJ QfI QT QU Qax QaK QaG Qbl QbI Qaw QbAR Qaf Qao QJ Qac Qaa QN QNf QG Qae.

Open Scope N_scope.

Local Definition YKx:=Yh guestFn_emit_transfer_log.
Definition YfCp:=
match YKx with
|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ suffix)))=>suffix
|_=>Skip
end.
Local Definition YfCq:prog 64:=Store(increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address")).
Local Definition YfCr:prog 64:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq YfCq YfCp).
Local Definition YfCs:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip.
Local Example emitter_prefix_shape:
YKx=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq YfCs YfCr).
Proof. reflexivity. Qed.

Local Definition YfCt f:=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "u256_is_zero")
||bool_decide(f=strlit "trap_with").
Local Example before_payload_closed:
forallb(YaG YfCn YfCt)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque YKx YfCp evaluate.

Local Lemma YfCu {F} key sh f args tail(en s:state 64 F)q:
code en=Yi ->YfCt f=true ->
YfCn(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en q s ->YfCn q=true ->
exists b ls rt value done_,
QJ.entry_call en f args b ls rt/\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return value),done_) /\
child_run(DecCall key sh f args tail)en tail(set_var key value(set_locals(locals en)done_)) /\
reached tail(set_var key value(set_locals(locals en)done_))q s.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeq _ _ before_payload_closed _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaT _ _ before_payload_closed body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No;congruence.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Step|exact Rest]]].
Qed.

Local Lemma YfCv {F} first tail(en s:state 64 F)q:
code en=Yi ->YfCn(Seq first tail)=false ->
excludes_site YfCn YfCt first=true ->
reached(Seq first tail)en q s ->YfCn q=true ->
exists mid,evaluate(first,en)=(None,mid) /\reached tail mid q s.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaT _ _ before_payload_closed _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma YfCw {F}(s t:state 64 F):
evaluate(YfCs,s)=(None,t) ->t=s.
Proof.
intro Run;unfold YfCs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;
try(destruct(_<=?_)in Run);congruence.
Qed.

Theorem YfCx input ctxt initial k en q s a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start YKx en ->
scratchStart<=w2n a ->reached YKx en q s ->YfCn q=true ->
exists entry log,
reached QG.entry_call start YfCp entry/\
reached YfCp entry q s/\
Ya entry(strlit "log")log/\w2n log+40<=scratchStart/\
memory entry a=memory en a.
Proof.
intros D start Code Visit High Within Mark.
pose proof(YP _ _ Code _ _ Visit)as Ce.
rewrite emitter_prefix_shape in Visit,Within.
destruct(YfCu(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq YfCs YfCr)en s q Ce eq_refl eq_refl Within Mark)
as(b&ls&rt&value&tested&TestEntry&Test&Step&Rest).
pose proof TestEntry as(vs&Args&Lookup&Tick);rewrite Ce in Lookup.
pose proof(@Yta _ 2(strlit "u256_is_zero")eq_refl vs b ls rt
Lookup(set_locals ls(dec_clock en))tested _ Ce Test)as Pure.
assert(TestMem:memory tested=memory en)by exact(f_equal fst Pure).
lazymatch type of Rest with reached _ ?st _ _=>set(guard_entry:=st)in*end.
assert(Cguard:code guard_entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)Ce).
destruct(YfCv YfCs YfCr guard_entry s q Cguard eq_refl eq_refl Rest Mark)
as(mid&Guard&Reserve).
assert(AtReserve:reached QG.entry_call start YfCr mid).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit Step)(seq_right_run _ _ _ _ Guard)). }
pose proof(YP _ _ Code _ _ AtReserve)as Cm.
destruct(Ydco input ctxt initial k(strlit "log")One[Const(n2w 40)]
(Seq YfCq YfCp)mid D AtReserve)as(hp&Ptr&_&Upper&_).
destruct(YfCu(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq YfCq YfCp)mid s q Cm eq_refl eq_refl Reserve Mark)
as(body&sl&sh&v&allocated&AllocEntry&Allocation&AllocStep&Body).
pose proof AllocEntry as(values&Operands&L&Clock);injection Operands as<-.
rewrite Cm in L;destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdT(set_locals sl(dec_clock mid))allocated(n2w 40)v Cm Narg Allocation)
as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yab hp(n2w 40)))in Room.
change(w2n(Yab hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with reached _ ?st _ _=>set(first_store:=st)in*end.
assert(Cstore:code first_store=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm).
destruct(YfCv YfCq YfCp first_store s q Cstore eq_refl eq_refl Body Mark)
as(entry&StoreRun&Suffix).
pose proof(reached_child _ _ _ _ _ _ AtReserve AllocStep)as AtStore.
assert(AtWord:reached QG.entry_call start YfCq first_store)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:YhL first_store(strlit "vm_system_address")).
{ apply(YqJ _ _ _ _ _ AtWord).
change(YhL initial(strlit "vm_system_address")).
refine(Y08 _ guestAst _ initial false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address&Address).
assert(Destination:Ya first_store(strlit "log")hp).
{ unfold first_store,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbH first_store entry(increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address"))(hp+n2w 0)%w address
(Ybd first_store _ hp(n2w 0)Destination)Address StoreRun)as(_&_&Keep).
assert(Outside:a<>hp)by(intro Eq0;apply(f_equal w2n)in Eq0;lia).
exists entry,hp;split;[exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun))|].
split;[exact Suffix|split;[|split;[lia|]]].
- unfold Ya in*;rewrite(proj1(Ybj _ _ _ _ StoreRun));exact Destination.
- rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory allocated a=memory en a);rewrite Same.
change(memory mid a=memory en a);rewrite(YfCw _ _ Guard).
exact(f_equal(fun m=>m a)TestMem).
Qed.

Import Qjt QjU Qap Qj4 QdG.

Theorem YfCy input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start prologue en ->
YH ev ->YgM en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->Ywz en cell) ->
(forall entry log p s cell,
reached QG.entry_call start YfCp entry ->
Ya entry(strlit "log")log ->w2n log+40<=scratchStart ->
scratchStart<=w2n cell ->reached YfCp entry p s ->
YfCn p=true ->memory s cell=memory entry cell) ->
forall site s xs,reached prologue en site s ->YN site(strlit "log_append")xs ->
YgM s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer Payload site s xs Visit Append.
pose proof(YP _ _ Code _ _ Root)as Ce.
destruct(YfCm en s site xs Ce Visit Append)
as(p&caller&args&ls&rt&AtCall&MarkCall&Here&Enter&Inside).
pose proof(YfCi input ctxt initial k en p caller ev a
D Root Record Fresh Transfer Above AtCall MarkCall)as Initial.
apply(Ytv caller s ev a Record Initial).
intros cell Later.
set(entered:=set_locals ls(dec_clock caller))in*.
assert(Centered:code entered=Yi)by exact(YP prologue en Ce _ _ AtCall).
assert(Invoke:child_run p caller YKx entered).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtCall)Invoke)as Actual.
destruct(YfCo entered s site xs Centered Inside Append)as(q&Before&Mark).
assert(High:scratchStart<=w2n cell)by lia.
destruct(YfCx input ctxt initial k entered q s cell
D Code Actual High Before Mark)as(t&log&Start&Path&Log&Fit&Prefix).
rewrite(Payload t log q s cell Start Log Fit High Path Mark),Prefix;reflexivity.
Qed.







Import QaB.

Local Definition YfCz p:=
YfCn p&&negb(Ykz "log_append" p).

Local Example emitter_append_form_checked:
forallb(YaG YfCz(fun _=>true))(functions guestAst)=true/\
excludes_site YfCz(fun _=>true)YfCp=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YfD0 {F}(en s:state 64 F)p:
code en=Yi ->reached YfCp en p s ->
YfCn p=true ->Ykz "log_append" p=true.
Proof.
intros Code Visit Mark;destruct emitter_append_form_checked as(Closed&Safe).
pose proof(YaT _ _ Closed _ _ _ _ Code Safe Visit)as Form.
unfold YfCz in Form;rewrite Mark in Form;apply Bool.negb_false_iff;exact Form.
Qed.
End QbAS.

Module QbAT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiA Qxu Qm6 QFV QGI QDt Qvq QAO Qwz QayB Qe8 Qdv QdW Qag Qac QfI QNf Qcv QJ Qao Qaf Qaa QG QN QT Qbu Qax QoO Qnf Qa2 Qci QmZ SiteEm QbX QdZ QbI Qaw Qfd Qay QaK QaG Qd9 QU Qae QbJ QcH.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=Yh guestFn_emit_transfer_log.
Local Definition YfD1:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))
(panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition YfD2:prog 64:=
Store(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])(Var Global(strlit "vm_system_address")).
Local Definition YPe:=
match emit_body with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Local Definition YfD3:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq YfD2 YPe).
Local Example emit_lexical_path:
emit_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq YfD1 YfD3).
Proof. reflexivity. Qed.

Local Definition summarized(_:funname):bool:=true.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition ordinary(_:funname):bool:=false.
Local Definition YfD4 f args:=
if bool_decide(f=strlit "log_append")then Some[]
else wreq1 f args.
Local Definition emit_calls:=map strlit["alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition YfD5:senv:=[(strlit "log",One)].
Local Definition YfD6:renv:=[(strlit "log",40)].
Local Definition YfD7:=
let fs:=call_closure 5000[] [emit_name]in fun f=>memb f fs.
Local Definition YfD8 p:=negb(YeSf p).
Local Definition YfD9(p:prog 64):bool:=
match p with Store dst _=>match Yjn dst with Some _=>true|_=>false end|_=>false end.

Local Example emit_checked:
chk summarized YfD4 no_span ordinary[]YfD5 YfD6[]YPe=true/\
forallb(fun f=>memb f emit_calls)(Qci.callees YPe)=true/\
forallb(fun p=>negb(YfD9 p))(Qci.subs YPe)=true/\
excludes_site YfD8 YfD7 YPe=true/\
Ypk YPe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example emit_handlers_checked:
forallb(YaG YfD8 YfD7)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_quiet:YeH emit_name=true.
Proof. vm_compute;reflexivity. Qed.

Local Example Ypw:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_decl:
FLOOKUP Yi emit_name=
Some([(strlit "sender",One);(strlit "recipient",One);
(strlit "amount",Comb[One;One;One;One])],(emit_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[YfD7].
Local Opaque Yi emit_body YPe.

Local Lemma YfDA {F}(en:state 64 F)b entry p s:
act summarized YPe en b entry p s ->lreach YPe en p s.
Proof. destruct 1;[assumption|discriminate]. Qed.

Local Lemma YfDB input ctxt initial k scope origin en base a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin YPe en ->
code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s,reached YPe en p s ->YeSf p=true) /\
(forall p s,lreach YPe en p s ->local_store_frame a p s) /\
(forall p s f actual bd als art,lreach YPe en p s ->
YN p f actual ->f<>strlit "log_append" ->
QJ.entry_call s f actual bd als art ->
Yn6 a s bd als).
Proof.
intros Decls Parent Actual Code Base Span Above.
assert(Alloc:forall key sh es tail s,
lreach YPe en(DecCall key sh(strlit "alloc")es tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros key sh es tail s At.
destruct(Ydco input ctxt initial k key sh es tail s Decls
(Yn _ _ _ _ _ _ Parent(Yn _ _ _ _ _ _ Actual(Yac _ _ _ _ At))))
as(hp&Ptr&_&Upper&_);exists hp;auto. }
destruct emit_checked as(Syntax&Names&NoActive&Handlers&Safe).
assert(Hd:scratchStart<dimword 64)by(pose proof Ypw;lia).
assert(Globals:forall p s,lreach YPe en p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Checked:forall p s,lreach YPe en p s ->
exists se env ix,chk summarized YfD4 no_span ordinary[]se env ix p=true/\
okH scratchStart env s/\okIx ix s/\sok se s).
{ intros p s At.
exact(YdjC summarized YfD4 no_span ordinary[]scratchStart YPe en
Code Hd(N.le_refl _)Alloc Globals YfD5 YfD6[]p s Syntax
ltac:(intros key size ptr[Eq|Bad]Read;[|contradiction];
injection Eq as<- <-;unfold Ya in Base;rewrite Base in Read;
injection Read as<-;exact Span)(okIx_nil en)
ltac:(intros key shape Eq;unfold YfD5 in Eq;cbn[sget]in Eq;
destruct(bool_decide _)eqn:Hit;[|discriminate Eq];apply bool_decide_spec in Hit;
subst key;injection Eq as<-;exists(ValWord base);exact(conj Base eq_refl))
At). }
split.
{ intros p s At.
pose proof(YaT _ _ emit_handlers_checked _ _ _ _ Code Handlers At)as No.
apply Bool.negb_false_iff;exact No. }
split.
- intros p s Lex.
destruct(Checked p s Lex)as(se&env&ix&Valid&Room&Indices&Shapes).
destruct p;try exact Logic.I.
+intros dst v Address Value.
pose proof(proj1(forallb_forall _ _)NoActive _
(lreach_sub _ _ _ _ Lex))as Off.
apply Bool.negb_true_iff in Off.
assert(No:Yjn e=None).
{ cbn[YfD9]in Off;destruct(Yjn e);congruence. }
apply YXF;exact(N.le_trans _ _ _
(YdjD summarized YfD4 no_span ordinary[]scratchStart se env ix e e0
s dst v Hd Valid No Room Indices(Globals _ _ Lex)Shapes Address Value)Above).
+intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(YdjE summarized YfD4 no_span ordinary[]scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ Lex)Address);lia.
- intros p s f actual bd als art Lex Called Apart Enter.
pose proof(Yc2 YPe en p s Code Lex)as Cs.
pose proof(Yri _ _
(proj1(forallb_forall _ _)Names f(YJU _ _ _ _(lreach_sub _ _ _ _ Lex)Called)))as Known.
destruct(Checked p s Lex)as(se&env&ix&Valid&Room&Indices&Shapes).
destruct(YdjG summarized YfD4 no_span ordinary[]scratchStart env ix f actual s Hd
(YdjF summarized YfD4 no_span ordinary[]se env ix p f actual Valid Called)
eq_refl Room Indices(Globals _ _ Lex))as(rs&Need&Fits).
cbn[emit_calls map In]in Known;destruct Known as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+intros outcome last Eval _;exact(YeSz s last(strlit "alloc")
actual bd als art outcome Cs eq_refl Enter Eval a).
+apply(YFi s _ actual bd als art a Cs Enter).
exact(YdkF s actual bd als art scratchStart rs Cs Enter
Need Fits Ypw a Above).
+apply(YFi s _ actual bd als art a Cs Enter).
exact(YdkE s actual bd als art scratchStart rs Cs Enter
Need Fits Ypw a Above).
+apply(YFi s _ actual bd als art a Cs Enter).
exact(YeT9 s(strlit "u256_to_be32")actual bd als art
scratchStart rs ltac:(cbn[YeT1 map In];auto)Cs Enter
Need Fits(N.le_refl _)Hd a Above).
+contradiction Apart;reflexivity.
Qed.

Local Lemma YfDC input ctxt initial k scope origin en t base ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin YPe en ->
code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
YN p(strlit "log_append")actual ->code s=Yi ->
QJ.entry_call s(strlit "log_append")actual bd als art ->
Yn6 a s bd als) ->
evaluate(YPe,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Decls Parent Actual Code Base Span Above Log Run.
destruct(YfDB input ctxt initial k scope origin en base a
Decls Parent Actual Code Base Span Above)as(Handlers&Stores&Calls).
refine(YeSj summarized YPe en a Code
(proj2(proj2(proj2(proj2 emit_checked))))Handlers _ _(Some(panSem.Return ret))t Run Logic.I).
- intros b entry p s At;exact(Stores p s(YfDA en b entry p s At)).
- intros b entry p s f actual bd als art At Called Sum Enter.
pose proof(YfDA en b entry p s At)as Lex.
destruct(decide(f=strlit "log_append"))as[->|Apart].
+exact(Log p s actual bd als art(Yn _ _ _ _ _ _ Actual(Yac _ _ _ _ Lex))
Called(Yc2 YPe en p s Code Lex)Enter).
+exact(Calls p s f actual bd als art Lex Called Apart Enter).
Qed.

Local Lemma YfDD {F}(s t:state 64 F)r:
evaluate(YfD1,s)=(r,t) ->memory t=memory s.
Proof.
unfold YfD1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[=_<-];reflexivity].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];
try destruct(_<=?_);intros[=_<-];reflexivity.
Qed.

Theorem YfDE input ctxt initial k scope origin site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin site caller ->
YN site emit_name args ->code caller=Yi ->
QJ.entry_call caller emit_name args body ls rt ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
YN p(strlit "log_append")actual ->code s=Yi ->
QJ.entry_call s(strlit "log_append")actual bd als art ->
Yn6 a s bd als) ->
Yn6 a caller body ls.
Proof.
intros Decls Parent Visit Here Code Entry Above Log r t Run Flow.
destruct(YcF caller t emit_name args body ls rt r
Code emit_quiet Entry Run Flow)as(ret& ->).
pose proof Entry as(vs&Operands&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,emit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
set(en:=set_locals ls(dec_clock caller)).
set(start:=set_clock k initial)in*.
assert(Actual:reached scope origin emit_body en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller emit_name args _ ls rt Here Entry)). }
rewrite emit_lexical_path in Actual,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Actual Run)
as(values&body&als&art&test&z&finish&Args&Look&_&Pure&Rest&Tail&LastFrame&_).
change(memory(Yl t)a=memory caller a);rewrite LastFrame.
change(code en=Yi)in Code.
rewrite Code in Look.
pose proof(@Yta _ 2(strlit "u256_is_zero")eq_refl values
body als art Look(set_locals als(dec_clock en))z _ Code Pure)as Arithmetic.
assert(Before:memory z=memory caller)by exact(f_equal fst Arithmetic).
lazymatch type of Tail with evaluate(_,?st)=_=>set(guard_entry:=st)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YfD1,guard_entry))as[[outcome|]mid]eqn:Guard.
{ injection Tail as _<-;change(memory mid a=memory caller a).
rewrite(YfDD guard_entry mid _ Guard);exact(f_equal(fun m=>m a)Before). }
assert(AtAlloc:reached scope origin YfD3 mid).
{ exact(reached_child _ _ _ _ _ _ Rest(seq_right_run _ _ _ _ Guard)). }
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)
(eq_trans(evaluate_code_invariant _ _ _ _ Pure)Code)). }
change(reached scope origin
(DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)](Seq YfD2 YPe))mid)in AtAlloc.
destruct(Ydco input ctxt initial k(strlit "log")One[Const(n2w 40)]
(Seq YfD2 YPe)mid Decls(Yn _ _ _ _ _ _ Parent AtAlloc))as(hp&Ptr&_&Upper&_).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtAlloc Tail)
as(xs&b&sl&sh&value&alloc&after&Aa&Ll&_&Allocation&AtStore&Body&AfterFrame&_).
change(memory(Yl finish)a=memory caller a);rewrite AfterFrame.
injection Aa as<-.
rewrite Cm in Ll.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Ll)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdT(set_locals sl(dec_clock mid))alloc(n2w 40)value Cm Narg Allocation)
as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-;specialize(Room Upper).
change(w2n hp+40<=w2n(Yab hp(n2w 40)))in Room.
change(w2n(Yab hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(allocated:=st)in*end.
destruct(Ydq _ _ _ _ _
(fun s t value E=>QcH.no_return_sound(YfD2,s)eq_refl _ _ E value eq_refl)Body)
as(next&StoreRun&End).
assert(AtWord:reached scope origin YfD2 allocated)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:YhL allocated(strlit "vm_system_address")).
{ apply(YqJ _ _ _ _ _(Yn _ _ _ _ _ _ Parent AtWord));change(YhL initial(strlit "vm_system_address")).
refine(Y08 _ guestAst _ initial false _ Decls _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address&Address).
assert(Destination:Ya allocated(strlit "log")hp).
{ unfold allocated,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(AtNext:reached scope origin YPe next)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun)).
destruct(YbH allocated next(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])
(Var Global(strlit "vm_system_address")) (hp+n2w 0)%w address
(Ybd allocated _ hp(n2w 0)Destination)Address StoreRun)as(_&_&Keep).
assert(Outside:a<>hp).
{ intro Eq0;apply(f_equal w2n)in Eq0;lia. }
assert(DestinationNext:Ya next(strlit "log")hp).
{ unfold Ya in*;rewrite(proj1(Ybj _ _ _ _ StoreRun));exact Destination. }
assert(CodeNext:code next=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm)). }
change(memory after a=memory caller a).
rewrite(YfDC input ctxt initial k scope origin next after hp ret a Decls
Parent AtNext CodeNext DestinationNext ltac:(lia)Above Log End).
rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory alloc a=memory caller a);rewrite Same.
change(memory mid a=memory caller a).
rewrite(YfDD guard_entry mid None Guard).
exact(f_equal(fun m=>m a)Before).
Qed.

Import QfX QbAP QaB.

Local Definition append_mark:=Ykz "log_append".
Local Definition YfDF f:=bool_decide(f=strlit "alloc").
Local Definition YfDG(p:prog 64):bool:=
match p with
|Store _ _=>true
|Call(Some(None,None))f _=>negb(bool_decide(f=strlit "log_append"))
|_=>false end.

Local Definition YfDH:=
let fs:=call_closure 5000[](Qci.callees YPe)in fun f=>memb f fs.

Local Example emit_append_prefix_checked:
forallb(YaG append_mark YfDH)(functions guestAst)=true/\
checked_spine append_mark YfDH YPe=true/\
lexical_spine_frame_check append_mark YfDG YfDF YPe=true.
Proof.
Local Transparent YPe.
vm_compute;repeat split;reflexivity.
Qed.

Local Lemma YfDI input ctxt initial k scope origin en base a p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)scope origin ->
reached scope origin YPe en ->
code en=Yi ->Ya en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->reached YPe en p s ->append_mark p=true ->
memory s a=memory en a.
Proof.
intros D Parent Actual Code Base Span Above At Mark.
destruct emit_append_prefix_checked as(Closed&Path&Checked).
destruct(YfDB input ctxt initial k scope origin en base a
D Parent Actual Code Base Span Above)as(Handlers&Stores&Calls).
pose proof(YTQ append_mark YfDH Closed YPe Path en s p Code At Mark)as Steps.
refine(YfCJ append_mark YfDG YfDF
YPe en a _ _ YPe en s p Checked(lr0 _ _)Steps).
- intros atom u t Visit Atomic Run.
destruct atom;cbn[YfDG]in Atomic;try discriminate Atomic.
+exact(YeSh a(Store e e0)u eq_refl eq_refl(Stores _ _ Visit)
ltac:(intros q v Edge;inversion Edge)ltac:(intros f args bd ls rt Here;contradiction)
None t Run Logic.I).
+destruct o as[[dst handler]|];try discriminate Atomic.
destruct dst,handler;try discriminate Atomic.
apply Bool.negb_true_iff in Atomic.
refine(YeSh a(Call(Some(None,None))m l)u eq_refl eq_refl
(Stores _ _ Visit)_ _ None t Run Logic.I).
*intros q v Edge;inversion Edge.
*intros f args bd ls rt Here Entry.
exact(Calls _ _ f args bd ls rt Visit Here
ltac:(destruct Here as[->_];intro Eq;rewrite(proj2(bool_decide_spec _)Eq)in Atomic;discriminate Atomic)
Entry).
- intros key sh f args tail u bd ls rt value mid Visit Alloc Entry Run.
apply bool_decide_spec in Alloc;subst f.
exact(Calls _ _(strlit "alloc")args bd ls rt Visit(conj eq_refl eq_refl)
ltac:(discriminate)Entry _ _ Run Logic.I).
Qed.

Import QbAS Qj4 QjU QdG Qap Qjt.

Theorem YfDJ input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=Yi ->reached QG.entry_call start prologue en ->
YH ev ->YgM en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->Ywz en cell) ->
forall site s xs,reached prologue en site s ->YN site(strlit "log_append")xs ->
YgM s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer.
refine(YfCy input ctxt initial k en ev a
D Code Root Record Fresh Above Transfer _).
intros entry log p s cell Visit Log Fits High Path Mark.
pose proof(YP _ _ Code _ _ Visit)as Ce.
pose proof(YfD0 entry s p Ce Path Mark)as Append.
assert(Suffix:YfCp=YPe)by reflexivity.
rewrite Suffix in Visit,Path.
exact(YfDI input ctxt initial k QG.entry_call start entry log cell p s
D(reached_root _ _)Visit Ce Log Fits High Path Append).
Qed.
End QbAT.

Module QYq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QlW Qb0E QaeV QsE QqL QdZ Qhw QaB Qsc Qa3 QAH.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma dcall_ret {F} k sh f args p(s t:state 64 F)r:evaluate(DecCall k sh f args p,s)=(r,t) ->(r=None \/exists v0,r=Some(panSem.Return v0)) ->
exists b ls rt v u z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(p,set_var k v(set_locals(locals s)u))=(r,z) /\memory t=memory z/\globals t=globals z/\code t=code z/\
(forall x,x<>k ->FLOOKUP(locals t)x=FLOOKUP(locals z)x).
Proof.
intros E Rr;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];
try solve[injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- _;destruct Rr as[Q|(v0&Q)];discriminate Q].
lazymatch type of E with context[evaluate(p,?st)]=>destruct(evaluate(p,st))as[o z]eqn:P in E end;injection E as<- <-.
exists b,ls,rt,v,u,z;repeat split;try assumption;try reflexivity.
intros x Nx;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)k);
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(k=x));congruence.
Qed.
Lemma YfDK {F}(s:state 64 F)k p off:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(Op asm.Add[Var Local k;Const(n2w off)])=Some(ValWord(p+n2w off)%w).
Proof. intro P;cbn[eval extra.OPT_MMAP];rewrite P;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YfDL {F}(s:state 64 F)k p off v c:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(panLang.Load One(Op asm.Add[Var Local k;Const(n2w off)]))=Some v ->Yj s p off=panSem.Word c ->v=ValWord c.
Proof.
intros P E Cell;destruct(YXB _ _ _ _(YfDK s k p off P)E)as(x& -> &M).
change(Yj s p off=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
 
Lemma YfDM {F} k off ve(s t:state 64 F)r(p a:word 64):evaluate(panLang.Store(Op asm.Add[Var Local k;Const(n2w off)])ve,s)=(r,t) ->
FLOOKUP(locals s)k=Some(ValWord p) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->a<>(p+n2w off)%w ->
(r=Some Error \/r=None) /\memory t a=memory s a/\locals t=locals s/\globals t=globals s/\code t=code s.
Proof.
intros E P Vw Ne;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> &dst&v&m&D&V&M& ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(YfDK s k p off P)in D;injection D as<-.
destruct(Vw v V)as(w& ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
assert(Mi:misses_words a(p+n2w off)%w(flatten(ValWord w)))by(cbn;split;[exact Ne|exact I]).
exact(YB3 _ _ _ _ _ _ Mi M).
Qed.
 
Theorem YfDN {F}(s t:state 64 F)(lw ew bw nw cw hp a:word 64)ret:code s=Yi ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Hpl Ha Away E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Ne:forall off,off<24 ->a<>(lw+n2w off)%w).
{ intros off O Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv&u1&Env&E3& ->).
pose proof(YfDL _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv&u2&Ecv&E4& ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite Ys4 by discriminate;exact Ll).
pose proof(YfDL _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !Ys4 by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !Ys4 by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite Ys4 by discriminate;exact(YnF _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(YnF _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaD in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:memory w a=memory s a/\code w=Yi/\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew)).
{ destruct(YdPQ _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);[|repeat split;assumption].
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba&lsa&rta&va&za&z1&Ena&Eba&Ecn&Mw&Gw&Cw&Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
destruct(YdPB x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hpl)))Eba)as(pp& -> &Fl&Bd).
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YpX x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(YdT en za bytes(ValWord pp)(C2:code en=Yi)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq&_&_&_&_&Mza&Gza)end.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite Ys4 by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(YnF _ _ _).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2&Emc&Est).
destruct(call_none _ _ _ _ Emc)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Bfit:w2n(ew*nw)%w=w2n ew*w2n nw/\w2n bytes=w2n ew*w2n cw*2).
{ unfold bytes;split;rewrite ?word_mul_n2w_w2n||idtac;unfold word_mul;rewrite ?w2n_n2w;
rewrite ?N.mod_small;try lia;change(w2n(n2w 2:word 64))with 2;rewrite ?w2n_n2w,?N.mod_small;nia. }
assert(Av:YdOF m1[Var Local(strlit "np");panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w 0)]);
Panop Mul[Var Local(strlit "esz");Var Local(strlit "n")]]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval extra.OPT_MMAP]in A1,A3;rewrite Ldm in A1;rewrite(Lm(strlit "esz")),(Lm(strlit "n"))in A3 by discriminate;rewrite Le2,Ln2 in A3;injection A1 as<-;cbn in A3;injection A3 as<-.
destruct Bfit as(B1&B2);rewrite B1;rewrite B2 in Bd;change scratchStart with 2952790016 in*;rewrite Dw in*.
assert(Mle:w2n ew*w2n nw<=w2n ew*w2n cw)by(apply N.mul_le_mono_l;exact Ncap).
split;[lia|split;[lia|left;lia]]. }
pose proof(YdPT m1 zm _ bm lsm rtm _ a Cm1 Enm Av Ebm)as Mz.
set(m3:=set_locals(locals m1)zm)in Est.
assert(Lm3:forall k,FLOOKUP(locals m3)k=FLOOKUP(locals m1)k)by(intros;reflexivity).
destruct(seq_none _ _ _ _ Est)as(m4&Es1&Es2).
destruct(YfDM _ 0 _ _ _ _ lw a Es1 ltac:(rewrite Lm3,Lm by discriminate;exact Ll2)(Ydik _ _ _ ltac:(rewrite Lm3;exact Ldm))(Ne 0 ltac:(lia)))
as(_&M4&L4&G4&C4).
destruct(YfDM _ 16 _ _ _ _ lw a Es2 ltac:(rewrite L4,Lm3,Lm by discriminate;exact Ll2)
ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite L4,Lm3,(Lm(strlit "cap"))in V by discriminate;rewrite Lc2 in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 16 ltac:(lia)))
as(_&M5&L5&G5&C5).
split;[rewrite Mw,M5,M4;unfold m3;cbn[memory set_locals];rewrite Mz,Mm1;reflexivity|].
split;[rewrite Cw,C5,C4;unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1|].
repeat split;rewrite Lw by discriminate;rewrite L5,L4,Lm3,Lm by discriminate;assumption. }
destruct Inv as(Mw&Cw&Llw&Lnw&Lew).
destruct(YK5 _ _ _ _ _ E6)as[Es|(m4&Es&Er)];
[destruct(YfDM _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 8 ltac:(lia)))as[[Q|Q]_];discriminate Q|].
destruct(YfDM _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as<-;eexists;reflexivity)(Ne 8 ltac:(lia)))as(_&M4&_).
destruct(Ydij _ _ _ _ Er)as(Mt&_);rewrite Mt,M4;exact Mw.
Qed.
Lemma YfDO(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Lemma YfDP(ew cw:word 64):w2n ew*(2*w2n cw)+32<dimword 64 ->w2n(ew*cw*n2w 2)%w=w2n ew*w2n cw*2.
Proof.
intro Fit;assert(P1:w2n ew*w2n cw<dimword 64)by nia.
rewrite YfDO;rewrite(YfDO ew cw P1);[change(w2n(n2w 2:word 64))with 2;reflexivity|change(w2n(n2w 2:word 64))with 2;nia].
Qed.
Lemma YfDQ {F}(s:state 64 F)e1 e2 v:eval s(Op asm.Add[e1;e2])=Some v ->
exists w1 w2,eval s e1=Some(ValWord w1) /\eval s e2=Some(ValWord w2) /\v=ValWord(w1+w2)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e1)as[[[w1]| |]|];destruct(eval s e2)as[[[w2]| |]|];cbn;intro H;try discriminate H.
injection H as<-;exists w1,w2;repeat split;rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma return_value {F} ex(s t:state 64 F)v:evaluate(panLang.Return ex,s)=(Some(panSem.Return v),t) ->eval s ex=Some v/\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[w|]eqn:W;[|discriminate E].
repeat(match type of E with context[if ?c then _ else _]=>destruct c end);try discriminate E;injection E as<- <-;split;reflexivity.
Qed.
 
Theorem YfDR {F}(s t:state 64 F)(lw ew bw nw cw hp:word 64)ret:code s=Yi ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->
Yedg t hp/\exists base,ret=ValWord(base+nw*ew)%w/\
((base=bw/\w2n nw<w2n cw) \/(w2n hp<=w2n base/\w2n base+w2n ew*w2n cw*2<=w2n Yz)).
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Al Hl E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Here:forall x:state 64 F,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->Yedg x hp)
by(intros x Hx;exists hp;repeat split;[exact Hx|exact Al|lia|exact Hl]).
assert(St:forall de ve(x y:state 64 F)r,evaluate(panLang.Store de ve,x)=(r,y) ->globals y=globals x)
by(intros de ve x y r Es;destruct(store_step _ _ _ _ _ Es)as[(_& ->)|(_&d0&v0&m0&_&_&_& ->)];reflexivity).
assert(Ne:forall off,off<24 ->forall o2,o2<24 ->off<>o2 ->(lw+n2w off)%w<>(lw+n2w o2)%w).
{ intros off O o2 O2 D Eq;apply(f_equal w2n)in Eq;rewrite!Yq in Eq by lia;lia. }
unfold Yh in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv&u1&Env&E3& ->).
pose proof(YfDL _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv&u2&Ecv&E4& ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite Ys4 by discriminate;exact Ll).
pose proof(YfDL _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[globals set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !Ys4 by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !Ys4 by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite Ys4 by discriminate;exact(YnF _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(YnF _ _ _).
assert(C2:code x2=Yi)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply YaD in E4;[|vm_compute;reflexivity];destruct E4 as(w&E5&E6).
assert(Inv:Yedg w hp/\code w=Yi/\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew) /\
exists base,Yj w lw 0=panSem.Word base/\((base=bw/\w2n nw<w2n cw) \/(w2n hp<=w2n base/\w2n base+w2n ew*w2n cw*2<=w2n Yz))).
{ destruct(YdPQ _ _ _ _ E5)as(g2&G2& [(Nz2&Et)|(Z2& ->)]);rewrite(cmp_eval _ _ _ _ nw cw Ln2 Lc2)in G2;injection G2 as G2.
2:{ assert(Lt:w2n nw<w2n cw).
{ destruct(nw<+cw)%w eqn:Q;[exact(proj1(WORD_LO nw cw)Q)|exfalso].
cbn in G2;rewrite Z2 in G2;apply(f_equal w2n)in G2;vm_compute in G2;discriminate G2. }
split;[exact(Here x2 Hp2)|repeat split;try assumption].
exists bw;split;[exact C0|left;split;[reflexivity|exact Lt]]. }
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba&lsa&rta&va&za&z1&Ena&Eba&Ecn&Mw&Gw&Cw&Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
assert(Dal:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdPB x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hl)))Eba)as(pp& -> &Fl&Bd).
destruct(YpX x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(YdT en za bytes(ValWord pp)(C2:code en=Yi)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq&Pq&Room&Upper&_&Mza&Gza)end.
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hq))in Pq;rewrite Hp2 in Pq;injection Pq as<-.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite Ys4 by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(YnF _ _ _).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2&Emc&Est).
destruct(call_none _ _ _ _ Emc)as(bm&lsm&rtm&vm&zm&Enm&Ebm& ->).
assert(Pk:preserves_key(strlit "heap_ptr")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
pose proof Enm as(vsm&_&Lkm&_);rewrite Cm1 in Lkm.
pose proof(Ybx(strlit "heap_ptr")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock m1))zm _ Cm1 Ebm)as Kz.
set(m3:=set_locals(locals m1)zm)in Est.
destruct(seq_none _ _ _ _ Est)as(m4&Es1&Es2).
assert(Ll3:FLOOKUP(locals m3)(strlit "l")=Some(ValWord lw))by(unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;exact Ll2).
destruct(store_step _ _ _ _ _ Es1)as[(Q&_)|(_&d1&v1&mm1&D1&V1&M1& ->)];[discriminate Q|].
rewrite(YfDK m3 _ lw 0 Ll3)in D1;injection D1 as<-.
cbn[eval]in V1;unfold m3 in V1;cbn[locals set_locals]in V1;rewrite Ldm in V1;injection V1 as<-.
destruct(store_step _ _ _ _ _ Es2)as[(Q&_)|(_&d2&v2&mm2&D2&V2&M2& ->)];[discriminate Q|].
rewrite(YfDK(set_memory mm1 m3)_ lw 16 Ll3)in D2;injection D2 as<-.
split.
- exists(Yab hp bytes);split;[|split;[unfold Yab;apply aligned_align|split;[pose proof(Room Hl);lia|exact Upper]]].
rewrite Gw;cbn[globals set_memory];unfold m3;cbn[globals set_locals];rewrite Kz;unfold m1;cbn[globals set_var set_locals];
change(FLOOKUP(globals(set_locals(locals x2)za))(strlit "heap_ptr")=Some(ValWord(Yab hp bytes)));cbn[globals set_locals];
rewrite Gza,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|exfalso;exact(Nq eq_refl)].
- split;[rewrite Cw;cbn[code set_memory];exact Cm1|| (unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1)|].
repeat split;try(rewrite Lw by discriminate;cbn[locals set_memory];unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;assumption).
exists pp;split.
+unfold Yj;rewrite Mw;cbn[memory set_memory].
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 16)%w(flatten v2)).
{ destruct(store_step _ _ _ _ _ Es2)as[(Q&_)|_];[discriminate Q|].
cbn[eval extra.OPT_MMAP]in V2;unfold m3 in V2;cbn[locals set_locals set_memory]in V2;rewrite(Lm(strlit "cap"))in V2 by discriminate;rewrite Lc2 in V2;cbn in V2;injection V2 as<-.
cbn;split;[apply(Ne 0 ltac:(lia)16 ltac:(lia));discriminate|exact I]. }
rewrite(YB3 _ _ _ _ _ _ Mi M2).
exact(YdJB _ _ _ _ _ M1).
+right;split;[exact Fl|].
assert(Bw:w2n bytes=w2n ew*w2n cw*2)by exact(YfDP ew cw Sfit).
change scratchStart with(w2n Yz)in Bd;lia. }
destruct Inv as((h1&H1&A1&L1&U1) &Cw&Llw&Lnw&Lew&base&Cb&Base).
destruct(YK5 _ _ _ _ _ E6)as[Es|(m4&Es&Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(Q&_)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(_&d1&v1&mm1&D1&V1&M1& ->)];[discriminate Q|].
rewrite(YfDK w _ lw 8 Llw)in D1;injection D1 as<-.
destruct(return_value _ _ _ _ Er)as(Rv&Gr).
split.
- exists h1;split;[|exact(conj A1(conj L1 U1))].
cbn[globals set_locals];rewrite Gr;cbn[globals set_memory];exact H1.
- exists base;split;[|exact Base].
destruct(YfDQ _ _ _ _ Rv)as(w1&w2&E1&E2& ->).
destruct(YXB _ _ _ _(YfDK(set_memory mm1 w)_ lw 0 Llw)E1)as(x&Ex&Mx);injection Ex as<-.
cbn[memory set_memory]in Mx.
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 8)%w(flatten v1)).
{ cbn[eval extra.OPT_MMAP]in V1;rewrite Lnw in V1;cbn in V1;injection V1 as<-.
cbn;split;[apply(Ne 0 ltac:(lia)8 ltac:(lia));discriminate|exact I]. }
rewrite(YB3 _ _ _ _ _ _ Mi M1)in Mx.
change(Yj w lw 0=panSem.Word w1)in Mx;rewrite Cb in Mx;injection Mx as<-.
cbn[eval extra.OPT_MMAP locals set_memory]in E2;rewrite Lnw,Lew in E2;cbn in E2;injection E2 as<-.
reflexivity.
Qed.
Import Qxw QOX QazM Q94 QaI QkU QaC Qah Qel Qaq Qad.
Definition YfDS f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["lst_push";"alloc";"memcpy";"trap_with"]).


Theorem YfDT {F}(s t:state 64 F)(ew lw bw nw cw lg hp:word 64)ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->Yj s ew 88=panSem.Word lw ->
Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a) ->memory t a=memory s a.
Proof.
intros M Hp Al Lim Le Lg C88 C0 C8 C16 Lfit Ncap Sfit Bfit Run.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold Yh in Run;cbn[guestFn_log_append body]in Run.
destruct(dcall_ret _ _ _ _ _ _ _ _ Run(or_intror(ex_intro _ ret eq_refl)))as(bp&lsp&rtp&v&u&z&Enp&Ebp&Ecn&Mt&Gt&Ct&_).
assert(Ar:extra.OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)]);Const(n2w 8)]=Some[ValWord lw;ValWord(n2w 8)]).
{ pose proof Enp as(vs&A&_).
cbn[extra.OPT_MMAP]in A|-*.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)])))as[x|]eqn:X;[|discriminate A].
rewrite(YfDL s _ ew 88 x lw Le X C88);reflexivity. }
assert(Dl:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct(YpX s _ _ bp lsp rtp _ _ _ _(proj1 M)Dl Enp Ar)as(-> & ->).
lazymatch type of Ebp with evaluate(_,?en0)=_=>set(en:=en0)in Ebp end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Lle:FLOOKUP(locals en)(strlit "l")=Some(ValWord lw))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lee:FLOOKUP(locals en)(strlit "esz")=Some(ValWord(n2w 8)))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sf8:w2n(n2w 8:word 64)*(2*w2n cw)+32<dimword 64)by(change(w2n(n2w 8:word 64))with 8;exact Sfit).
assert(Hpe:FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
destruct(YfDR en u lw(n2w 8)bw nw cw hp v Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe Al Lim Ebp)as((stop&Pu&As&Lo&Hi) &base& -> &Base).
set(m:=set_var(strlit "slot")(ValWord(base+nw*n2w 8)%w)(set_locals(locals s)u))in Ecn.
destruct(YK5 _ _ _ _ _ Ecn)as[Es|(m4&Es&Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(Q&_)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q&_)|(_&dst&vv&mm&D&V&Mm& ->)];[discriminate Q|].
cbn[eval]in D;unfold m in D;rewrite YnF in D;injection D as<-.
cbn[eval]in V;unfold m in V;rewrite Ys4 in V by discriminate;cbn[locals set_locals]in V;rewrite Lg in V;injection V as<-.
destruct(return_value _ _ _ _ Er)as(_&Gr).
assert(Pt:Yo t stop).
{ unfold Yo;rewrite Gt,Gr;cbn[globals set_memory];unfold m;cbn[globals set_var set_locals];exact Pu. }
exists stop;split;[exact Pt|split;[exact As|split;[lia|]]];intros a Ba Ah Ab.
assert(Mu:memory u a=memory en a)by exact(YfDN en u lw(n2w 8)bw nw cw hp a _ Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe
ltac:(change(w2n hp<=scratchStart)in Lim;exact Lim)Ba Ah Ebp).
assert(Slot:a<>(base+nw*n2w 8)%w).
{ intro Eq;apply(f_equal w2n)in Eq.
assert(Wm:w2n(nw*n2w 8)%w=w2n nw*8)by(rewrite YfDO;change(w2n(n2w 8:word 64))with 8;[reflexivity|lia]).
destruct Base as[(-> &Lt)|(Lb&Ub)].
- rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia.
- change(w2n Yz)with scratchStart in Ub;change scratchStart with 2952790016 in*.
rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia. }
assert(Mi:misses_words a(base+nw*n2w 8)%w(flatten(ValWord lg)))by(cbn;split;[exact Slot|exact I]).
destruct(Ydij _ _ _ _ Er)as(Mr&_);rewrite Mt,Mr;cbn[memory set_memory].
rewrite(YB3 _ _ _ _ _ _ Mi Mm);unfold m;cbn[memory set_var set_locals];rewrite Mu;reflexivity.
Qed.

 
End QYq.

Module QbAU.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QYq Qb47 QcJ Qah QbR Qae Qad QQ QG QN QT QY Qap.
Open Scope N_scope.

Definition YfDU:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example checked_log_registered_keys:forallb(fun key=>forallb(Qah.entry_ok key YfDS)(functions guestAst) &&
Qah.keeps_key key YfDS(Yh guestFn_log_append))YfDU=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfDV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(ew lw bw nw cw lg hp:word 64)ret:
mapped s ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->
Yj s ew 88=panSem.Word lw ->Yj s lw 0=panSem.Word bw ->Yj s lw 8=panSem.Word nw ->Yj s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
(forall a,watch a ->w2n a+8<=w2n hp) ->
(forall a,Yet0 s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a)) ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Reg H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run.
destruct(YfDT s t ew lw bw nw cw lg hp ret M H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Run)
as(stop&P&A&Grow&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- refine(Yet2 s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
M Reg H P A Grow _ Dom Byte _).
+intros key In;pose proof(proj1(forallb_forall _ _)checked_log_registered_keys key In)as OK.
apply andb_true_iff in OK as(Closed&Check).
exact(Qah.Yap key YfDS Closed(_,s)(proj1 M)Check _ _ Run).
+intros a R;destruct(Apart a(or_introl R))as(X&Y);exact(Keep a(Yet1 s bs tx msg dir hp owns a R)X Y).
- intros a W;destruct(Apart a(or_intror W))as(X&Y);exact(Keep a(Below a W)X Y).
Qed.
End QbAU.

Module QbAV.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QC9 QwK QarR Qas QfZ QaI Qaq QJ Qaf Qaa Qac Qab QU Qad QaO Qb47 QcJ Qah QbR Qae QQ QG QN QT QY Qap.
Open Scope N_scope.

Definition YfDW:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example checked_union_registered_keys:forallb(fun key=>forallb(Qah.entry_ok key YeI0)(functions guestAst) &&
Qah.keeps_key key YeI0(Yh guestFn_htab_union_into))YfDW=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfDX {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(hp:word 64)regions pre dst post src rv:
mapped initial ->reached QG.entry_call initial(Yh guestFn_htab_union_into)s ->
Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->
List.In src(pre++post) ->Yau src=Yau dst ->List.NoDup(map Yx(pre++dst::post)) ->
(forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
YaB s hp dst ->YcY s hp regions(pre++dst::post) ->
(forall a,Yet0 s bs tx msg dir hp owns a \/watch a ->
exists b len,YmT regions(pre++post)b len/\YB b len a) ->
evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M R Reg H A Lim S D In Width ND Fit Ready Group Cover Run.
destruct(YeIA initial s t hp regions pre dst post src rv M R S D In Width ND Fit H A Lim Ready Group Run)
as(stop&arrays&P&Al&Grow&_&_&_&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M R)as Ms.
assert(Keep:forall a,Yet0 s bs tx msg dir hp owns a \/watch a ->memory t a=memory s a).
{ intros a C;destruct(Cover a C)as(b&len&Seg&Word);exact(Frame b len a Seg Word). }
split.
- refine(Yet2 s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
Ms Reg H P Al Grow _ Dom Byte(fun a X=>Keep a(or_introl X))).
intros key I;pose proof(proj1(forallb_forall _ _)checked_union_registered_keys key I)as OK.
apply andb_true_iff in OK as(Closed&Check).
exact(Qah.Yap key YeI0 Closed(_,s)(proj1 Ms)Check _ _ Run).
- intros a W;exact(Keep a(or_intror W)).
Qed.
End QbAV.

Module QbAW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Open Scope N_scope.
Import QPh QiI QcJ Q5Z Q9o Qac Qab QaV Qbq QU.
Local Abbreviation success:= (Yh guestFn_incorporate_child_on_success).
Definition YfDY f:=bool_decide(f=strlit "log_append") ||bool_decide(f=strlit "htab_union_into").
Definition YfDZ f:=bool_decide(f=strlit "incorporate_child_on_error") ||YfDY f.
Local Example success_layout_checked:
Ynw(strlit "incorporate_child_on_success")=success/\
YeH(strlit "incorporate_child_on_success")=true/\YmA(strlit "incorporate_child_on_success")=true/\
ev_stores_fit(params(strlit "incorporate_child_on_success"))success=true/\
checked_frame_control YevB YfDZ success=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YfDa(en:state 64 F)lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->YN q f args ->YfDY f=true ->
QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->step call fin.
Theorem YfDb(x z:state 64 F)args p ls rt r ev lower:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YF x ev ->YH ev ->QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
let call:=set_locals ls(dec_clock x)in YfDa call lower ->
evaluate(p,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.
Proof.
intros M Owned Room Before Ev Fr Enter en Children Run Flow Time Init.
destruct success_layout_checked as(Name&Quiet&Active&Fits&Checked).
pose proof(YDz x _ args p ls rt(proj1 M)Enter)as Name';rewrite Name in Name';subst p.
destruct(YcF x z _ args success ls rt r(proj1 M)Quiet Enter Run Flow)as(rv& ->).
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Move:forall a b:state 64 F,Yl b=Yl a ->P a ->P b).
{ intros a b E(R&W);split;[exact(Yf9 a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros addr A;exact(eq_trans(f_equal(fun z=>memory z addr)E)(W addr A)). }
assert(EvAt:forall q u,lreach success en q u ->YF u ev).
{ intros q u At;pose proof(proj1 active_writer_table)as Closed.
pose proof(Yz8 _ _ Closed _ _ _ _ _ _(proj1 M)Enter Active)as Keep.
exact(eq_trans(proj2(Yak _ _ Closed success en _ _(proj1 M)Keep(Yac _ _ _ _ At)))Ev). }
assert(Carry:forall u v,step u v ->P(Yl u) ->P(Yl v)).
{ intros u v Change At;destruct(Move(Yl u)u eq_refl At)as(R&W).
destruct(Change R)as(Post&Words);apply(Move v(Yl v)eq_refl);exact(conj Post(fun a A=>eq_trans(Words a A)(W a A))). }
apply(Move(Yl z)z eq_refl).
refine(Y2x success en P(proj1 M)YevB YfDZ _ _ success Checked en z _(lr0 _ _)Run Logic.I _).
- intros q u f actual body locals sh At Here Good E t v Body.
pose proof(Yac _ _ _ _ At)as Visit;pose proof(path_mapped success en _ _ M Visit)as Mu.
change(P(Yl(set_locals locals(dec_clock u))) ->P(Yl t)).
apply Carry. apply orb_true_iff in Good as[Error|Other].
+apply bool_decide_spec in Error;subst f.
refine(YevG body(set_locals locals(dec_clock u))t(Some(panSem.Return v))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ Body).
exact(YevC u t(strlit "incorporate_child_on_error")actual body locals sh _ ev eq_refl Mu(EvAt q u At)Fr E Body Logic.I).
+refine(Children q u f actual body locals sh t v At Here Other E Body _).
pose proof(YaO _ _ _ _(YbK _ _ _ _ _ _ _ _ _ Visit Here E))as T;rewrite Run,Body in T;cbn[snd]in T;lia.
- intros q Good u t o At E End;apply Carry.
destruct q;cbn[YevB]in Good;try discriminate Good.
destruct(Yjn e)as[k|]eqn:Off in Good;[|discriminate Good].
pose proof(path_mapped success en _ _ M(Yac _ _ _ _ At))as Mu.
refine(YevG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ E).
split.
+intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
+intros a Low;destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&mem&Dst&Val&Write& ->)];[reflexivity|].
refine(YB3 _ _ _ _ _ _ _ Write).
rewrite(YdAg u e k ev dst Off(EvAt _ u At)Dst).
apply(YcLs ev a(w2n k)(flatten val)Fr).
*rewrite<-LENGTH_length;exact(YeSe success en u(params(strlit "incorporate_child_on_success"))e e0 k val Fits
(QvN.entry_sok x _ args success ls rt(proj1 M)Enter)At Off Val).
*left;destruct Fr;lia.
- apply(Move en(Yl en)eq_refl);exact(conj Init(fun _ _=>eq_refl)).
Qed.
End Merge.
End QbAW.

Module QbAX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb56 QbAU QbAV Qb47 QbAW QcJ QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa2 QU QcR QY Qap Qae QaO Qad QT.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Section Sites.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YfDc(s:state 64 F)hp:=
exists ew lw bw nw cw lg,Ya s(strlit "e")ew/\Ya s(strlit "log")lg/\Yj s ew 88=panSem.Word lw/\
Yj s lw 0=panSem.Word bw/\Yj s lw 8=panSem.Word nw/\Yj s lw 16=panSem.Word cw/\
w2n lw+24<dimword 64/\w2n nw<=w2n cw/\8*(2*w2n cw)+32<dimword 64/\w2n bw+8*w2n cw<dimword 64/\
(forall a,watch a ->w2n a+8<=w2n hp) /\
forall a,Yet0 s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a).
Definition YfDd(s:state 64 F):=exists src,Ya s(strlit "src")src/\Yj s src 24=panSem.Word(n2w 0).
Definition YfDe(s:state 64 F)hp:=
exists regions pre dst post src,Ya s(strlit "src")(Yx src) /\Ya s(strlit "dst")(Yx dst) /\
List.In src(pre++post) /\Yau src=Yau dst/\List.NoDup(map Yx(pre++dst::post)) /\
(forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
YaB s hp dst/\YcY s hp regions(pre++dst::post) /\
forall a,Yet0 s bs tx msg dir hp owns a \/watch a ->
exists b len,YmT regions(pre++post)b len/\YB b len a.
Definition YfDf(en:state 64 F)lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->YN q f args ->YfDY f=true ->
QJ.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reg call ->forall hp,Yo call hp ->
if bool_decide(f=strlit "log_append")then YfDc call hp else(~YfDd call ->YfDe call hp).
Local Example collection_bodies:Ynw(strlit "log_append")=Yh guestFn_log_append/\
Ynw(strlit "htab_union_into")=Yh guestFn_htab_union_into.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YfDg initial en lower:
mapped initial ->reached QG.entry_call initial success en ->YfDf en lower ->
YfDa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower.
Proof.
intros M R Layout q x f args p ls rt fin rv At Here Good Entry call Run Time Reg.
pose proof(Yac _ _ _ _ At)as Visit.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inside.
pose proof(Yn _ _ _ _ _ _ R Visit)as Rx.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(YDz x f args p ls rt(proj1 Mx)Entry)as Body.
destruct(proj1 Reg)as(hp&os&fs&warm&H&A&Lim&_).
pose proof(Layout q x f args p ls rt fin rv At Here Good Entry Run Time Reg hp H)as L.
unfold YfDY in Good;apply orb_true_iff in Good as[Log|Union].
- rewrite Log in L;apply bool_decide_spec in Log;subst f;rewrite(proj1 collection_bodies)in Body;subst p.
destruct L as(ew&lw&bw&nw&cw&lg&E&G&C88&C0&C8&C16&Fit&Ncap&Sfit&Bfit&Below&Apart).
exact(YfDV call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch
ew lw bw nw cw lg hp rv Mx Reg H A Lim E G C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run).
- apply bool_decide_spec in Union;subst f;cbn in L;rewrite(proj2 collection_bodies)in Body;subst p.
destruct(classic(YfDd call))as[(src&Name&Count)|Nonempty].
+destruct(YevS call fin src rv Name Count Run)as(Mem&Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|intros;now rewrite Mem].
refine(Yet2 call bs tx msg fence first dir hp owns fin pl rows n bo arr log buf ws floor packet bytes hp
Mx Reg H _ A(conj(N.le_refl _)Lim)_ Dom Byte _).
*unfold Yo;now rewrite Gl.
*intros;now rewrite Gl.
*intros;now rewrite Mem.
+specialize(L Nonempty);destruct L as(regions&pre&dst&post&src&S&D&In&Width&ND&Fit&Ready&Group&Cover).
refine(YfDX initial call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch hp
regions pre dst post src rv M _ Reg H A Lim S D In Width ND Fit Ready Group Cover Run).
exact(Yn _ _ _ _ _ _ R Inside).
Qed.
End Sites.
End QbAX.

Module QbAY.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx Qay QQ Qaw QaD.

Import Qf0 QPe QNL Qad Qae QZ QTe QTJ QaO Qnu Qbf.
Import alignment.
Import Parameters.
Definition YF0 {F}(s:state 64 F) (ev l hp:word 64) (P:footprint):=
exists data n cap,Yo s hp/\w2n hp<=scratchStart/\Yfa s l data n cap/\
0<cap/\n<=cap/\scratchStart<=w2n l/\w2n l+24<=w2n ev/\w2n data+8*cap<=w2n l/\
(forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)).


Theorem YfDh {F}(s z t:state 64 F)ev l hp P key e rv value:
mapped s ->w2n ev<=scratchEnd ->YF0 s ev l hp P ->
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
exists stop,YF0 t ev l stop P/\w2n hp<=w2n stop/\(aligned 3 hp ->aligned 3 stop) /\
forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound(data&n&cap&Heap&Limit& (B&Len&K) &Pos&Size&Lower&Header&End&Sep)Run.
change scratchStart with(w2n Yz)in Limit,Lower.
assert(Fit:16*cap<dimword 64)by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia).
set(R:=fun a=>P a \/w2n ev<=w2n a).
assert(Protected:YcMm s l R).
{ apply(YdWE s l data hp n cap R M Heap Limit Fit Size B Len K).
- intros Spare a[Old|High] [Eq|Eq];try specialize(Sep a Old);apply(f_equal w2n)in Eq;
first[rewrite word_mul_n2w,Yq in Eq by(pose proof(w2n_lt ev);lia)|rewrite Yq in Eq by(pose proof(w2n_lt ev);lia)];lia.
- intros Full Span a Side[(off&In&Eq)|(Over&Before)].
+destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);
destruct Side as[Old|High];try specialize(Sep a Old);lia.
+destruct Side as[Old|High];try specialize(Sep a Old);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(YeB0(YLy s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdWF s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
set(stop:=if n<?cap then hp else Yab hp(n2w(8*cap*2)))in*;injection Value as<-.
intros writer Val Write;destruct(YbH writer t(Var Local key)e _ value(YaS _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n<capacity/\w2n base+8*capacity<=w2n l/\w2n hp<=w2n stop<=w2n Yz).
{ unfold base,capacity,stop in*;destruct(n<?cap)eqn:Test;[apply N.ltb_lt in Test|apply N.ltb_ge in Test];lia. }
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt l);lia);reflexivity).
exists stop;split.
- exists base,(n+1),capacity;split;[unfold Yo;rewrite(proj2(Ybj _ _ _ _ Write));exact Frontier|].
split;[unfold scratchStart;change(w2n stop<=2952790016);change(w2n Yz)with 2952790016 in*;lia|split].
+destruct New as(B' &N' &K');unfold Yfa,Yj in*;split;[|split];rewrite Keep;try assumption;
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yq in Clash by(pose proof(w2n_lt ev);lia);lia.
+split;[lia|split;[lia|split;[exact Lower|split;[exact Header|split;[lia|]]]]].
intros a Old;specialize(Sep a Old);unfold base,capacity;destruct(n<?cap);lia.
- split;[lia|split;[unfold stop;destruct(n<?cap);[auto|intros;apply aligned_align]|]].
intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End QbAY.

Module QbAZ.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx Qay QQ Qaw QaD QbAY QZ.
Import Parameters.
Import alignment.
Theorem YfDi {F}(s t:state 64 F)ev log l hp rv P:
mapped s ->w2n ev+280<=scratchEnd ->Ya s(strlit "e")ev ->Ya s(strlit "log")log ->
Yj s ev 88=panSem.Word l ->YF0 s ev l hp P ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,YF0 t ev l stop P/\Yj t ev 88=panSem.Word l/\w2n hp<=w2n stop/\(aligned 3 hp ->aligned 3 stop) /\forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound E Lg List Layout Run;pose proof(proj1 M:code s=Yi)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args&b&ls&sh&slot&z&last&Args&Look&Call&Body& ->).
lazymatch type of Args with extra.OPT_MMAP _[?read;_] =_=>set(field:=read)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(YsZ s _ ev 88 _ v E List R)as ->;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&End);apply Ypb in End;subst last.
assert(Val:eval(set_var(strlit "slot")slot(set_locals(locals s)z))(Var Local(strlit "log"))=Some(ValWord log)).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg. }
destruct(YfDh s z u ev l hp P(strlit "slot")(Var Local(strlit "log"))slot log M ltac:(lia)Layout Call Val Put)as(stop&Next&Span&Align&Keep).
exists stop;split;[exact Next|split;[|exact(conj Span(conj Align Keep))]].
change(Yj u ev 88=panSem.Word l);unfold Yj;rewrite Keep;[exact List|right;rewrite Yq by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QbAZ.

Module QbAa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QbAY QZ Qap QQ QY QU QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb9p Qy0 QPV QLI QaO Qf0 QLD QaF Qm0 Qad Qae.
Definition merge_protected(parent:word 64)(P:footprint):footprint:=fun a=>P a \/a=(parent+n2w 88)%w.
Theorem YfDj {F}(s:state 64 F)parent l hp(P X:footprint):
(forall a,X a ->w2n parent<=w2n a) ->
YH parent ->Yj s parent 88=panSem.Word l ->YF0 s parent l hp P ->
YiX s parent(fun a=>P a \/X a).
Proof.
intros Extra(_&Roof&_)Slot(data&n&cap&Heap&Limit&Words&Pos&Fit&Floor&Head&End&Sep).
assert(Room:w2n parent+280<dimword 64)by(change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia).
exists l,data,n,cap;split;[exact Slot|split;[exact Words|split;[exact Floor|split;[exact Head|split;[exact Pos|split;[exact Fit|split;[exact End|]]]]]]].
intros a Own Vector;assert(Band:(w2n a+8<=w2n hp/\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)) \/w2n parent<=w2n a).
{ destruct Own as[A|High];[left;exact(Sep a A)|right;exact(Extra a High)]. }
destruct Vector as[(i& [<-|[<-|[<-|[]]]] & ->)|(Lo&Hi)];rewrite ?Yq in Band by lia;lia.
Qed.
End QbAa.

Module Q78.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb56 QbAU QbAV Qb47 QbAW QcJ QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa2 QU QcR QY Qap Qae QaO Qad QT.
Open Scope N_scope.
Import Qb47 Qb9g QbK Qll QaF Qm0 Qah QYq QbAa Qb9p QPV QLD QZ Qax QbAX.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf8J).
Local Example YfDk:arena_check Yf8K success=true/\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)YfDU=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Definition YfDl(xs:list(exp 64)):=match xs with[Var Local k]=>bool_decide(k=strlit "child")|_=>false end.
Local Definition YfDm(p:prog 64):=match p with
|Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "incorporate_child_on_success") &&negb(YfDl xs)
|_=>false end.
Local Example child_arguments_checked:
forallb(YaG YfDm(fun _=>true))(functions guestAst)=true/\
excludes_site YfDm(fun _=>true)QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfDn {F}(initial x:state 64 F)site args p ls rt:
mapped initial ->reached QG.entry_call initial site x ->YN site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
reached Ydd x p(set_locals ls(dec_clock x)).
Proof.
intros M R Here E.
pose proof(YaT _ _(proj1 child_arguments_checked)_ _ _ _(proj1 M)(proj2 child_arguments_checked)R)as Check.
assert(Yes:YfDl args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
cbn[YfDm]in Check;destruct(YfDl args);[reflexivity|discriminate Check|reflexivity|discriminate Check]. }
assert(Args:args=[Var Local(strlit "child")]).
{ destruct args as[|e[|u tl]];try discriminate Yes;destruct e;try discriminate Yes;
destruct v;try discriminate Yes;cbn[YfDl]in Yes;apply bool_decide_spec in Yes;now subst. }
subst args;exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ E)).
Qed.
Section Merge.
Context {F:Type}(s en:state 64 F)(bs tx msg dir hp parent:word 64)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Definition reads a:=Yet0 en bs tx msg dir hp owns a \/watch a.
Local Definition fields(a:word 64):=a=(parent+n2w 88)%w \/a=(parent+n2w 216)%w.
Definition YfDo:=(exists l,Yj en parent 88=panSem.Word l/\QbAY.YF0 en parent l hp reads) /\YuL s(fun a=>reads a \/fields a).
Theorem YfDp t child rv pl rows n bo arr log buf ws floor fence first packet bytes:
mapped s ->reached Ydd s success en ->
YH parent ->w2n child+280<=w2n parent ->YF s parent ->YF en parent ->Ya en(strlit "child")child ->
Yo s hp ->Yo en hp ->YfDo ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
evaluate(success,en)=(Some(panSem.Return rv),t) ->
Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
(forall a,watch a ->memory t a=memory en a) /\Yj t parent 216=Yj en parent 216.
Proof.
intros M R Fr Gap Ev Evc Ch Ps H((l&Field&Storage) &Union)Reg Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Roof.
change(w2n parent+280<=2965299200)in Roof.
assert(Room:w2n parent+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,fields a ->w2n parent<=w2n a).
{ intros a[->| ->];rewrite Yq by lia;lia. }
pose proof(YfDj en parent l hp reads fields High Fr Field Storage)as Own.
pose proof Storage as(data&count&cap&_&Lim&_&_&_&_&_&_&Sep).
assert(Bound:forall a,reads a ->w2n a+8<=w2n hp)by(intros;apply Sep;assumption).
assert(Away:forall a,reads a \/fields a ->YAM parent a/\a<>(parent+n2w 96)%w).
{ intros a Held;assert(Off:forall i,List.In i[64;72;184;192;96] ->a<>(parent+n2w i)%w).
{ intros i I Eq;destruct Held as[Old|[F1|F2]].
- specialize(Bound a Old);rewrite Eq,Yq in Bound by(cbn in I;lia);cbn in I;lia.
- rewrite F1 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
- rewrite F2 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
split;[intros i I;apply Off;cbn in*;tauto|apply Off;cbn;tauto]. }
pose proof(Yf8r s en t parent child hp rv(fun a=>reads a \/fields a)
M R Fr Gap Ev Evc Ch Ps Lim(fun a I=>match I with or_introl A=>or_introl(Bound a A)|or_intror B=>or_intror(High a B)end)
(or_intror(or_introl eq_refl))Away Own Union Run)as Keep.
destruct(proj1 Reg)as(h&os&fs&ws0&Ptr&A&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yf8L success en t hp _(proj1 YfDk)Me H A Lim Run Logic.I)as(top&End&Al&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[|exact(conj(fun a W=>Keep a(or_introl(or_intror W)))(Keep _(or_intror(or_intror eq_refl))))].
refine(Yet2 en bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes top
Me Reg H End Al Grow _ Dom Byte(fun a X=>Keep a(or_introl(or_introl X)))).
intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YfDk)key I)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qah.Yap key merge_allow Closed(_,en)(proj1 Me)Check _ _ Run).
Qed.
End Merge.
End Q78.

Module QbAb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbAU QbAV Qb47 QbAW QcJ QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa2 QU QcR QY Qap Qae QaO Qad QT.
Open Scope N_scope.
Import lemmas.
Import QbAX QbAY QTJ QTe QZ Qnu Qf0 Qjt QbAZ Qb9h Q78 QPV QZ4.
Lemma YfDq {F}(s:state 64 F)parent cursor:
scratchStart<=w2n cursor ->YgM s parent cursor ->YZ3 s parent(w2n cursor+1).
Proof.
intros Low(l&data&Start&Span&End&Slot&D&N&C).
exists l,data,0,4;refine(conj Slot(conj(conj D(conj N C))_));repeat split;lia.
Qed.
Lemma YfDr {F}(s:state 64 F)parent l data count cap hp(P:word 64->Prop):
Yo s hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->
Yfa s l data count cap ->0<cap ->count<=cap ->scratchStart<=w2n data ->
w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->YF0 s parent l hp P.
Proof.
intros H High Below Vec Pos Size Low Span End.
exists data,count,cap;refine(conj H(conj High(conj Vec(conj Pos(conj Size _))))).
split;[lia|split;[exact End|split;[exact Span|]]];intros a W;specialize(Below a W);split;[exact Below|left;lia].
Qed.
Theorem YfDs {F}(s t:state 64 F)parent l data count cap hp entry rv:
mapped s ->YH parent ->Yo s hp ->w2n hp<=scratchStart ->Yj s parent 88=panSem.Word l ->
Yfa s l data count cap ->count<cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->
Ya s(strlit "e")parent ->Ya s(strlit "log")entry ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
Yj t data(count*8)=panSem.Word entry/\YZ3 t parent(w2n data).
Proof.
intros M Fr H Lim Field Vec Fit Low Span End E L Run.
pose proof(proj1(proj2 Fr))as Roof.
assert(Store:YF0 s parent l hp(fun _=>False)).
{ exact(YfDr s parent l data count cap hp _ H Lim(fun _ Abs=>False_rect _ Abs)Vec ltac:(lia)ltac:(lia)Low Span End). }
destruct(YfDi s t parent entry l hp rv _ M Roof E L Field Store Run)as(top&_&Field' &_).
change scratchEnd with 2965299200 in Roof.
destruct(Yf8P s t parent entry l data hp count cap rv M H Lim ltac:(change(w2n Yz)with scratchStart;lia)
ltac:(lia)ltac:(lia)Span ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
E L Field Vec Run)as(Next&Size&Bounds&Cell&_).
assert(Spare:(count<?cap)=true)by(now apply N.ltb_lt).
rewrite Spare in Next,Size,Bounds,Cell;split;[exact Cell|].
exists l,data,(count+1),cap;refine(conj Field'(conj Next _));repeat split;lia.
Qed.
End QbAb.

Module QbAc.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QmY Qb5 Qb0 QcS QSC Qao Qel Qc5 Qa1 Qak QN Qa2 QJ QU QPt.
Open Scope N_scope.
Import extra.
Import Qafn Qae Qaf QT Qaw QdZ.

Import Qc5.
Lemma YfDt {F}(s caller:state 64 F)key actual tail site args:
code s=Yi ->lreach(YdTk key 32(Seq(YdTl actual)tail))s site caller ->
YN site(strlit "build_mpt_indexed")args ->~In args(allcalls(strlit "build_mpt_indexed")tail) ->
memory caller=memory s.
Proof.
intros C Path Here Absent.
destruct(YmY _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(YpX s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdT en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(YfB _ _ _ _ _ _ Right Here)as Bad;exact(False_rect _(Absent Bad)).
Qed.
Theorem YfDu {F}(s caller:state 64 F)site args:
code s=Yi ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error Y0V 0 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1 final_execution_builder_shapes)in Path.
eapply YfDt;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[Eq|[]]];discriminate Eq.
Qed.
Theorem YfDv {F}(s caller:state 64 F)site args:
code s=Yi ->lreach YdTj s site caller ->YN site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error Y0V 1 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1(proj2 final_execution_builder_shapes))in Path.
eapply YfDt;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[]];discriminate Eq.
Qed.
End QbAc.

Module QbAd.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafn Qafp Qafx QagC Qagk Qb0 QPt QPT QaO Qad Qaf QN QT QJ Qa2 Qao Qae QU QdZ Qel QG Qcn QQ Qau Qam Qaj Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbAc Qc5 Qafo.
Theorem YfDw input ctxt s0 k s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->
(Some args=List.nth_error Y0V 0 \/Some args=List.nth_error Y0V 1) ->
Yo s hp ->w2n hp<=w2n Yz ->
(forall a,cells frame a ->w2n YG<=w2n a/\Y1Y start a/\w2n a+8<=w2n hp) ->
(Some args=List.nth_error Y0V 1 ->forall u ls,let actual:=[loc "txs";loc "ntx";loc "txroot"]in
lreach tx_root_allocation s(YdTl actual)u ->
QJ.entry_call u(strlit "build_mpt_indexed")actual(Yh guestFn_build_mpt_indexed)ls One ->
YdRl start(set_locals ls(dec_clock u))) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites At Trail Here[First|Second]H Cap Cells Inputs Held.
- rewrite(YfDu s caller site args(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Trail Here First);exact Held.
- pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
pose proof(proj1 final_execution_builder_shapes)as Shape;rewrite Shape in Trail.
destruct(YdTp s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdTj hp frame C Trail Here
ltac:(injection Second as ->;cbn;intros[Eq|[]];discriminate Eq)H Cap Held)as(z&Step&Rest&Fz&_).
{ intros u z Visit Out Mark Room Limit Fu Run.
rewrite<-Shape in Visit;pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Visit))as Call.
apply(YdU6 input ctxt s0 k u z(loc "txs")(loc "ntx")(strlit "txroot")hp(Yab hp(n2w 32))frame D Sites Call).
- intros ls Enter;exact(Inputs Second u ls Visit Enter).
- exact Out.
- exact Mark.
- pose proof(w2n_lt(Yab hp(n2w 32)));lia.
- intros a Own;destruct(Cells a Own)as(Front&Key&Old);repeat first[assumption|split|left;lia|lia].
- exact Fu.
- exact Run. }
rewrite(YfDv z caller site args(Yc2 _ _ _ _ C Step)Rest Here Second);exact Fz.
Qed.
End QbAd.

Module QbAe.
Import Qa2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QQ9 Qeu QfF QaN QJ QN Qaf Qac QaO Qao QtS QmY Qb5 Qafn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qagq Qb0.
Definition YfDx(f:mlstring):=existsb(fun k=>bool_decide(f=k))(List.map strlit
["process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"compute_state_root"]).
End QbAe.

Module QbAf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaej Qaem Qck Qaf Qao QG Qa2 QJ Qax QN QT QdZ.
Open Scope N_scope.
Import Qel Qaeq QgJ QeU Qad QcE Qgz Qae QU QPt Qafn Qb0.
Local Transparent Yi.
Local Opaque guestAst.
Import QahL Qagk Qagi Qagj Qam Qcn QPT QafG QcX Qaj Qaf.
Import SourceSemantics.
Import panProps.
Import QmY.
Definition YfDy:list(exp 64) := [Var Local(strlit "txs");Var Local(strlit "ntx");Var Local(strlit "txroot")].
Definition YfDz(args:list(exp 64)) :=args=YfDy.
Local Lemma YfE0 {F}(start caller:state 64 F)site:
code start=Yi ->reached QG.entry_call start site caller ->
YN site(strlit "build_mpt_indexed")YfDy ->
exists block,reached QG.entry_call start YiK block/\lreach YiK block site caller.
Proof.
intros C Path Here.
destruct(YM2 _ _ _ _ Path)as[Local|(p&initial&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfB _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(YfB _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdQT(functions guestAst)name params pc r(strlit "build_mpt_indexed")YfDy DF A)as M.
change(In name(YdQS(strlit "build_mpt_indexed")))in M;rewrite(proj1 ProofBatch0060.QPt.lists_checked)in M.
destruct ProofBatch0060.QPt.declarations as(B&S);destruct ProofBatch0060.QPt.lists_checked as(_&BA&_).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=YiK)by(unfold YiK;congruence);subst pc;eauto.
Qed.

Theorem YfE1 input ctxt s0 k site caller ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->YdZh YfDz start ->
reached QG.entry_call start site caller ->YN site(strlit "build_mpt_indexed")YfDy ->
QJ.entry_call caller(strlit "build_mpt_indexed")YfDy(Yh guestFn_build_mpt_indexed)ls One ->
YdRl start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values At Here Enter.
pose proof(evaluate_decls_functions _ guestAst s0 D)as C0.
destruct(YfE0 start caller site C0 At Here)as(block&En&Path).
destruct(YdXK input ctxt s0 k block site caller YfDy D Sites En Path Here)
as(source&rows&tx&rc&n&top&_&Tail&Tx&Rc&N&Order&_&Bound&Left&Right&Fit&Hp).
pose proof(YP _ start C0 _ _ At)as C.
destruct(YdXX rows caller site YfDy top C Tail Here Hp Fit)as(mark&Mark&High&Cap).
assert(Room:w2n tx+16*n<=w2n mark)by lia.
pose proof(Values block site caller(strlit "txs")(strlit "txroot")tx n mark En Path(or_introl(conj eq_refl eq_refl))
eq_refl Here Tx N Bound Mark Room)as V.
pose proof Enter as(vs&Args&Lookup&Tick).
destruct(ProofBatch0061.Qagk.YdXY(eval caller) (Var Local(strlit "txs"))(Var Local(strlit "ntx"))(Var Local(strlit "txroot"))_ _ _ Tx N Args)as(out&A).
destruct(YpX caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_& ->).
exists mark,tx,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold Y9C;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]].
Qed.
End QbAf.

Module QUj.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafn Qafp Qafx QagC Qagk Qb0 QPt QPT QaO Qad Qaf QN QT QJ Qa2 Qao Qae QU QdZ Qel QG Qcn QQ Qau Qam Qaj Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbAc Qc5 Qafo QbAd QbAe QbAf QahL Qago QIU QcG QcY Qeq QcU QtS Qeu QaN Qagq QmY QaS QbV QrZ QTA QTy QSC QLU QSc QSi Qagi.
Local Lemma YfE2 input ctxt s0 k block caller site args tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start YiK block ->
lreach YiK block site caller ->YN site(strlit "build_mpt_indexed")args ->
Ya caller(strlit "txs")tx ->w2n YG<=w2n tx/\Y1Y start tx.
Proof.
intros D start Sites Block Path Here Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTi _ _ _ _ block caller _ _ receipt_binding_before_builders Path Here)as(u&At&To).
destruct(Ycqs start u M Base Sites(Yn _ _ _ _ _ _ Block At))
as(bo&arr&w&hp& (init&Seen&Heap) &A&_&_&_&_&Gap&_).
pose proof(YiH(strlit "txs")YtC u site caller eq_refl To)as Same.
unfold Ya in Tx,A;rewrite Same,A in Tx;injection Tx as<-.
destruct(YdKH start init Yas M Base eq_refl Seen)as(ptr&H&Low&_).
unfold Yo in Heap;rewrite Heap in H;injection H as<-.
pose proof(YdXH input ctxt s0 k init bo D M Seen Heap)as Keys.
split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Definition YfE3 tx rc mark n:=YbBn
(Y6X tx mark n)(Y6X rc mark n).
End QUj.

Module QbAg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb QTK Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QTA QSc QcG QcY QaS QRJ QQw QfF.
Definition YfE4(f:mlstring):=existsb(fun k=>bool_decide(f=k))
(map strlit["lst_push";"clear_account_preserving_balance";"incorporate_tx_into_block"]).


Definition YfE5(p:prog 64):=match p with
|Store(Var Local x)_=>bool_decide(x=strlit "slot") ||bool_decide(x=strlit "rl")
|Store(Op asm.Add[Var Local x;_])_=>bool_decide(x=strlit "stable_logs") ||bool_decide(x=strlit "stable_lp")
|_=>false end.
Import QAv.


Local Definition YfE6 p:=YfE5 p||YdXl p.
Local Definition log_calls f:=YfE4 f||bool_decide(f=strlit "lst_new") ||returning_memory_reader 8 f.
Local Example receipt_suffix_checked:checked_frame_control YfE6 log_calls Ytj=true.
Proof. vm_compute;reflexivity. Qed.
End QbAg.

Module QbAh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb QTK Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QTA QSc QcG QcY QaS QRJ QQw QfF QUp QcP Qck Qlf Qdx Qeq Qdd Qbf.
Definition YfE7 mark parent:=
YBf mark parent Ymj/\
excludes_site(YhU mark parent) (fun _=>true)Yi8=true/\
mark Yi8=false.
Example array_tail_stable_origins:
YfE7 YdL0 YdL1/\ YfE7 YdL1 YdL2.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfE8 {F} mark parent(s u:state 64 F)q:
YfE7 mark parent ->code s=Yi ->
reached Yi8 s q u ->mark q=true ->
exists p v,reached Yi8 s p v/\ child_run p v q u/\ parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Yf8 mark parent Ymj D P Yi8 s u q C Root Off At Mark)
as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.

Import QyP.
Lemma YfE9 {F} (s u:state 64 F) (low:N) :
mapped s ->YjA(Yks(low))s ->
reached Yi8 s YdKz u ->
exists hp data,Ya u(strlit "stable_logs")hp/\ low<=w2n hp/\ w2n hp+24<=w2n data<=w2n Yz/\ Yj u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct array_tail_stable_origins as(First&Second).
destruct(YfE8 _ _ _ _ _ First(proj1 M)At eq_refl)as(q&v&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdL1]in Q;apply andb_true_iff in Q as(L&R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(YfE8 _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YdL1];rewrite R;reflexivity))
as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdL2]in B.
apply andb_true_iff in B as(Names&_);apply andb_true_iff in Names as(K&N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct H as(vs&_&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof H as(vs&_&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;
assert(Inside:reached Yi8 s(Yh guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(Yo9 YbiZ Yi8 s _(Yh guestFn_lst_new)low factory_excludes_heap_primitives(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)Floor Inside eq_refl)
as(hp&Heap&Old&Limit).
destruct(YdKy(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))
as(cap&_& -> &Room&Ptr&_).
exists hp,(Yab hp(n2w 24));split;[apply YaS|auto].
Qed.


Theorem YfEA {F}(rows s:state 64 F)top frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yi8 rows Ytj s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
YFp Ytj s(fun st=>holds frame(memory st))YdKz.
Proof.
intros M H Cap Path Cells u t r At E Good Held.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
destruct(YfE9 rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)
as(hp&data&Ptr&Bound&Room&_).
pose proof(Ybd _ _ _(n2w 8)Ptr)as Addr.
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- unfold YdKz in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(Var Local(strlit "nl")));[|injection E as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- apply(YrW u t _(Var Local(strlit "nl"))_(w2n top)(path_mapped _ _ _ _ M Site)Addr).
+rewrite Yq by(pose proof(w2n_lt data);lia);lia.
+exact E.
+lia.
Qed.
End QbAh.

Module QbAi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb QTK Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QTA QSc QcG QcY QaS QRJ QQw QfF QUp QcP Qck Qlf Qdx Qeq Qdd Qbf QbAh QQD QaT Qbk Qll QbL Qbx QaD QaM.
Local Example stable_read_origin:YfE7 YdL7 YdL8.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Theorem YfEB {F}(s u:state 64 F)(low:N)q v:
mapped s ->YjA(Yks(low))s ->
reached Yi8 s(Dec(strlit "stable_lp")One YdLA q)u ->
eval u YdLA=Some v ->
exists data,v=ValWord data/\low<=w2n data<=w2n Yz.
Proof.
intros M Floor At V.
destruct(YfE8 _ _ _ _ _ stable_read_origin(proj1 M)At eq_refl)as(p&x&Seen&Edge&Q).
destruct p;try discriminate Q;cbn[YdL8]in Q;apply andb_true_iff in Q as(A&B).
apply YdL9 in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached Yi8 s YdKz x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(YfE9 s x low M Floor Site)as(hp&data&H&Old&Room&Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybj _ _ _ _ Write));exact H. }
pose proof(Ybd _ _ _(n2w 8)H)as Addr.
assert(Cell:Yj u hp 0=panSem.Word data).
{ unfold Yj in*;rewrite(YrW x u _(Var Local(strlit "nl"))_(w2n hp+8)
(path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yq by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yq by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(YsZ u _ _ _ _ _ Pos Cell V)|lia].
Qed.
Theorem YfEC {F}(s u:state 64 F) (low:N):
mapped s ->YjA(Yks(low))s ->
reached Yi8 s YdLD u ->
exists dst,eval u(YdLC(strlit "stable_lp"))=Some(ValWord dst) /\low<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed&_&Bad&_&Ex).
assert(Root:Ye7 YdL7 YdVD(fun _=>true)Yi8=true)by reflexivity.
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Root Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc5 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdVF _ _ Member)as Shape;change(In(YdVF p)[YdVG])in Shape.
assert(Eq:YdVF p=YdVG)by(destruct Shape as[<-|[]];reflexivity).
destruct(YdVH _ Eq)as(rest& -> &Off).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&y&E&Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x YdLA=Some ?val|- _=>
destruct(YfEB s x low _ val M Floor Seen V)as(data& -> &Older&Hi)end.
destruct(Ya2 _ _ _ _ Next)as[(E0&_)|(q&z&E0&R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(YaT _ _ Ex YdVE(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YP _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(YdVE,_)=(None,?z) |- _=>
destruct(YcX _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya2 _ _ _ _ R0)as[(E1&_)|(q&w&E1&R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached YdLG ?st _ _=>assert(Init:YdLH st data)end.
{ exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with YdLH ?st _=>destruct(YdLM st _ data _(path_mapped _ _ _ _ M Seen)Init R1)as(i&D&I&Fit)end.
exists(data+n2w(i*8))%w;split;[exact(YdLI u _ data i D I)|rewrite Yq by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>
pose proof(YaT _ _ Ex tail st YdLD u
ltac:(eapply Yfb;[|exact E1];exact(YP _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.

Import QbAg.
Definition YfED p:=match p with Store(Var Local _)_=>YfE5 p|_=>false end.
Definition YfEE p:=YfE5 p&&negb(YfED p).
Local Example two_stable_stores:YeZ YfEE Yi8=[YdKz;YdLD].
Proof. vm_compute;reflexivity. Qed.
Theorem YfEF {F}(rows s:state 64 F)top frame p:
mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yi8 rows Ytj s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->YfEE p=true ->
YFp Ytj s(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u t r At E Good Held.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yc5 _ _ _ _ _(proj1 M)Site Mark)as Member.
rewrite two_stable_stores in Member;destruct Member as[<-|[<-|[]]].
- exact(YfEA rows s top frame M H Cap Path Cells u t r At E Good Held).
- destruct(YfEC rows u(w2n top)M ltac:(exists top;split;[exact H|lia])Site)as(dst&Addr&Old).
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
+unfold YdLD in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(panLang.Load One(YdLC(strlit "lp"))));[|injection E as _<-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
+exact(YrW u t _ _ dst(w2n top)(path_mapped _ _ _ _ M Site)Addr Old E a ltac:(lia)).
Qed.
End QbAi.

Module QUt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb QTK Qky Qab QTz Qcb Qmo QQ9 QvF QcU Qyb QSi QUj QTA QSc QcG QcY QaS QRJ QQw QfF QbAg Qpl QaN QTR Qri Qeu QeU QbAi QbX Qac.




Definition YfEG {F}(en:state 64 F)tx rc mark i:=
forall v u,reached Yal en Yte v ->caller_path(YuS(strlit "rc"))YwO u Yte v ->
YoA v tx mark(i+1) ->YoA v rc mark i ->
YoA u tx mark(i+1) /\YoA u rc mark i.
End QUt.

Module QUW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QcU Qyb QSi QUj QTA QSc QcG QcY QaS QRJ QQw QfF QOJ Qgs Qpl Qri QTR QTK QaN Qac QDZ Qw5 QgS QvF.
Inductive descriptor_factory:=log_list|fresh_table|transaction_environment|fresh_message.
Definition YfEH k:=match k with log_list=>strlit "lst_new"|fresh_table=>strlit "htab_new"
|transaction_environment=>strlit "te_new"|fresh_message=>strlit "msg_new" end.
Definition YfEI k:=Yh(match k with log_list=>guestFn_lst_new|fresh_table=>guestFn_htab_new
|transaction_environment=>guestFn_te_new|fresh_message=>guestFn_msg_new end).
Definition YfEJ f:=existsb(fun k=>bool_decide(f=YfEH k))[log_list;fresh_table;transaction_environment;fresh_message].
Local Definition YfEK(p:prog 64):=match p with DecCall k One f[Const _]_=>bool_decide(f=strlit "alloc") &&
existsb(fun x=>bool_decide(k=x))(map strlit["l";"t";"te";"m"])|_=>false end.
Local Example factory_floor_check:forallb(YaG YfEK QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example factory_entries:forall k,YfEK(YfEI k)=true/\
exists ps,FLOOKUP Yi(YfEH k)=Some(ps,(YfEI k,One)).
Proof. destruct k;split;first[reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem YfEL {F}(rows s:state 64 F)root top frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yi8 rows root s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
Yxc root s(fun st=>holds frame(memory st))YfEJ.
Proof.
intros M H Cap Path Cells f vs p ls rt Factory Look u z v At Run Before.
apply existsb_exists in Factory as(k&_&Eq);apply bool_decide_spec in Eq;subst f.
destruct(factory_entries k)as(Mark&ps&Fn).
assert(Eq:p=YfEI k)by(eapply(Yai rows _ _ _ _ _ _ _ _(proj1 M)Fn);rewrite(proj1 M);exact Look);subst p.
pose proof(Yn _ _ _ _ _ _ Path At)as To.
destruct(Yo9 YfEK Yi8 rows u(YfEI k) (w2n top)factory_floor_check(proj1 M)
ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To Mark)as(hp&Heap&Old&Limit).
pose proof(path_mapped _ _ _ _ M To)as Mu.
apply(holds_local frame(memory u)(memory z));[|exact Before];intros a Own;specialize(Cells a Own).
destruct k;cbn[YfEI]in Run.
- exact(YdKw u z hp _ a Mu Heap Limit ltac:(lia)Run).
- exact(YbjH u z hp _ a Mu Heap Limit ltac:(lia)Run).
- destruct(new_environment_heap_prefix u z v(proj1 Mu)Run)as(ptr&P&_&Keep).
unfold Yo in P,Heap;rewrite Heap in P;injection P as<-;apply Keep;[change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
- destruct(Ybvn u z v(proj1 Mu)Run)as(ptr&P&_&Keep).
unfold Yo in P,Heap;rewrite Heap in P;injection P as<-;apply Keep;[change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
Qed.
End QUW.

Module QUu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QTA QSc QcG QcY QaS QRJ QQw QfF QOJ Qgs Qpl Qri QTR QTK QaN Qac.


Definition YfEM(p:prog 64):=match p with
|Store(Op asm.Add[Var Global k;Const off])(Op _ _)=>bool_decide(k=strlit "bo") && (w2n off<=?80)
|_=>false end.


Definition YfEN f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"create_ether";"get_account";"htab_new";"htab_set";
"increment_nonce";"keccak256";"lst_new";"memcpy";"msg_new";"process_message_call";"recover_sender_with_chain_id";
"set_account_balance";"te_new";"udiv_small5";"validate_transaction"]).
Local Definition middle_calls f:=if YfEN f then true else returning_memory_reader 8 f.


Lemma YfEO p:YfEM p=true ->exists off op xs,
p=Store(Op asm.Add[Var Global(strlit "bo");Const off])(Op op xs) /\w2n off<=80.
Proof.
destruct p;try discriminate;unfold YfEM;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K&N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto 8.
Qed.
Lemma YfEP {F}(en:state 64 F)bo frame p:
code en=Yi ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
(forall a,cells frame a ->w2n bo+88<=w2n a) ->
YfEM p=true ->YFp Yal en(fun st=>holds frame(memory st))p.
Proof.
intros C Bo Cells Mark;destruct(YfEO p Mark)as(off&op&xs& -> &Bound).
intros s t r At E Good Held.
pose proof(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)At))as K.
assert(A:eval s(Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite<-(n2w_w2n off);apply Ydx;rewrite K;exact Bo. }
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity. }
destruct(Yw9 s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbH _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite<-(n2w_w2n off),Yq in Eq by(pose proof(w2n_lt a);lia);lia.
Qed.
End QUu.

Module QXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf QQf QagI QQD QaT QBL Qck QcP QbAg QUt Qsx QaU QbAi QUp QagH QNL.
Definition YfEQ mark parent:=
YBf mark parent Ymj/\
excludes_site(YhU mark parent)(fun _=>true)Ytj=true/\mark Ytj=false.
Lemma YfER {F} mark parent(s u:state 64 F)q:YfEQ mark parent ->code s=Yi ->
reached Ytj s q u ->mark q=true ->
exists p v,reached Ytj s p v/\child_run p v q u/\parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Yf8 mark parent Ymj D P Ytj s u q C Root Off At Mark)
as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Example suffix_push_origins:forall stable,
YfEQ(YdVW stable)(YdVX stable) /\
YfEQ(YdVX stable)YdVY/\
map YdVZ(YeZ(YiZ(YdVX stable))Ytj)=
[YdVa stable;YdVa stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YfES {F}(s:state 64 F)frame:=forall stable tail u l,
reached Ytj s(DecCall(YHR stable)One(strlit "lst_push")(YZO stable)tail)u ->
eval u(Yba(strlit "bo")(YQE stable))=Some(ValWord l) ->YcMm u l(cells frame).

Theorem YfET {F}stable(s u:state 64 F)frame dst:
code s=Yi ->YfES s frame ->reached Ytj s(YdVV stable)u ->
eval u(Var Local(YHR stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(suffix_push_origins stable)as(First&Second&Shapes).
assert(Mark:YdVW stable(YdVV stable)=true)by(destruct stable;reflexivity).
destruct(YfER _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdVX]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdVX stable(Seq(YdVV stable)q2)=true)by(cbn[YdVX];rewrite Mark,R;reflexivity).
destruct(YfER _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdVY]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YP _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct H as(vs&_&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(Yc5(YiZ(YdVX stable))_ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map YdVZ _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:YdVZ cmd=YdVa stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct(YdVd stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yh guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
Import QAV QfX QbD Qu2 Qbr.
Example suffix_payload_sites:
YfEQ(YdVK receipt_log_pointer)(YdVL receipt_log_pointer) /\
forallb(YaG(YdVL receipt_log_pointer)YxL)(functions guestAst)=true/\
checked_spine(YdVL receipt_log_pointer)YxL Ytj=true/\
shape_spine(YdVL receipt_log_pointer)(YdVI receipt_log_pointer)(YdVM receipt_log_pointer)false Ytj=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfEU {F}(s u:state 64 F)a e v:
code s=Yi ->reached Ytj s(Store a e)u ->YdVK receipt_log_pointer(Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct suffix_payload_sites as(Origin&Closed&Check&Shape).
destruct(YfER _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YTQ _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdVC _ _ _ _ _ _ _ _(YdVN receipt_log_pointer)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdVL]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
cbn[YdVK]in Mark.
repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
cbn[YdVI]in Var;destruct(Ye9 raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End QXL.

Module QVc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QQf QagI QQD QaT QBL Qck QcP QbAg QUt Qsx QaU QbAi QUp QagH QNL QbX QcX.
Definition YfEV f:=YfE4 f&&negb(bool_decide(f=strlit "lst_push")).
Local Example actual_push_signatures:map YdVZ(collect_sites YdVb Ytj)=
[YdVa false;YdVa true].
Proof. reflexivity. Qed.
Local Example actual_slot_stores:collect_sites YfED Ytj=[YdVV false;YdVV true].
Proof. reflexivity. Qed.
Local Lemma YfEW {F}(s:state 64 F)frame stable:
code s=Yi ->YfES s frame ->
YFp Ytj s(fun st=>holds frame(memory st))(YdVV stable).
Proof.
intros C Slots u z r At E Good Held.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own.
unfold YdVV in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u(Var Local(YHR stable)))as[[[dst]| | ]|]eqn:A;try solve[injection E as _<-;reflexivity].
destruct(eval u(Y5O stable))as[val|]eqn:V;[|injection E as _<-;reflexivity].
assert(Scalar:exists w,val=ValWord w).
{ destruct stable;[exact(YfEU s u _ _ val C At eq_refl V)|exact(Yg0 _ _ _ V)]. }
destruct Scalar as[w ->].
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection E as _<-;[|reflexivity].
refine(YB3 _ _ _ _ _ _ _ W);split;[exact(YfET stable s u frame dst C Slots At A a Own)|exact Logic.I].
Qed.
Local Lemma YfEX {F}(s:state 64 F)frame:code s=Yi ->YfES s frame ->
YlC Ytj s(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "lst_push")).
Proof.
intros C Slots site u f args pc ls rt At Here Allowed Enter z rv Run Held;apply bool_decide_spec in Allowed;subst f.
assert(Push:YdVb site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ _ At Push)as Member.
pose proof(in_map YdVZ _ _ Member)as Sig;rewrite actual_push_signatures in Sig.
assert(Bind:exists stable tail,site=DecCall(YHR stable)One(strlit "lst_push")(YZO stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdVe;symmetry;exact E. }
destruct Bind as(stable&tail& ->);destruct Here as(_& <-).
destruct(YdVd stable u pc ls rt(Yc2 _ _ _ _ C At)Enter)as(l&Operand& -> &State).
rewrite State in Run;destruct(Slots stable tail u l(Yac _ _ _ _ At)Operand z rv Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YfEY {F}(rows s t:state 64 F)top ret frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yi8 rows Ytj s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->YfES s frame ->
YlC Ytj s(fun st=>holds frame(memory st))YfEV ->
holds frame(memory s) ->evaluate(Ytj,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M H Cap Path Cells Slots Writers Held Run;pose proof(YP _ _(proj1 M)_ _ Path)as C.
refine(Y2x Ytj s(fun st=>holds frame(memory st))C QbAg.YfE6 QbAg.log_calls _ _
Ytj QbAg.receipt_suffix_checked s t _(lr0 _ _)Run Logic.I Held).
- intros site u f args pc ls rt At Here Allowed Enter;unfold QbAg.log_calls in Allowed.
apply Bool.orb_true_iff in Allowed as[Both|Reader].
+apply Bool.orb_true_iff in Both as[W|New].
*destruct(bool_decide(f=strlit "lst_push"))eqn:Push.
-- exact(YfEX s frame C Slots site u f args pc ls rt At Here Push Enter).
-- apply(Writers site u f args pc ls rt At Here);[unfold YfEV;rewrite W,Push;reflexivity|exact Enter].
*apply bool_decide_spec in New;subst f.
exact(Ydtc _ _ _ _ _ _ _ _ _ _ _ C(YfEL rows s _ top frame M H Cap Path Cells)At Here eq_refl Enter).
+exact(Ydtc _ _ _ _ _ _ _ _ _ _ _ C(YdXn _ _ frame 8 C)At Here Reader Enter).
- intros p Check;apply Bool.orb_true_iff in Check as[Log|Prim];[|apply Ydtb;exact(YdXm _ _ frame p Prim)].
destruct(YfED p)eqn:Push.
+intros u z r At;pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ _ At Push)as Member;rewrite actual_slot_stores in Member.
destruct Member as[<-|[<-|[]]];eapply YfEW;[exact C|exact Slots|exact(Yac _ _ _ _ At)|exact C|exact Slots|exact(Yac _ _ _ _ At)].
+apply Ydtb;apply(YfEF rows s top frame p M H Cap Path Cells);unfold YfEE;rewrite Log,Push;reflexivity.
Qed.
End QVc.

Module QWQ.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.
Definition YfEZ {F}(s:state 64 F)(top l:word 64):=exists data count cap,
Yfa s l data count cap/\count<=cap/\w2n top<=w2n l/\w2n l+24<=w2n Yz/\
w2n top<=w2n data/\w2n data+8*cap<=w2n Yz.
Definition YfEa {F}(s:state 64 F)top:=forall stable tail u l,
reached Ytj s(DecCall(YHR stable)One(strlit "lst_push")(YZO stable)tail)u ->
eval u(Yba(strlit "bo")(YQE stable))=Some(ValWord l) ->YfEZ u top l.
Theorem YfEb {F}(rows s:state 64 F)top frame:
mapped rows ->Yo rows top ->w2n top<=w2n Yz ->reached Yi8 rows Ytj s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->YfEa s top ->YfES s frame.
Proof.
intros M H Cap Path Cells Layout stable tail u l Site Operand.
destruct(Layout stable tail u l Site Operand)as(data&n&cap& (Base&Count&Capacity) &Size&Header&HeaderEnd&Data&End).
pose proof(Yn _ _ _ _ _ _ Path Site)as To.
destruct(Yo9 YdVY Yi8 rows u _(w2n top)push_excludes_heap_writers(proj1 M)
ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To eq_refl)as(hp&Heap&Old&Limit).
change(w2n Yz)with 2952790016 in*.
assert(Fit:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(YdWE u l data hp n cap _(path_mapped _ _ _ _ M To)Heap Limit Fit Size Base Count Capacity _ _).
- intros Spare a Own[->| ->];specialize(Cells _ Own).
+rewrite Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite word_mul_n2w,Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a Own[(off&In& ->)|(High&_)];specialize(Cells _ Own);[|lia].
destruct In as[<-|[<-|[<-|[]]]];rewrite Yq in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YfEc {F}(en:state 64 F)tx rc mark top i:=forall s,reached Yal en Ytj s ->
YfEa s top/\YlC Ytj s
(fun st=>holds(YfE3 tx rc mark(i+1))(memory st))YfEV.
Theorem YfEd {F}(rows en:state 64 F)tx rc mark top n i:
mapped rows ->Yo rows top ->w2n top<=w2n mark<=w2n Yz ->reached Yi8 rows Yal en ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->i<n ->
YfEG en tx rc mark i ->YfEc en tx rc mark top i ->
YdZD en tx rc mark i.
Proof.
intros M H Cap Path Left Right I Middle Effects;split;[exact Middle|].
intros s t ret Visit Run Pair;destruct(Effects s Visit)as(Layout&Writers).
set(frame:=YfE3 tx rc mark(i+1)).
assert(T:=fun a C=>YdZ0 tx mark(i+1)a C ltac:(lia)).
assert(R:=fun a C=>YdZ0 rc mark(i+1)a C ltac:(lia)).
assert(Cells:forall a,cells frame a ->w2n a+8<=w2n top)by(intros a[A|A];[destruct(T a A)|destruct(R a A)];lia).
pose proof(Yn _ _ _ _ _ _ Path Visit)as To.
enough(Final:holds frame(memory t))by exact(proj2 Final).
apply(YfEY rows s t top ret frame M H ltac:(lia)To Cells(YfEb rows s top frame M H ltac:(lia)To Cells Layout)Writers);[|exact Run].
split;[intros a A B;destruct(T a A);destruct(R a B);lia|exact Pair].
Qed.
End QWQ.

Module QbAj.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qch QbC Qfg Qav Qah QhJ Qb0 QeD Qgt QbV QhW Qb5 QhO Qg9 QhX QhM QeQ Qfr QhK Qac Qaz Qas Qca QeR Qes Qf3 QaC QFL.

Import Qbs Qfe Qcr Qfx QaI Qbb Qey Qd2 Qar Qdw Qdq Qev Qde Qcn Qai QUT Qoh Qaq Qa5 Qd6 Qhk Qhc QhS QhU Qah2 Qah5 QaXx QbD QIU QqU QOG QmY QLU QZ QaO QaS QDh Qam Qaf QaN Qak QaY Qbx Qea Qbr Qaw Qad Qbf.
Local Definition way {F}(last:state 64 F):=(caller_path YIh YkH last).
Lemma YfEe {F} k key args q(s last:state 64 F)bo limit fields:
mapped s ->Yn9 s bo limit fields ->
way last(DecCall key One(YN8 k)args q)s ->
exists pc ls rt v z,QJ.entry_call s(YN8 k)args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord v)),z) /\
let bound:=set_var key(ValWord v)(set_locals(locals s)z)in
mapped bound/\Yn9 bound bo limit fields/\way last q bound.
Proof.
intros M Live Path;inversion Path;subst.
match goal with Shape:shape_of ?v=One|- _=>destruct(Ye9 v Shape)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|]].
lazymatch goal with Ent:QJ.entry_call s _ args ?pc ?ls ?rt,E:evaluate(?pc,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
split;[exact(YQ _ en fin _ E M)|split;[exact(YcxI k s fin args pc ls rt rv bo limit fields M Live Ent E)|eassumption]]end.
Qed.
Lemma YfEf {F} q(s last:state 64 F)bo limit fields name off value:
mapped s ->Yn9 s bo limit fields ->Ya s name value ->off+8<=88 ->
(forall j v,List.In(j,v)fields ->j<>off) ->YIh(YcxM name off q)=false ->
way last(YcxM name off q)s ->
exists next,mapped next/\Yn9 next bo limit((off,value)::fields) /\way last q next.
Proof.
intros M Live NameWord Bound Apart Off Path;unfold YcxM in Path;inversion Path;subst;try congruence.
lazymatch goal with E:evaluate(Store _ _,_)=(None,?mid) |- _=>
destruct(YcxJ s mid bo limit fields off(Var Local name)value Live NameWord ltac:(lia)Apart E)as((B&L&Floor&Kept) &Slot);
exists mid;split;[exact(YQ _ s mid None E M)|split;[|assumption]]end.
split;[exact B|split;[exact L|split;[exact Floor|]]];intros j x[Eq|Old];[injection Eq as<- <-;exact(conj Bound Slot)|exact(Kept j x Old)].
Qed.
Lemma YfEg {F}(s z:state 64 F)key args pc ls rt value bytes bo limit fields:
mapped s ->Yn9 s bo limit fields ->
extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->QJ.entry_call s(strlit "alloc")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),z) ->
let bound:=set_var key(ValWord value)(set_locals(locals s)z)in
Yn9 bound bo limit fields ->limit<=w2n value/\Yn9 bound bo(w2n value+w2n bytes)fields.
Proof.
intros M Live A(vs&V&L&_)E bound Kept;rewrite A in V;injection V as<-.
unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>destruct(YdT en z bytes(ValWord value)(proj1 M)eq_refl E)as(hp&H&Grow&Hi&Eq&_&G)end;injection Eq as<-.
destruct Live as(_&Base& (h&Old&Low&Cap) &_);change(Yo s value)in H;unfold Yo in H;rewrite H in Old;injection Old as<-.
specialize(Grow Cap);destruct Kept as(B&_&_&Fields).
split;[exact Low|split;[exact B|split;[lia|split;[|exact Fields]]]].
exists(Yab value bytes);split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab value bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Local Lemma YfEh {F} key args q(s last:state 64 F)bo limit fields off:
mapped s ->Yn9 s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
YIh(YcxM key off q)=false ->
way last(DecCall key One(strlit "lst_new")args(YcxM key off q))s ->
exists next,mapped next/\Yn9 next bo limit fields/\way last q next.
Proof.
intros M L Small Apart Unmarked P.
destruct(YfEe BlockList key args _ s last bo limit fields M L P)as(pc&ls&rt&val&z&_&_&Mb&Live&Path).
destruct(YfEf q _ last bo limit fields key off val Mb Live(YaS _ _ _)Small Apart Unmarked Path)as(v&Mv& (B&Bound&Floor&Entries) &Tail).
exists v;split;[exact Mv|split;[|exact Tail]];split;[exact B|split;[exact Bound|split;[exact Floor|]]];intros j x Old;apply Entries;right;exact Old.
Qed.
Local Lemma YfEi {F} key args q(s last:state 64 F)bo limit fields off bytes:
mapped s ->Yn9 s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->
off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->YIh(YcxM key off q)=false ->
way last(DecCall key One(strlit "alloc")args(YcxM key off q))s ->
exists next value,limit<=w2n value/\mapped next/\Yn9 next bo(w2n value+w2n bytes)((off,value)::fields) /\way last q next.
Proof.
intros M L Args Small Apart Unmarked P.
destruct(YfEe BlockAllocate key args _ s last bo limit fields M L P)as(pc&ls&rt&val&z&Ent&Run&Mb&Live&Path).
destruct(YfEg s z key args pc ls rt val bytes bo limit fields M L Args Ent Run Live)as(Low&New).
destruct(YfEf q _ last bo _ fields key off val Mb New(YaS _ _ _)Small Apart Unmarked Path)as(v&Mv&Lv&Tail).
exists v,val;auto.
Qed.
Local Lemma YfEj {F}(s t:state 64 F)bo limit fields:
mapped s ->Yn9 s bo limit fields ->way t Ywl s ->Yn9 t bo limit fields.
Proof.
intros M L Path.
change(way t(Seq YdYX(Seq Skip YkH))s)in Path.
inversion Path;subst;try discriminate;match goal with E:evaluate(YdYX,s)=(None,?mid),R:caller_path _ _ _(Seq Skip _)_|- _=>
rename E into Call;assert(Lm:Yn9 mid bo limit fields);[clear R Path|inversion R;subst;try discriminate;match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end;match goal with Q:caller_path _ _ _ YkH _|- _=>rewrite<-(YdYl _ _ _ _ _ Q eq_refl);exact Lm end]end.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&mid' &_&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct L as(B&Gap&Floor&Entries);set(fr:=Ycup limit(memory s)).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdYc F en mid' bo limit fr rv(fun _ x=>x)M
(conj B(conj Floor(fun a _=>eq_refl)))Run)as(Bf&H&Cells)end.
split;[exact Bf|split;[exact Gap|split;[exact H|]]];intros j x In;destruct(Entries j x In)as(Small&Dom&Slot).
split;[exact Small|split;[change(memaddrs mid' (bo+n2w j)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj in*;change(memory mid' (bo+n2w j)%w=panSem.Word x);rewrite Cells;[exact Slot|].
destruct Floor as(h&_&Fits&_);rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Local Ltac different_offsets:=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/_|- _=>destruct K|K:False|- _=>contradiction|K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem YfEk {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start YkH b ->
exists pub bo tx rc req n,reached QG.entry_call start YtC pub/\
Ya pub(strlit "ntx")n/\Ya b(strlit "ntx")n/\
w2n bo+88<=w2n tx/\w2n tx+w2n(YGs n)<=w2n rc/\w2n rc+w2n(YGs n)<=w2n req/\
Yn9 b bo(w2n req+128)[(56,req);(32,rc);(24,tx)].
Proof.
intros M B Sites At;destruct array_to_beacon_checked as(Route&Scan).
destruct(YeF _ _ _ _ start b Route(proj1 M)At)as(pub&Pub&Trace).
pose proof(path_mapped _ _ _ _ M Pub)as Mp.
pose proof(Ytx _ _ _ _ _ pub b Route Scan(proj1 Mp)Trace)as Trail.
destruct(YgW _ M B(YgY _(proj1 M)Sites))as(Prior&Saved).
destruct(YdYH start pub 0 M B Prior Saved Pub(N.le_0_l _))
as(bo&tx&n&hp&Ntx&Bo&Dom&Slot&Gap&Size&H&Cap&_).
assert(Fields:Yn9 pub bo(w2n hp)[(24,tx)]).
{ split;[exact Bo|split;[lia|split;[exists hp;split;[exact H|lia]|]]].
intros j x[Eq|[]];injection Eq as<- <-;split;[lia|exact(conj Dom Slot)]. }
assert(Args:extra.OPT_MMAP(eval pub)[Ycqd]=Some[ValWord(YGs n)]).
{ cbn[Ycqd extra.OPT_MMAP eval Qc5.loc];rewrite Ntx;change(Some[ValWord((n*n2w 16)+(n2w 16+n2w 0))%w]=Some[ValWord(YGs n)]);unfold YGs;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YfEi(strlit "rcs")[Ycqd]Y2k pub b bo(w2n hp)_ 32(YGs n)
Mp Fields Args ltac:(lia)ltac:(different_offsets)eq_refl Trail)as(v&rc&RcLow&Mv&Fv&Pv).
destruct(YfEh(strlit "logs")_ YcxO v b bo _ _ 40 Mv Fv ltac:(lia)ltac:(different_offsets)eq_refl Pv)as(w&Mw&Fw&Pw).
destruct(YfEi(strlit "reqs")req_args YcxQ w b bo _ _ 56(n2w 128)
Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z&req&ReqLow&Mz&Fz&Pz).
set(next:=Seq(Store(Yfn(strlit "bo")80)(Var Local(strlit "ntx")))Ywl).
destruct(YfEh(strlit "rls")_ next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y&My&Fy&Py).
assert(Final:Yn9 b bo(w2n req+128)[(56,req);(32,rc);(24,tx)]).
{ unfold next in Py;inversion Py;subst;try discriminate.
match goal with W:evaluate(Store _ _,_)=(None,?mid) |- _=>
apply(YfEj mid b bo _ _(YQ _ y mid None W My));
[apply(YcxK y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W)|assumption]end. }
assert(Name:Ya b(strlit "ntx")n).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "ntx")pub b Route eq_refl(proj1 Mp)Trace);exact Ntx. }
exists pub,bo,tx,rc,req,n;split;[exact Pub|split;[exact Ntx|split;[exact Name|split;[exact Gap|split;[lia|exact(conj ReqLow Final)]]]]].
Qed.
End QbAj.

Module QbAk.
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
Import QT QN QJ QF7 Qb0 QaE Qat Qag Qgx Qax Qab QQ Qav Qcz Qai QcG QbV QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qmo Qpl QYb QaXD Qde Qcn QmY QR5 QaN QxN QaY Qea Qbr Qdi Qpp.
Definition YfEl:=spine_route YlG Yi8.
Example publication_loop_checked:unique_route YfEl YlG Yi8(Seq Yek Yfp).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example publication_after_block_record:
forallb(cut_entry YhT ProofBatch0061.QR5.pending_publication Yu5)(functions guestAst)=true/\
Ye7 YhT ProofBatch0061.QR5.pending_publication Yu5 QG.entry_call=true/\
Ye7 YhT ProofBatch0061.QR5.pending_publication Yu5 Yi8=false/\
forallb(YaG ProofBatch0061.QR5.pending_publication QcG.writer_family)(functions guestAst)=true/\
excludes_site ProofBatch0061.QR5.pending_publication QcG.writer_family Ytp=true/\
forallb(YaG ProofBatch0061.QR5.pending_publication YN9)(functions guestAst)=true/\excludes_site ProofBatch0061.QR5.pending_publication YN9 YpW=true/\
ProofBatch0061.QR5.pending_publication Yas=false/\ProofBatch0061.QR5.pending_publication(Seq YpW Yr4)=false/\ProofBatch0061.QR5.pending_publication Yi8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qad Qae QbC.
Theorem YfEm {F}(start initial:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->YgD start ->reached QG.entry_call start(Seq Yek Yfp)initial ->
exists rows bo top,reached QG.entry_call start Yi8 rows/\reached Yi8 rows(Seq Yek Yfp)initial/\
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\Yo rows top/\w2n bo+88<=w2n top<=w2n Yz.
Proof.
intros M B Sites I.
destruct(YeF _ _ _ _ start initial publication_loop_checked(proj1 M)I)as(rows&R&Path).
destruct(YgW start M B(YgY _(proj1 M)Sites))as[Pr Sv].
destruct(YdK7 ProofBatch0061.QR5.pending_publication Yi8 start rows 0 publication_after_block_record M B Pr Sv R(N.le_0_l _))
as(bo&top&Name&Hp&Range).
exists rows,bo,top;split;[exact R|split;[exact(YdO _ _ _ _ _ Path)|exact(conj Name(conj Hp Range))]].
Qed.
End QbAk.

Module QbAl.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qch QbC Qfg Qav Qah QhJ Qb0 QeD Qgt QbV QhW Qb5 QhO Qg9 QhX QhM QeQ Qfr QhK Qac Qaz Qas Qca QeR Qes Qf3 QaC QFL.

Import Qbs Qfe Qcr Qfx QaI Qbb Qey Qd2 Qar Qdw Qdq Qev Qde Qcn Qai QUT Qoh Qaq Qa5 Qd6 Qhk Qhc QhS QhU Qah2 Qah5 QaXx QbD QIU QqU QOG QmY QLU QZ QaO QaS QDh Qam Qaf QaN Qak QaY Qbx Qea Qbr Qaw Qad Qbf QbAj QbAk QR5 QSL QyP QJU QJb QRd QaK QaH.
Local Abbreviation way:=QbAj.way.
Local Example published_rows_unique:
forallb(YaG ProofBatch0061.QR5.pending_publication YXK)(functions guestAst)=true/\
YeZ(fun p=>negb(separated ProofBatch0061.QR5.pending_publication YXK p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Local Example rows_to_beacon_checked:let route:=spine_route YIh Yi8 in
unique_route route YIh Yi8 YkH/\spine_check route YIh YIh Yi8=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Local Lemma YfEn {F} key q(s b:state 64 F)bo limit fields off:
mapped s ->Yn9 s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
YIh(YcxM key off q)=false ->
way b(DecCall key One(strlit "lst_new")YdXM(YcxM key off q))s ->
exists next l,limit<=w2n l/\w2n l+24<=w2n(Yab l(n2w 24)) /\mapped next/\Yn9 next bo(w2n(Yab l(n2w 24))+128)((off,l)::fields) /\way b q next.
Proof.
intros M Live Small Apart No Path.
destruct(YfEe BlockList key YdXM _ s b bo limit fields M Live Path)as(pc&ls&rt&l&z&Ent&Run&Mb&Kept&After).
destruct(YdXS s pc ls rt(proj1 M)Ent)as(-> &Eq);rewrite Eq in Run.
destruct Live as(_&_& (h&Ptr&Low&Cap) &_).
destruct(YdKx(YdXR s)z h _(proj1 M)Ptr Cap Run)as(esz&n&Width&Count&Stop&Bound&Same&Header&_);injection Same as<-.
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Width;injection Width as<-.
change(Some(ValWord(n2w 16:word 64))=Some(ValWord n))in Count;injection Count as<-.
destruct Kept as(Name&Gap&Old&Slots).
assert(Later:Yn9(set_var key(ValWord l)(set_locals(locals s)z))bo(w2n(Yab l(n2w 24))+128)fields).
{ split;[exact Name|split;[lia|split;[eexists;split;[exact Stop|exact Bound]|exact Slots]]]. }
destruct(YfEf q _ b bo _ fields key off l Mb Later(YaS _ _ _)Small Apart No After)as(next&Mn&Fn&Way).
exists next,l;split;[exact Low|split;[exact(proj1 Header)|auto]].
Qed.
Local Ltac different_offsets:=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/_|- _=>destruct K|K:False|- _=>contradiction|K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem YfEo {F}(start rows b:state 64 F)bo top:
mapped start ->reached QG.entry_call start Yi8 rows ->Yo rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yz ->
reached QG.entry_call start YkH b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs/\w2n logs+24<=w2n(Yab logs(n2w 24)) /\w2n(Yab logs(n2w 24))+128<=w2n rls/\YaJ(w2n(Yab rls(n2w 24))+128)(globals b) /\Yan b bo 40 logs/\Yan b bo 72 rls.
Proof.
intros M Rows Hp Name Range First.
destruct rows_to_beacon_checked as(Route&Scan).
destruct(YeF _ _ _ _ start b Route(proj1 M)First)as(other&Other&Path).
destruct published_rows_unique as(Closed&Static).
assert(other=rows)by(exact(Ydb5 _ _ Closed QG.entry_call start Yi8 other rows(proj1 M)Static eq_refl Other Rows));subst other.
pose proof(path_mapped _ _ _ _ M Rows)as Mr.
pose proof(Ytx _ _ _ _ _ rows b Route Scan(proj1 Mr)Path)as Way.
destruct(YxO YIh YkH b rows(Store(Yfn(strlit "bo")32)(Var Local(strlit "rcs")))Y2k eq_refl Way)as(first&Wrote&Rest).
pose proof(proj2(Ybj _ _ _ _ Wrote))as G.
assert(Fields:Yn9 first bo(w2n top)[])by(split;[now rewrite G|split;[lia|split;[exists top;split;[unfold Yo;rewrite G;exact Hp|lia]|intros j x[]]]]).
destruct(YfEn(strlit "logs")YcxO first b bo _[]40(YQ _ rows first None Wrote Mr)Fields ltac:(lia)ltac:(different_offsets)eq_refl Rest)as(w&logs&Low&LogHeader&Mw&Fw&Pw).
destruct(QbAj.YfEi(strlit "reqs")req_args YcxQ w b bo _ _ 56(n2w 128)Mw Fw eq_refl ltac:(lia)ltac:(different_offsets)eq_refl Pw)as(z&req&Req&Mz&Fz&Pz).
set(next:=Seq(Store(Yfn(strlit "bo")80)(Var Local(strlit "ntx")))Ywl).
destruct(YfEn(strlit "rls")next z b bo _ _ 72 Mz Fz ltac:(lia)ltac:(different_offsets)eq_refl Pz)as(y&rls&High&StableHeader&My&Fy&Py).
assert(Final:Yn9 b bo(w2n(Yab rls(n2w 24))+128)[(72,rls);(56,req);(40,logs)]).
{ destruct(YxO YIh YkH b y(Store(Yfn(strlit "bo")80)(Var Local(strlit "ntx")))Ywl eq_refl Py)as(mid&W&PathEnd).
apply(QbAj.YfEj mid b bo _ _(YQ _ y mid None W My)).
- apply(YcxK y mid bo _ _ 80 _ My Fy ltac:(lia)ltac:(different_offsets)W).
- exact PathEnd. }
destruct Final as(Owner&_&Credit&Slots).
exists logs,rls;split;[exact Owner|];split;[exact Low|split;[exact LogHeader|split;[lia|split;[exact Credit|split;[exact(proj2(Slots 40 logs ltac:(cbn;auto)))|exact(proj2(Slots 72 rls ltac:(cbn;auto)))]]]]].
Qed.
Theorem YfEp {F}(start rows b:state 64 F)bo top:
mapped start ->reached QG.entry_call start Yi8 rows ->Yo rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yz ->
reached QG.entry_call start YkH b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs/\w2n top<=w2n rls/\Yan b bo 40 logs/\Yan b bo 72 rls.
Proof.
intros M Rows Hp Name R First.
destruct(YfEo start rows b bo top M Rows Hp Name R First)
as(logs&rls&B&L&H&Order&Credit&LS&RS).
exists logs,rls;split;[exact B|split;[exact L|split;[lia|exact(conj LS RS)]]].
Qed.
End QbAl.

Module QbAm.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Import words.
Import QcU Qeq QcG Qbv QbV Qbk QaT Qgx Qcz Qai Qky QjW QaXF Qav Qae QQ Qdx QcY Qa7 Qax Qao QaV Qab Qbx QaM Qbl Qiq QfM QyP Qf0 Qaw QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QSL QmY QDh QcS QaG QY Qak QaP QaD Qah Qbf QIU QaXx QaS QaO Qaa QaB Qdd QZ QaK.
Local Opaque guestAst Yi Ybf.
Import Qah4 Qdi QaY Qbx QmY QaXE Qah3 QcS.
Definition YfEq:prog 64:=Store(Yfn(strlit "bo")80)(Var Local(strlit "ntx")).
Definition YfEr:=Seq YfEq YdYO.
Definition YfEs(p:prog 64):=match p with
|Seq(Store(Op asm.Add[Var Global k;Const off])(Var Local n))_=>bool_decide(k=strlit "bo") &&bool_decide(off=n2w 80) &&bool_decide(n=strlit "ntx")
|_=>false end.
Definition YfEt:=spine_route YfEs YtC.
Example block_count_binding:
unique_route YfEt YfEs YtC YfEr/\
slot_route(strlit "ntx")YfEt YtC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfEu {F}(start s:state 64 F):
mapped start ->reached QG.entry_call start YfEr s ->
exists n,Ya s(strlit "ntx")n.
Proof.
intros M R;destruct block_count_binding as(Route&Slot).
destruct(YeF _ _ _ _ start s Route(proj1 M)R)as(pub&P&Path).
pose proof(YP _ _(proj1 M)_ _ P)as C.
pose proof(Yl6 _ _ _ _ _ _ _ Route Slot C Path)as Loc.
cbn[YfEt spine_route YtC]in Path;destruct Path as(q&a& [= <-] &Edge&_).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[Ycqd]Yi8)pub Yi8 a)in Edge;
inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
destruct H as(vs&A&_);destruct(Ycqg _ _ A)as(n&Ntx&_);exists n;unfold Ya;rewrite Loc;exact Ntx end.
Qed.
End QbAm.

Module QbAn.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Import words.
Import QcU Qeq QcG Qbv QbV Qbk QaT Qgx Qcz Qai Qky QjW QaXF Qav Qae QQ Qdx QcY Qa7 Qax Qao QaV Qab Qbx QaM Qbl Qiq QfM QyP Qf0 Qaw QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QSL QmY QDh QcS QaG QY Qak QaP QaD Qah Qbf QIU QaXx QaS QaO Qaa QaB Qdd QZ QaK.
Local Opaque guestAst Yi Ybf.
Import Qah4 QqU QbAm Qah3 Qdn Qag Qay QaD Qll QbD.
Definition YfEv receipt p:=forall F(start s en:state 64 F)bo low frame,
mapped start ->reached QG.entry_call start p s ->reached p s Ybf en ->Y9t s bo low frame ->
(forall x,cells frame x ->w2n x+8<=low) ->
(forall off,YdYI receipt<off<=80 ->~cells frame(bo+n2w off)%w) ->
exists t,reached QG.entry_call start YdYO t/\reached YdYO t Ybf en/\Y9t t bo low frame.
Lemma YfEw {F}(s t:state 64 F)bo low frame off e value:
Y9t s bo low frame ->~cells frame(bo+n2w off)%w ->eval s e=Some(ValWord value) ->
evaluate(Store(Yfn(strlit "bo")off)e,s)=(None,t) ->Y9t t bo low frame.
Proof.
intros(Bo&Floor&Held)Away V Run;destruct(YbH _ _ _ _ _ _(Ydx _ _ _ _ Bo)V Run)as(_&_&Keep).
pose proof(proj2(Ybj _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]];apply(holds_local frame(memory s)(memory t));[|exact Held].
intros x X;apply Keep;intro Eq;subst x;contradiction.
Qed.
Lemma YfEx {F}(s en:state 64 F)a e q:
code s=Yi ->reached(Seq(Store a e)q)s Ybf en ->
exists t,evaluate(Store a e,s)=(None,t) /\child_run(Seq(Store a e)q)s q t/\reached q t Ybf en.
Proof.
intros C Path;destruct block_output_dominates_messages as(_&_&_&_&Ex&_&Mark).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
- pose proof(YaT _ _ Ex _ _ _ _ C(eq_refl:excludes_site Y1l QcG.writer_family(Store a e)=true)Tail);congruence.
- eauto.
Qed.
Lemma YfEy receipt:YfEv receipt YfEr.
Proof.
intros F start s en bo low frame M Root Path Ready Owned Away.
destruct(YfEu start s M Root)as(n&Ntx).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
destruct(YfEx s en _ _ _ C Path)as(t&Write&Edge&Tail).
exists t;split;[eapply reached_child;eassumption|split;[exact Tail|]].
apply(YfEw s t bo low frame 80(Var Local(strlit "ntx"))n Ready);[apply Away;destruct receipt;cbn;lia|exact Ntx|exact Write].
Qed.
Definition YfEz key off q:prog 64:=Seq(Store(Yfn(strlit "bo")off)(Var Local key))q.
Lemma YfF0 receipt k key args off q:YdXP(YN8 k)=true ->YdYI receipt<off<=80 ->
YfEv receipt q ->YfEv receipt(DecCall key One(YN8 k)args(YfEz key off q)).
Proof.
intros A O Next F start s en bo low frame M Root Path(Bo&Floor&Held)Owned Away.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(block_list_cuts false)as(_&_&_&_&Ex&_).
destruct block_output_dominates_messages as(_&_&_&_&_&_&Mark).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&st&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq _ _ Ex _ _ _ _ _ _(proj1 Ms)H A)as No end.
pose proof(YaT _ _ Ex _ _ _ _(Yfb _ _ _ _(proj1 Ms)Edge)No Tail);congruence.
- match goal with H:shape_of ?v=One|-_=>destruct(Ye9 v H)as[w ->]end.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st0)=(Some(panSem.Return _),_)|-_=>
destruct(Ycuo k _ _ _ _ _ _ _ low frame Ms H Floor Owned Held W)as(Floor' &Post);
pose proof(Yz8 _ _(proj1 block_output_name_checked)_ _ _ _ _ _(proj1 Ms)H ltac:(destruct k;reflexivity))as Ok;
pose proof(Yap _ _(proj1 block_output_name_checked)(pr,st0)(proj1 Ms)Ok _ _ W)as G end.
lazymatch type of Tail with reached _ ?c _ _=>set(caller:=c)in*end.
assert(Croot:reached QG.entry_call start(YfEz key off q)caller)by(eapply reached_child;[exact Root|exact Edge]).
assert(Ready:Y9t caller bo low frame)by(split;[unfold caller;cbn[set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Post)]).
destruct(YfEx caller en _ _ _(YP _ _(proj1 M)_ _ Croot)Tail)as(t&Write&Put&Rest).
apply(Next F start t en bo low frame M(reached_child _ _ _ _ _ _ Croot Put)Rest
(YfEw caller t bo low frame off(Var Local key)w Ready(Away off O)(YaS _ _ _)Write)Owned Away).
Qed.
Theorem YfF1:forall receipt,YfEv receipt(YdYM receipt).
Proof.
intros[];first[apply YfEy|apply(YfF0 false BlockAllocate(strlit "reqs")_ 56);[reflexivity|cbn;lia|]];
first[apply YfEy|apply(YfF0 false BlockList(strlit "rls")_ 72);[reflexivity|cbn;lia|apply YfEy]].
Qed.
End QbAn.

Module QbAo.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Import words.
Import QcU Qeq QcG Qbv QbV Qbk QaT Qgx Qcz Qai Qky QjW QaXF Qav Qae QQ Qdx QcY Qa7 Qax Qao QaV Qab Qbx QaM Qbl Qiq QfM QyP Qf0 Qaw QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QSL QmY QDh QcS QaG QY Qak QaP QaD Qah Qbf QIU QaXx QaS QaO Qaa QaB Qdd QZ QaK.
Local Opaque guestAst Yi Ybf.
Import Qah4 QqU QbAm Qah3 Qdn Qag Qay QaD Qll QbAn.
Definition YfF2(l data:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=(l+n2w 0)%w \/a=(l+n2w 8)%w \/a=(l+n2w 16)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data/\m(l+n2w 8)%w=panSem.Word(n2w 0) /\m(l+n2w 16)%w=panSem.Word(n2w 16)|}.
intros m m' Same(D&N&C);repeat split;rewrite Same;auto.
Defined.
Definition YfF3 receipt(bo l data:word 64):=YbBn
(YiB(bo+n2w(YdYI receipt))%w(panSem.Word l))(YfF2 l data).
Lemma YfF4 receipt(bo l data:word 64):
w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+128<=w2n Yz ->
(forall x,cells(YfF3 receipt bo l data)x ->w2n x+8<=w2n data+128) /\
(forall off,YdYI receipt<off<=80 ->~cells(YfF3 receipt bo l data)(bo+n2w off)%w) /\
Yij(cells(YiB(bo+n2w(YdYI receipt))%w(panSem.Word l)))(cells(YfF2 l data)).
Proof.
intros Bo Header Fit;change(w2n data+128<=2952790016)in Fit.
assert(Off:YdYI receipt<=72)by(destruct receipt;cbn;lia).
split;[|split].
- intros x[->|[->|[->| ->]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off O[E|[E|[E|E]]];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x -> [E|[E|E]];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YfF5 {F} receipt(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybf en ->lower<=clock en ->
exists t bo l data hp,reached QG.entry_call start YkH t/\reached YkH t Ybf en/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yj t bo(YdYI receipt)=panSem.Word l/\
Yfa t l data 0 16/\YaJ(w2n data+128)(globals t) /\
w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yz/\Yo en hp/\data=Yab l(n2w 24).
Proof.
intros M B P S Enter Time.
destruct(YdYN receipt start en lower M B P S Enter Time)
as(q&u&bo&l&data&hp& -> &Root&Path&Name&Floor&Ptr&Words&Bo&Header&Room&Heap&Canonical).
destruct(YfF4 receipt bo l data Bo Header ltac:(lia))as(Owned&Away&Sep).
set(frame:=YfF3 receipt bo l data)in*.
assert(Ready:Y9t u bo(w2n data+128)frame)by(exact(conj Name(conj Floor(conj Sep(conj Ptr Words))))).
destruct(YfF1 receipt F start u en bo _ frame M Root Path Ready Owned Away)as(builder&At&To&Init).
destruct(YdYd start builder en bo _ frame Owned M At To Init)
as(t&Seen&Rest&Global&Limit&_&Field&HeaderWords).
exists t,bo,l,data,hp;exact(conj Seen(conj Rest(conj Global(conj Field(conj HeaderWords(conj Limit(conj Bo(conj Header(conj Room(conj Heap Canonical)))))))))).
Qed.
Theorem YfF6 {F} receipt(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybf en ->lower<=clock en ->
exists t bo l data hp,reached QG.entry_call start YkH t/\reached YkH t Ybf en/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\Yj t bo(YdYI receipt)=panSem.Word l/\
Yfa t l data 0 16/\YaJ(w2n data+128)(globals t) /\
w2n bo+88<=w2n l/\w2n l+24<=w2n data/\w2n data+128<=w2n hp<=w2n Yz/\Yo en hp.
Proof.
intros M B P S At Time.
destruct(YfF5 receipt start en lower M B P S At Time)as(t&bo&l&data&hp&H).
exists t,bo,l,data,hp;tauto.
Qed.
End QbAo.

Module QXA.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP.


Definition YfF7 {F}(s:state 64 F)(top l:word 64):=exists data n cap,
Yfa s l data n cap/\0<cap/\n<=cap/\w2n top<=w2n l/\
w2n l+24<=w2n data/\w2n data+8*cap<=w2n Yz.
Lemma YfF8 {F}(s:state 64 F)top l:YfF7 s top l ->YfEZ s top l.
Proof. intros(data&n&cap&W&P&Size&Old&H&B);exists data,n,cap;split;[exact W|repeat split;lia]. Qed.


Theorem YfF9 {F}(s z t:state 64 F)top l hp key e value rv:
mapped s ->Yo s hp ->w2n l+24<=w2n hp<=w2n Yz ->YfF7 s top l ->
evaluate(Yh guestFn_lst_push,YLy s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
YfF7 t top l.
Proof.
intros M H(Low&Limit)(data&n&cap&Words&Pos&Size&Floor&Head&Top)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yz)with 2952790016 in Top;change(dimword 64)with 18446744073709551616;lia).
destruct(YdWF s z l data hp n cap rv M H Limit Fit Size Words Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
assert(Layout:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n Yz).
{ unfold base,capacity;destruct(n<?cap)eqn:Guard;
[apply N.ltb_lt in Guard|apply N.ltb_ge in Guard;specialize(Span eq_refl)];repeat split;lia. }
destruct Layout as(P&N&Header&Bound);intros writer Val Write.
set(slot:=(base+n2w n*n2w 8)%w)in*.
assert(Slot:Ya writer key slot)by(apply YaS).
destruct(YbH writer t(Var Local key)e slot value Slot Val Write)as(_&_&Other).
assert(Index:w2n slot=w2n base+n*8)by(unfold slot;rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yz);lia);reflexivity).
exists base,(n+1),capacity;split;[|repeat split;assumption].
destruct New as(B&Len&K);unfold Yfa,Yj in*.
split;[|split];rewrite Other;try assumption.
all:intro E;apply(f_equal w2n)in E;rewrite Index,Yq in E by(pose proof(w2n_lt Yz);lia);lia.
Qed.
End QXA.

Module QXg.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qch QbC Qfg Qav Qah QhJ Qb0 QeD Qgt QbV QhW Qb5 QhO Qg9 QhX QhM QeQ Qfr QhK Qac Qaz Qas Qca QeR Qes Qf3 QaC QFL.

Import Qbs Qfe Qcr Qfx QaI Qbb Qey Qd2 Qar Qdw Qdq Qev Qde Qcn Qai QUT Qoh Qaq Qa5 Qd6 Qhk Qhc QhS QhU Qah2 Qah5 QaXx QbD QIU QqU QOG QmY QLU QZ QaO QaS QDh Qam Qaf QaN Qak QaY Qbx Qea Qbr Qaw Qad Qbf QbAj QbAk QR5 QSL QyP QJU QJb QRd QaK QaH QbAl QbAo Qlr QXA Qah3 QQf.
Definition YfFA {F}(stable:bool)(s:state 64 F)bo top:=exists l,
Yan s bo(YQE stable)l/\YaJ(w2n l+24)(globals s) /\YfF7 s top l.
Theorem YfFB {F}(start rows b wrapper:state 64 F)bo top:
mapped start ->base_addr start=n2w sourceBase ->YgD start ->
reached QG.entry_call start Yi8 rows ->Yo rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n Yz ->
reached QG.entry_call start YkH b ->reached QG.entry_call start Ybf wrapper ->
forall stable,YfFA stable b bo top.
Proof.
intros M B Sites Rows Hp Name Range First W stable.
destruct(YfEp start rows b bo top M Rows Hp Name Range First)
as(logs&rls&Owner&L&R&LS&RS).
destruct(YgW start M B(YgY _(proj1 M)Sites))as[Pr Sv].
destruct(YfF6 stable start wrapper 0 M B Pr Sv W(N.le_0_l _))
as(first&block&l&data&limit&Fst&_&G&Ptr&Words&Credit&Old&Head&Room&_).
assert(first=b)by(exact(YfG start first b(proj1 M)Fst First));subst first.
rewrite Owner in G;injection G as<-.
assert(Order:w2n top<=w2n l/\Yan b bo(YQE stable)l).
{ destruct stable;cbn[YQE YdYI]in*.
- rewrite(proj2 RS)in Ptr;injection Ptr as<-;auto.
- rewrite(proj2 LS)in Ptr;injection Ptr as<-;auto. }
exists l;split;[exact(proj2 Order)|split].
- destruct Credit as(h&H&Rng);exists h;split;[exact H|lia].
- exists data,0,16;split;[exact Words|];repeat split;lia.
Qed.
End QXg.

Module QYr.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh.
Theorem YfFC {F}stable(s z t:state 64 F)bo top pc ls rt rv value:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YfFA stable s bo top ->
QJ.entry_call s(strlit "lst_push")(YZO stable)pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(YHR stable)rv(set_locals(locals s)z)in
eval writer(Y5O stable)=Some(ValWord value) ->evaluate(YdVV stable,writer)=(None,t) ->
YfFA stable t bo top.
Proof.
intros M Bound Bo(l& (Dom&Ptr) & (hp&Heap&Low&Limit) &Live)Call Run writer Val Write.
destruct(YdVd stable s pc ls rt(proj1 M)Call)as(actual&Operand& -> &E);rewrite E in Run.
pose proof(YKW s _ _ _(Ydx s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Yba(strlit "bo")(YQE stable))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
pose proof(YfF9 s z t top l hp _ _ value rv M Heap(conj Low Limit)Live Run Val Write)as New.
destruct Live as(data&n&cap& (Base&Count&Capacity) &Pos&Size&Header&Head&End).
assert(Fit:16*cap<dimword 64)by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia).
set(cell:=(bo+n2w(YQE stable))%w).
assert(Small:YQE stable+8<=88)by(destruct stable;cbn;lia).
assert(Old:w2n cell+8<=w2n top)by(unfold cell;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Protected:YcMm s l(fun a=>a=cell)).
{ apply(YdWE s l data hp n cap _ M Heap Limit Fit Size Base Count Capacity).
- intros Spare a -> [Eq|Eq];apply(f_equal w2n)in Eq.
+rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yq in Eq by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a -> [(off&In&Eq)|(High&_)];[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot& -> &Other).
destruct(Other cell eq_refl)as(Away&Before).
destruct(YbH writer t(Var Local(YHR stable))(Y5O stable)slot value(YaS _ _ _)Val Write)as(_&_&Kept).
destruct(YeB0(YLy s l)z l hp n cap 8 _ M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Count Capacity Run)as(Hend&Gain).
exists l;split;[split|split].
- rewrite(proj1(evaluate_invariants _ _ _ _ Write));change(memaddrs z cell);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom.
- change(memory t cell=panSem.Word l);rewrite(Kept cell Away);change(memory z cell=panSem.Word l);rewrite Before;exact Ptr.
- destruct(Ybj _ _ _ _ Write)as(_&G);rewrite G;change(YaJ(w2n l+24)(globals z));eexists;split;[exact Hend|lia].
- exact New.
Qed.
End QYr.

Module QOT.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL.
Definition YvC:prog 64:=DecCall(YHR false)One(strlit "lst_push")(YZO false)
(Seq(YdVV false)YdLE).
Definition Ysw:=While(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))YvC.



Theorem YfFD {F}(s t:state 64 F)bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YfFA false s bo top ->evaluate(YvC,s)=(None,t) ->
YfFA false t bo top.
Proof.
intros M Bound Bo Live Run.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(YZO false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtD _ _ _ _ Store)as(v&Val).
destruct(Yg0 _ _ _ Val)as[w ->].
pose proof(YfFC false s z mid bo top pc ls rt rv w M Bound Bo Live Enter Call Val Store)as After.
destruct(YcX _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End QOT.

Module QYP.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD.
Theorem YfFE {F}(s t:state 64 F)bo l(P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yan s bo 40 l ->YBP s l P ->evaluate(YvC,s)=(None,t) ->
YBP t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(YZO false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHU _ _ _ _ _ _ _ Run)]]. }
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&Step).
destruct(YtD _ _ _ _ Store)as(v&Val).
destruct(Yg0 _ _ _ Val)as[w ->].
destruct(YdVd false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YKW s _ _ _(Ydx s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Yba(strlit "bo")(YQE false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YfAD s z mid l P(YHR false)(Y5O false)rv w M Live Call Val Store)as After.
destruct(YcX _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
Theorem YfFF {F}(s t:state 64 F)bo l(P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
Yan s bo 40 l ->YBP s l P ->evaluate(Ysw,s)=(None,t) ->
YBP t l P/\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
Yan u bo 40 l/\YBP u l P/\forall a,P a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
refine(Ybn0 I _ YvC eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Bu&S&V&Old)E;destruct(YfFE u z bo l P Mu Bu S V E)as(New&Kept).
split;[exact(YQ _ _ _ _ E Mu)|split].
+rewrite(Yap _ _(proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")Ynq YvC=true)_ _ E);exact Bu.
+split;[split|split].
*rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
*unfold Yj;rewrite Kept by exact Cell;exact(proj2 S).
*exact New.
*intros a A;rewrite Kept by exact A;exact(Old a A).
Qed.
End QYP.

Module Q1f.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD QYP.
Definition YfFG(bo stable:word 64):footprint:=fun a=>
a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/exists off,List.In off[0;8;16] /\a=(stable+n2w off)%w.
Definition YfFH {F}(s:state 64 F)bo top:=exists raw stable,
Yan s bo 40 raw/\Yan s bo 72 stable/\YfF7 s top stable/\
YBP s raw(YfFG bo stable).
Theorem YfFI {F}(s t:state 64 F)bo top:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YfFH s bo top ->
evaluate(Ysw,s)=(None,t) ->YfFH t bo top/\YfFA true t bo top.
Proof.
intros M Bo(raw&stable&L&R&Live&Sep)Run.
set(P:=YfFG bo stable)in*.
assert(A:P(bo+n2w 40)%w)by(left;reflexivity).
assert(B:P(bo+n2w 72)%w)by(right;left;reflexivity).
assert(H:forall off,List.In off[0;8;16] ->P(stable+n2w off)%w)by(intros off Mem;right;right;exists off;auto).
destruct(YfFF s t bo raw P M Bo A L Sep Run)as(New&Kept).
assert(L':Yan t bo 40 raw)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 L)|unfold Yj;rewrite(Kept _ A);exact(proj2 L)]).
assert(R':Yan t bo 72 stable)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 R)|unfold Yj;rewrite(Kept _ B);exact(proj2 R)]).
destruct Live as(data&n&cap& (Base&Count&Capacity) &Pos&Size&Old&Head&End).
assert(After:YfF7 t top stable).
{ exists data,n,cap;split;[|repeat split;assumption].
unfold Yfa,Yj;split;[|split];rewrite Kept by(apply H;cbn;auto);assumption. }
split;[exists raw,stable;exact(conj L'(conj R'(conj After New)))|].
exists stable;split;[exact R'|split;[|exact After]].
destruct New as(hp&buf&k&c&Heap&Words&Positive&Fits&Header& (Space&Limit) &Safe).
exists hp;split;[exact Heap|].
destruct(Safe _(H 16 ltac:(cbn;auto)))as(Last&_).
rewrite Yq in Last by(pose proof(w2n_lt data);lia);lia.
Qed.
End Q1f.

Module Q1Q.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD QYP Q1f.
Lemma YfFJ {F}(s t:state 64 F)l P hp:
YBP s l P ->Yo s hp ->YaJ(w2n hp)(globals t) ->
(forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
YBP t l P.
Proof.
intros(old&data&n&cap&H& (B&N&C) &Pos&Size&Head&End&Sep)Heap
(last&Hp&Gain&Limit)Keep.
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as<-.
exists last,data,n,cap;split;[exact Hp|split].
- unfold Yfa,Yj;split;[|split];rewrite Keep by(cbn;auto);assumption.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&Disj);split;[lia|exact Disj].
Qed.
End Q1Q.

Module QZp.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax Qbx.
Definition YPA(p:prog 64):=match p with
|DecCall k _ f[panLang.Load One(Op asm.Add[Var Global name;Const off]);Const _]_=>
bool_decide(k=strlit "slot") &&bool_decide(f=strlit "lst_push") &&
bool_decide(name=strlit "bo") &&bool_decide(off=n2w 40)
|_=>false end.
Definition YfFK:=match Ytj with
|Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Example raw_push_closed:
forallb(YaG YPA outside_transaction)(functions guestAst)=true/\
excludes_site YPA outside_transaction YfFK=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YfFL {F}(s u:state 64 F)q:
code s=Yi ->reached YvC s q u ->YPA q=true ->u=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YPA outside_transaction child=true).
{ pose proof(YaT _ _(proj1 raw_push_closed)child v q u(Yfb _ _ _ _ C E)Off Next);congruence. }
unfold YvC in E;inversion E;subst;[eapply Yeq;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem YfFM {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YfFA false s bo top ->reached Ysw s q u ->YPA q=true ->
YfFA false u bo top.
Proof.
intros M Bound Bo Live At Mark;remember(clock s)as fuel;revert s M Bo Live At Heqfuel.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s M Bo Live At ->.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Ysw in E;inversion E;subst.
- rewrite(YfFL(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+match goal with Run:evaluate(YvC,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
refine(IH(clock z)ltac:(lia)z(YQ _ _ _ _ Run M)_(YfFD(dec_clock s)z bo top M Bound Bo Live Run)Next eq_refl);
rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Ynq YvC=true)_ _ Run);exact Bo end.
+exfalso;match goal with H:evaluate(YvC,_)=(Some panSem.Continue,_) |- _=>exact(YfQ YvC eq_refl _ _ _ H)end.
Qed.
Definition YfFN:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq YdVE(Seq Ysw YfFK))).
Local Example raw_prefix_shape:Ytj=YfFN. Proof. reflexivity. Qed.
Local Opaque YfFK.
Theorem YfFO {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
YfFA false s bo top ->reached Ytj s q u ->YPA q=true ->
YfFA false u bo top.
Proof.
intros M Bound Bo Live At Mark;rewrite raw_prefix_shape in At.
unfold YfFN in At.
do 2(destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(p&st&E&Next)];[subst q;discriminate Mark|];
inversion E;subst;clear E At;rename Next into At).
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(p&st&E&Next)];[subst q;discriminate Mark|];inversion E;subst.
- exfalso;lazymatch type of Next with reached _ ?x _ _=>pose proof(YaT _ _(proj1 raw_push_closed)YdVE x q u(proj1 M)eq_refl Next);congruence end.
- lazymatch goal with W:evaluate(YdVE,_)=(None,_) |- _=>destruct(YcX _ _ _ _ W)as(newval&_&Eq);subst end.
destruct(Ya2 _ _ _ _ Next)as[(Eq&_)|(p&st&Edge&More)];[subst q;discriminate Mark|];inversion Edge;subst.
+lazymatch type of More with reached _ ?x _ _=>exact(YfFM x u q bo top M Bound Bo Live More Mark)end.
+exfalso;lazymatch type of Edge with child_run ?p ?x _ ?z=>pose proof(YaT _ _(proj1 raw_push_closed)YfFK z q u(Yfb p x _ z(proj1 M)Edge) (proj2 raw_push_closed)More);congruence end.
Qed.
End QZp.

Module Q1m.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL.
Theorem YfFP {F}(s t:state 64 F)data:
mapped s ->YdLH s data ->evaluate(YdLG,s)=(None,t) ->
globals t=globals s/\forall a,w2n a+8<=w2n data ->memory t a=memory s a.
Proof.
intros M Cursor Run.
set(P:=fun u:state 64 F=>mapped u/\YdLH u data/\globals u=globals s/\
forall a,w2n a+8<=w2n data ->memory u a=memory s a).
assert(Init:P s)by(exact(conj M(conj Cursor(conj eq_refl(fun _ _=>eq_refl))))).
enough(Final:P t)by exact(proj2(proj2 Final)).
refine(Ybn0 P _ YdLF eq_refl _ _ s t Init Run).
- intros u I;exact I.
- intros u z(Mu&C&G&Old)E;split;[exact(YQ _ _ _ _ E Mu)|split;[exact(YdLK u z data Mu C E)|]].
destruct(Ya4 _ _ _ _ E)as(mid&Put&Step);destruct(YcX _ _ _ _ Step)as(v&_& ->).
split;[change(globals mid=globals s);rewrite(proj2(Ybj _ _ _ _ Put));exact G|].
intros a A;change(memory mid a=memory s a);rewrite<-(Old a A).
destruct C as(i&Ptr&Ix&Bound).
refine(YrW u mid _ _(data+n2w(i*8))%w(w2n data)Mu(YdLI u _ data i Ptr Ix)_ Put a ltac:(lia)).
rewrite Yq by exact Bound;lia.
Qed.
Import QQw QUp Qll.
Theorem YfFQ {F}(s z len zero t:state 64 F)hp ls rv read:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in
evaluate(YdKz,writer)=(None,len) ->eval len YdLA=Some read ->
evaluate(YdVE,set_var(strlit "stable_lp")read len)=(None,zero) ->
evaluate(YdLG,zero)=(None,t) ->
YaJ(w2n hp)(globals t) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Limit Run.
destruct(YdKx(set_locals ls(dec_clock s))z hp rv(proj1 M)H Limit Run)
as(esz&cap&Width&Count&Stop&Span& -> &Header&Base&Eight&Sixteen).
set(data:=Yab hp(n2w 24))in*;intros writer Put Read Zero Loop.
assert(Mz:mapped z)by(exact(YQ _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(YQ _ _ _ _ Put Mz)).
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply Ybd;apply YaS).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite Yq by(pose proof(w2n_lt data);lia);reflexivity).
assert(Away:=YrW writer len _ _ _(w2n hp+8)Mz Addr ltac:(lia)Put).
assert(L:Ya len(strlit "stable_logs")hp)by(unfold Ya;rewrite(proj1(Ybj _ _ _ _ Put));apply YaS).
assert(B:Yj len hp 0=panSem.Word data).
{ unfold Yj;rewrite Away;[exact Base|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YsZ len _ hp 0 data read L B Read)as ->.
destruct(YcX _ _ _ _ Zero)as(v& [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in*.
assert(Cursor:YdLH en data)by(exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]]).
destruct(YfFP en t data Ml Cursor Loop)as(G&Old).
split.
- rewrite G;change(YaJ(w2n hp)(globals len));rewrite(proj2(Ybj _ _ _ _ Put)).
exists(Yab data(esz*cap)%w);split;[exact Stop|lia].
- intros a A;rewrite Old by lia;change(memory len a=memory s a);rewrite Away by lia.
exact(YdKw(set_locals ls(dec_clock s))z hp _ a M H Limit A Run).
Qed.
End Q1m.

Module QW3.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QbL QOT Qds QcX Qax.

Import Q1m QZp Qag Qbx.
Definition Yqo(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rl") &&bool_decide(f=strlit "lst_push")
|_=>false end.
Definition YfFR:=match YfFK with
|Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _ tail)))))))=>tail
|_=>Skip end.
Definition YfFS:prog 64:=If(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))
(Assign Local(strlit "stable_log_cap")(Const(n2w 1)))Skip.
Definition stable_site:=DecCall(YHR true)One(strlit "lst_push")(YZO true)YfFR.
Definition YfFT:=Seq YdKz(Dec(strlit "stable_lp")One YdLA(Seq YdVE(Seq YdLG stable_site))).
Definition YfFU:list(exp 64):=[Const(n2w 8);Var Local(strlit "stable_log_cap")].
Definition YfFV:=DecCall(strlit "stable_logs")One(strlit "lst_new")YfFU YfFT.
Definition YfFW:=Dec(strlit "stable_log_cap")One(Var Local(strlit "nl"))(Seq YfFS YfFV).
Local Example tail_shape:YfFK=YfFW.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:
forallb(YaG Yqo outside_transaction)(functions guestAst)=true/\
excludes_site Yqo outside_transaction YfFR=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YfFR.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=Yi ->
reached stable_site s q t ->Yqo q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site Yqo outside_transaction child=true).
{ pose proof(YaT _ _(proj1 exclude_stable_push)child v q t(Yfb _ _ _ _ C E)Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply Yeq;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Local Ltac YdQL Path Edge Tail Mark:=
let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(p&v&Edge&Tail)];[rewrite<-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark:=
lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;
let Off:=fresh in assert(Off:excludes_site Yqo outside_transaction p=true)by reflexivity;
pose proof(YaT _ _(proj1 exclude_stable_push)p s q t C Off Path);congruence end.
Theorem YfFX {F}(s u:state 64 F)q hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->reached YfFK s q u ->Yqo q=true ->
YaJ(w2n hp)(globals u) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M H Limit At Mark;rewrite tail_shape in At;unfold YfFW in At.
YdQL At E1 P1 Mark.
YdQL P1 E2 P2 Mark;[dead_stable P2(proj1 M)Mark|].
match goal with Run:evaluate(YfFS,?x)=(None,?y) |- _=>
pose proof(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfFS eq_refl x y None(proj1 M)Run)as Keep;
change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;
assert(My:mapped y)by(exact(YQ _ _ _ _ Run M));
assert(Hy:Yo y hp)by(unfold Yo;rewrite G;exact H)end.
unfold YfFV in P2;YdQL P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>
assert(Off:excludes_site Yqo outside_transaction body=true)by(eapply Yeq;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);
pose proof(YaT _ _(proj1 exclude_stable_push)body x q u(Yfb _ _ _ _(proj1 My)E3)Off P3);congruence end.
- match goal with Ent:QJ.entry_call ?y(strlit "lst_new")_ ?body _ _|- _=>
destruct Ent as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity);
pose proof(Yai y _ _ _ _ _ _ _ _(proj1 My)Fn L)as ->end.
assert(C3:=Yfb _ _ _ _(proj1 My)E3).
unfold YfFT in P3;YdQL P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=Yfb _ _ _ _ C3 E4).
YdQL P4 E5 P5 Mark.
assert(C5:=Yfb _ _ _ _ C4 E5).
YdQL P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=Yfb _ _ _ _ C5 E6).
YdQL P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _(Yfb _ _ _ _ C6 E7)P7 Mark).
match goal with R:evaluate(Yh guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),
S:evaluate(YdKz,_)=(None,?st),V:eval ?st YdLA=Some ?read,
Z:evaluate(YdVE,_)=(None,?zero),Loop:evaluate(YdLG,?zero)=(None,?last) |- _=>
destruct(YfFQ y z st zero last hp ls rv read My Hy Limit R S V Z Loop)as(Credit&W);
split;[exact Credit|intros a A;rewrite(W a A),Mem;reflexivity]end.
Qed.
End QW3.

Module QbAp.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD QYP Q1f.
Definition YfFY {F}(s:state 64 F)bo top:=
YfFA false s bo top/\YfFH s bo top.
Definition YfFZ(bo raw stable:word 64):footprint:=fun a=>
YfFG bo stable a \/exists off,List.In off[0;8;16] /\a=(raw+n2w off)%w.
Lemma YfFa {F}(s:state 64 F)bo top raw P:
Yan s bo 40 raw ->w2n top<=w2n raw ->YBP s raw P ->
YfFA false s bo top.
Proof.
intros LS Old(hp&data&n&cap&Heap&Words&Pos&Size&Head&End&Sep).
exists raw;split;[exact LS|split;[exists hp;split;[exact Heap|lia]|]].
exists data,n,cap;split;[exact Words|repeat split;lia].
Qed.
Theorem YfFb {F}(s t:state 64 F)bo top hp:
YfFY s bo top ->Yo s hp ->YaJ(w2n hp)(globals t) ->
memaddrs t=memaddrs s ->
(forall raw stable,Yan s bo 40 raw ->Yan s bo 72 stable ->
forall a,YfFZ bo raw stable a ->memory t a=memory s a) ->
YfFY t bo top.
Proof.
intros((p&PSlot&_&d&k&c&_&_&_&Floor&_) &
(raw&stable&L&R&Live& (old&data&n&cap&Heap&Words&Pos&Size&Head&End&Sep)))H
(last&Hp&Gain&Limit)Domain Frame.
assert(raw=p)by(pose proof(proj2 PSlot)as A;change(Yj s bo 40=panSem.Word p)in A;rewrite(proj2 L)in A;now injection A);subst p.
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as<-.
specialize(Frame raw stable L R).
assert(B40:YfFZ bo raw stable(bo+n2w 40)%w)by(left;left;reflexivity).
assert(B72:YfFZ bo raw stable(bo+n2w 72)%w)by(left;right;left;reflexivity).
assert(L':Yan t bo 40 raw)by(split;[rewrite Domain;exact(proj1 L)|unfold Yj;rewrite(Frame _ B40);exact(proj2 L)]).
assert(R':Yan t bo 72 stable)by(split;[rewrite Domain;exact(proj1 R)|unfold Yj;rewrite(Frame _ B72);exact(proj2 R)]).
assert(Headers:forall l buf num capacity,(l=raw \/l=stable) ->Yfa s l buf num capacity ->Yfa t l buf num capacity).
{ intros l buf num capacity Which(B&N&C).
assert(Keep:forall off,List.In off[0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros off Mem;apply Frame;destruct Which as[->| ->];[right|left;right;right];exists off;auto. }
unfold Yfa,Yj;split;[|split];rewrite Keep by(cbn;auto);assumption. }
assert(Raw:YBP t raw(YfFG bo stable)).
{ exists last,data,n,cap;split;[exact Hp|split;[apply Headers;auto|]].
split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&D);split;[lia|exact D]. }
split;[exact(YfFa t bo top raw _ L' Floor Raw)|].
exists raw,stable;split;[exact L'|split;[exact R'|split;[|exact Raw]]].
destruct Live as(buf&num&capacity&W&Rest);exists buf,num,capacity;split;[apply Headers;auto|exact Rest].
Qed.
Lemma YfFc {F}(s:state 64 F)bo top hp raw stable:
YfFY s bo top ->Yo s hp ->Yan s bo 40 raw ->Yan s bo 72 stable ->
forall a,YfFZ bo raw stable a ->
(exists off,List.In off[40;72] /\a=(bo+n2w off)%w) \/ (w2n top<=w2n a/\w2n a+8<=w2n hp).
Proof.
intros((pub&Ptr&_&d&k&c&_&_&_&Floor&_) &
(r&l&RR&RL&Live& (old&data&n&cap&H&Words&Pos&Size&Head&End&Sep)))Heap L R.
assert(E1:r=raw)by(pose proof(proj2 RR)as A;rewrite(proj2 L)in A;now injection A);subst r.
assert(E2:l=stable)by(pose proof(proj2 RL)as A;rewrite(proj2 R)in A;now injection A);subst l.
assert(E3:pub=raw)by(pose proof(proj2 Ptr)as A;change(Yj s bo 40=panSem.Word pub)in A;rewrite(proj2 L)in A;now injection A);subst pub.
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as<-.
destruct Live as(sd&sn&sc&SW&SP&SS&StableOld&SH&SE).
assert(Member:YfFG bo stable(stable+n2w 16)%w)by(right;right;exists 16;split;[cbn;auto|reflexivity]).
destruct(Sep _ Member)as(StableEnd&_);rewrite Yq in StableEnd by(pose proof(w2n_lt sd);lia).
intros a[[->|[->|(off&In& ->)]]|(off&In& ->)].
- left;exists 40;split;[cbn;auto|reflexivity].
- left;exists 72;split;[cbn;auto|reflexivity].
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt old);lia);lia.
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt old);lia);lia.
Qed.
End QbAp.

Module QbAq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QTy QPT QcH QSC QLU QPt QdZ Qel QmY QDh QJ Qao Qa2 QU QG QQ QN QT Qaa Qau Qai Qde Qcn Qae Qad QeS Qaw QTx QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import QIU QbE Qck Qax QbV QrZ QaK QaG Qak QY Qan QbH Qbl Qgx Qah QZ QaO QR5 Qb0 Qam QDh QTB QUb Qky Qab QTz Qcb Qmo Qeu QQ9 QvF QcU Qyb QSi QUj QcG QcY QaS QRJ QQw QfF QOJ Qgs QTR QTK QaN Qac QeA QUt QUW QUu Qpl Qri QTF QSc QTA QeU QtS QGR Qw5 QDZ Qdd Qbf.

Import QXL QVc QQf Qtv QNL Qf0 QQD Qsx QUp.

Import QWQ QSL QyP QXg QXA QPe QaH Qdh QYr QaD Qp4 Qxd Qa0 QcX QbL QOT QKD Q1f Q1Q QZp QW3 QbAp Qasn Qcq QbN Qqh Qcv QAv QeJ QaB QafN Qds Qay Qyg.
Lemma YfFd {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as<-;exists st,fin;auto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E& ->).
exact(IHp Check _ _ _ _ _ R E).
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qay.Ydq p1 p2 st fin ret(fun x y v E=>YfQ p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E& ->).
exact(IHp Check _ _ _ _ _ R E).
Qed.
End QbAq.

Module QbAr.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.




Import QjU QbAS QbAR.
Lemma YfFe input ctxt s0 k en x q args ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start emitter en ->
YH ev ->YgM en ev a ->scratchStart<=w2n a ->
reached emitter en q x ->YN q(strlit "log_append")args ->YgM x ev a.
Proof.
intros D start C Entered Fr Fresh Low At Here;pose proof(YP _ _ C _ _ Entered)as Ce.
destruct(YfCo en x q args Ce At Here)as(test&Before&MarkTest).
apply(Ytv en x ev a Fr Fresh);intros cell Above.
destruct(YfCx input ctxt s0 k en test x cell D C Entered ltac:(lia)Before MarkTest)
as(st&log&Start&Path&Named&Fits&Prefix).
pose proof(YP _ _ C _ _ Start)as Code.
pose proof(YfD0 st x test Code Path MarkTest)as Append.
rewrite(QbAT.YfDI input ctxt s0 k QG.entry_call start st log cell test x D
(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.

Theorem YfFf input ctxt s0 k p en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YH ev ->YgM en ev a ->
scratchStart<=w2n a ->
YfCG en.
Proof.
intros D start C Root To Ev Fr Fresh Low q x args b ls rt At Here Enter.
pose proof(Yn _ _ _ _ _ _ To(Yac _ _ _ _ At))as Site.
pose proof(YP _ _ C _ _ Root)as Cp;pose proof(YP _ _ Cp _ _ Site)as Cx.
assert(AtEmitter:=Yac _ _ _ _ At).
pose proof(Yn _ _ _ _ _ _ Root To)as Entered.
pose proof(YP _ _ C _ _ Entered)as Ce.
pose proof(YfFe input ctxt s0 k en x q args ev a D C Entered Fr Fresh Low AtEmitter Here)as Live.
destruct Live as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
pose proof(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Site))as Key.
assert(Mark:mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(ProofBatch0073.QGR.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite site_list in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx Enter decl eq_refl eq_refl)as(w& -> &Read&E).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx Enter decl eq_refl eq_refl)as(log&_&_&Log).
exists ev,log,l,data;repeat split;try assumption;lia.
Qed.

Import QbI QaR QcJ Q77 Qaj.
Local Example system_word:declared_word(strlit "vm_system_address")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.



Theorem YfFg input ctxt s0 k p en t ev a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word64->Prop)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
reached QG.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->YH ev ->YgM en ev a ->
scratchStart<=w2n a ->
reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall w,watch w ->w2n w+8<=w2n packet) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->reg t/\forall w,watch w ->memory t w=memory en w.
Proof.
intros D start reg Root To Ev Fr Fresh Low Init Own Room Before Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root To)as At.
refine(YfCI en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ret(path_mapped _ _ _ _ M At)Init Own Room Before _ _ Run).
- apply(YqJ _ _ _ _ _ At);change(YhL s0(strlit "vm_system_address")).
exact(Y08 _ guestAst _ s0 false ltac:(discriminate)D system_word).
- exact(YfFf input ctxt s0 k p en ev a D(proj1 M)Root To Ev Fr Fresh Low).
Qed.
End QbAr.

Module QbAs.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QN QQ QJ QaJ Qde Qcn Qcz Qav Qax Qiq QfM QbJ Qbl QT Qao.
Open Scope N_scope.
Definition YfFh(p:prog 64):=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
|_=>false end.
End QbAs.

Module QbAt.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.




Import QjU QbAS QbAR QbAr.

 
Lemma YfFi input ctxt s0 k en x q args a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start emitter en ->scratchStart<=w2n a ->
reached emitter en q x ->YN q(strlit "log_append")args ->memory x a=memory en a.
Proof.
intros D start C Entered Low At Here;pose proof(YP _ _ C _ _ Entered)as Ce.
destruct(YfCo en x q args Ce At Here)as(test&Before&MarkTest).
destruct(YfCx input ctxt s0 k en test x a D C Entered Low Before MarkTest)
as(st&log&Start&Path&Named&Fits&Prefix).
pose proof(YP _ _ C _ _ Start)as Code.
pose proof(YfD0 st x test Code Path MarkTest)as Append.
rewrite(QbAT.YfDI input ctxt s0 k QG.entry_call start st log a test x D
(reached_root _ _)Start Code Named Fits ltac:(lia)Path Append),Prefix;reflexivity.
Qed.
End QbAt.

Module QbAu.
Import QZ4 Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Import QbAb Qyg QbAq QafN Qbg QfI Qag QlW Qaw Qac Qay QaB QmG Qat QaE Qb56 QaF Qjt QbAr Qax Ql3 QcG Qcs QbN Qft Qan2 QfO QaS QbAK QbAs.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YfFj {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
Yy t=Yy en \/exists x body ls rt v z,reached emitter en log_site x/\
QJ.entry_call x(strlit "log_append")log_args body ls rt/\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\Yy t=Yy z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)
as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@Yta F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YK5 _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact Read.
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfFd _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaD log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Ypb in End;subst fin.
destruct(YaN YI log_site x)as(cost&Work).
destruct(YCu _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|change(Yy last=Yy z');exact(f_equal Yy Back)]].
Qed.

Import QZ QY QU Qad Qae Qce.
Local Example heap_checks:forallb(YaG YfFh writer_family)(functions guestAst)=true/\
YjS[]emitter=true/\YhI emitter=true/\excludes_site YlQ Yl2 emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")YmA emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Import QbAt QfN QU8 QbA1 QsJ QQ QbAr QaS.
 
Theorem YfFk input ctxt s0 k en t ev rec hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->
Yo en hp ->w2n hp<=w2n Yz ->
Yct en ev rec ->(forall a,Yec en ev a ->scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Yct t ev rec.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfFj en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
apply(Ynl en t ev rec Pk(YzT en t Me(YQ _ _ _ _ Run Me))).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ym9 emitter en(w2n hp)(proj1 Me)NoReset YfFh Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:Yct x ev rec).
{ apply(Ynl en x ev rec Pk(YzT en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;exact(YfFi input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
pose proof(YfAL(set_locals ls(dec_clock x))z ev rec entry h v Px Mx Fr Ptr(proj2 Bound)Name Log Ex)as Pz.
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
apply(Ynl z t ev rec Pz(YzT z t(YQ _ _ _ _ Ex Mx)(YQ _ _ _ _ Run Me))).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a _;rewrite Mem;reflexivity.
Qed.

Import Qb9y Qy0 QLI QaO QiP QZ QY QDa QEk Qf0.
 
Lemma YfFl {F}(s t:state 64 F)ev rec entry cursor rv i:
Yct s ev rec ->mapped s ->YH ev ->Yo s cursor ->w2n cursor<=w2n Yz ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->(i=8 \/i=88 \/i=232) ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)M Fr Hp Lim E Log I Run.
set(P:=fun a=>YxS s tab ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[->| ->]];try(right;rewrite Off by lia;lia).
destruct(Y4Y s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
assert(OwnP:YiX s ev P).
{ destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[D|[->| ->]]W;[exact(Disj x D W)| |];
destruct W as[(j&J&E2)|(Lo&Hi)];
try(apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Off in E2 by lia;rewrite Yq in E2 by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Off in Lo,Hi by lia;lia. }
destruct(Yf9u s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;left;reflexivity)OwnP E Log Run)as(_&Keep).
destruct I as[->|[->| ->]];apply Keep;[right;left;reflexivity|left;left;reflexivity|right;right;reflexivity].
Qed.

Theorem YfFm input ctxt s0 k en t ev rec hp rv i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->
Yo en hp ->w2n hp<=w2n Yz ->
Yct en ev rec ->(forall a,Yec en ev a ->scratchStart<=w2n a) ->(i=8 \/i=88 \/i=232) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory en(ev+n2w i)%w.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr I Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n(ev+n2w i)%w)by(rewrite Yq by(destruct I as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia).
destruct(YfFj en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ym9 emitter en(w2n hp)(proj1 Me)NoReset YfFh Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:Yct x ev rec).
{ apply(Ynl en x ev rec Pk(YzT en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as<-;lia.
- intros a A;exact(YfFi input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfFl(set_locals ls(dec_clock x))z ev rec entry h v i Px Mx Fr Ptr(proj2 Bound)Name Log I Ex).
exact(YfFi input ctxt s0 k en x log_site log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.

Import QsJ.
 
Lemma YfFn {F}(s t:state 64 F)ev rec entry cursor rv tab a:
Yct s ev rec ->Yj s ev 136=panSem.Word tab ->mapped s ->YH ev ->Yo s cursor ->w2n cursor<=w2n Yz ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->YxS s tab ev a ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab0&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)T M Fr Hp Lim E Log A Run.
rewrite T in P136;injection P136 as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall b,YxS s tab ev b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b[->|[->|B]];try(right;rewrite Off by lia;lia).
destruct(Y4Y s ev cursor tab keys nodes ord cap size stride Hp R Order b B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf9u s t ev entry cursor rv(YxS s tab ev)M Fr Hp Lim Band ltac:(left;reflexivity)Own E Log Run)as(_&Keep).
exact(Keep a A).
Qed.

Theorem YfFo input ctxt s0 k en t ev rec hp rv tab a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->
Yo en hp ->w2n hp<=w2n Yz ->
Yct en ev rec ->(forall a,Yec en ev a ->scratchStart<=w2n a) ->
Yj en ev 136=panSem.Word tab ->YxS en tab ev a ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr T A Run.
assert(Own:forall b,YxS en tab ev b ->Yec en ev b)by(intros b B;left;exists tab;split;[exact T|exact B]).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfFj en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ym9 emitter en(w2n hp)(proj1 Me)NoReset YfFh Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Pre:forall c,Yec en ev c ->memory x c=memory en c)
by(intros c C;exact(YfFi input ctxt s0 k en x log_site log_args c D(proj1 M)Enter(Scr c C)At(conj eq_refl eq_refl))).
assert(Px:Yct x ev rec).
{ apply(Ynl en x ev rec Pk(YzT en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as<-;lia.
- exact Pre. }
assert(Tx:Yj x ev 136=panSem.Word tab)by(unfold Yj in*;rewrite(Pre _(Own _(or_intror(or_introl eq_refl))));exact T).
assert(Room:w2n tab+88<=dimword 64).
{ destruct Pk as(tab0&keys&nodes&ord&cap&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-;pose proof Order as(_&_&_&_&Top);pose proof(w2n_lt ev);lia. }
pose proof(proj2(Yf9z en x tab ev Room(fun c B=>Pre c(Own c(or_intror(or_intror B))))a)A)as Ax.
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfFn(set_locals ls(dec_clock x))z ev rec entry h v tab a Px Tx Mx Fr Ptr(proj2 Bound)Name Log Ax Ex).
exact(Pre a(Own a A)).
Qed.
End QbAu.

Module QRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qqe Qcs QbN Qft QfO QJ Qax Qci QaS QaU QQ.
Open Scope N_scope.
Local Opaque evaluate.

Local Example writer_heap_checks:
(YjS[] (bodyof(strlit "move_ether"))=true/\YhI(bodyof(strlit "move_ether"))=true/\
excludes_site YlQ Yl2(bodyof(strlit "move_ether"))=true) /\
(YjS[] (bodyof(strlit "run_precompile"))=true/\YhI(bodyof(strlit "run_precompile"))=true/\
excludes_site YlQ Yl2(bodyof(strlit "run_precompile"))=true) /\
(YjS[] (bodyof(strlit "emit_transfer_log"))=true/\YhI(bodyof(strlit "emit_transfer_log"))=true/\
excludes_site YlQ Yl2(bodyof(strlit "emit_transfer_log"))=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YY1(r:option(result 64)):Yaf r ->Y7e r.
Proof. destruct r as[[| | | | |tag ex|evt]|];cbn;tauto. Qed.

 
Theorem YXT {F}(u t:state 64 F)f args body ls rt r low:
code u=Yi ->(f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log") ->
QJ.entry_call u f args body ls rt ->YaJ low(globals u) ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->YaJ low(globals t).
Proof.
intros C Name Entry Init Run Flow.
rewrite(entry_body u f args body ls rt C Entry)in Run.
destruct writer_heap_checks as((M1&W1&X1) & (M2&W2&X2) & (M3&W3&X3)).
destruct Name as[->|[->| ->]];
[exact(YU5 _(set_locals ls(dec_clock u))t low r C M1 W1 X1 Init Run(YY1 r Flow))
|exact(YU5 _(set_locals ls(dec_clock u))t low r C M2 W2 X2 Init Run(YY1 r Flow))
|exact(YU5 _(set_locals ls(dec_clock u))t low r C M3 W3 X3 Init Run(YY1 r Flow))].
Qed.
End QRx.

Module QFh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.




Import Qj8.
Definition YfFp {F}(s t:state 64 F)k:=
YbS s t k \/exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\YpZ(w2n b)=false.

Lemma YfFq {F}(s t:state 64 F)ev rec k:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Y8 s ->evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YfFp s t k \/(Yay t ev rec/\Yeb s t ev rec).
Proof.
intros M Fr Gap Live(hp&fp&sp& (Hp&_) &_&Hi&_)Run Work.
destruct(YnJ s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[left;now left|].
destruct(YpZ(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybm(Ya5 s)pc)in*.
destruct(Ye3u en u ev rec hp(w2n b)C Fetch M Fr(YcD s ev rec Live)Gap Hp Hi Live Call)as(Next&Keep).
right;split;[exact(Yer u t ev rec(f_equal(@Yy _)End)Next)|].
intros a W;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Keep a W).
Qed.
End QFh.

Module QAf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QMS Qbz QuA Qy3 QbP Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba QaG Qac.
Open Scope N_scope.
Definition YfFr(m:YDc)(ev rec:word 64)tail:=
YcNJ m ev rec tail&& (scratchStart<=?w2n(Yaa m ev 8)).
Fixpoint parked_banks(m:YDc)(fs:list(word 64*word 64)):bool:=
match fs with[]=>true|(ev,rec)::tail=>YfFr m ev rec tail&&parked_banks m tail end.

Lemma YfFs root stack fs:
nested_frames root stack fs ->match fs with[]=>False|(ev,rec)::tail=>
forall p r,List.In(p,r)tail ->w2n ev+280<=w2n p/\YH p end.
Proof.
intros N;induction N as[ev rec F G|root stack p r tail ev rec N IH Fr Below Gap];[intros q u[]|].
destruct(YaM _ _ _ N)as((Fp&Sep&_) &_).
intros q u[Eq|In];[injection Eq as<- <-;split;[lia|exact Fp]|].
destruct(IH q u In)as(High&Fq);split;[lia|exact Fq].
Qed.

Lemma YfFt m m' fs:
(forall p r,List.In(p,r)fs ->forall i,List.In i[8;16;232] ->Yaa m' p i=Yaa m p i) ->
parked_banks m' fs=parked_banks m fs.
Proof.
induction fs as[|[p r]tail IH];[reflexivity|intros Same;cbn[parked_banks]].
assert(H:forall i,List.In i[8;16;232] ->Yaa m' p i=Yaa m p i)by(intros;apply(Same p r);cbn;auto).
unfold YfFr,YcNJ;rewrite !H by(cbn;auto);rewrite IH;[reflexivity|].
intros u v In;apply(Same u v);now right.
Qed.

Lemma YfFu {F}(s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t)tail=parked_banks(memory s)tail.
Proof.
intros Nest Keep;apply YfFt;intros p r In i I.
destruct(YfFs _ _ _ Nest p r In)as(High&_&End&_).
change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
assert(A:w2n(p+n2w i)%w=w2n p+i)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold Yaa;rewrite Keep;[reflexivity|lia].
Qed.




Import QJp Qcg.
Lemma YfFv {F}(s:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->Ygq s ev ->Yuo s ev rec ->
Yiq s ev ->YfFr(memory s)ev rec tail=true.
Proof.
intros Nest(b&h&c&fp&top&B&H&C&Size&Lim&Floor&Gap&Stack)
(base&cap&top' &B' &C' &T&Order&Side)Space.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-.
unfold Yiq,Ybi in Space;rewrite H,C in Space;cbn in Space.
destruct(Ye1A s root stack ev rec tail b h c top' Nest B H C Gap Side Size Lim Order)as(_&_&Paid).
unfold YfFr;apply Bool.andb_true_iff;split;[exact(Paid(proj1 Space))|].
apply N.leb_le;change(scratchStart<=w2n(theWord(Yj s ev 8)));rewrite B;exact Floor.
Qed.
Lemma YfFw {F}(s t:state 64 F)root stack ev rec tail floor:
nested_frames root stack((ev,rec)::tail) ->floor<=w2n ev ->(forall a,floor<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t)((ev,rec)::tail)=parked_banks(memory s)((ev,rec)::tail).
Proof.
intros Nest Low Keep;apply YfFt;intros p r In i I.
assert(High:floor<=w2n p/\YH p).
{ destruct In as[Eq|In];[injection Eq as<- <-;split;[exact Low|exact(proj1(proj1(YaM _ _ _ Nest)))]|].
destruct(YfFs _ _ _ Nest p r In);split;[lia|assumption]. }
destruct High as(High&_&End&_);change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End QAf.

Module QkN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY.
Definition YSI {F}(start s:state 64 F):=exists ev rec tail root stack,
Yay s ev rec/\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack/\parked_banks(memory s)tail=true.
Lemma YfFx {F}(start s:state 64 F):YSI start s ->Ye1G start s.
Proof. intros(ev&rec&tail&root&stack&S&N&C&L&_);exists ev,rec,tail,root,stack;auto. Qed.

Lemma YfFy {F}(start s:state 64 F):Yne s ->Ye1G start s ->YSI start s.
Proof.
intros(p&r&E&R&Tag)(ev&rec&tail&root&stack&S&Nest&Ch&Launch).
destruct(proj1 S)as(Ev&Cur&_);unfold YF in Ev;rewrite E in Ev;injection Ev as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Yls s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
exists p,r,[],root,stack;auto 7.
Qed.

Lemma YfFz {F}(start s:state 64 F):YSI start s ->YSI start(dec_clock s).
Proof.
intros(ev&rec&tail&root&stack&Live&Nest&Spill&L&Banks).
destruct(YUV start s(dec_clock s)root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(Sp&La).
exists ev,rec,tail,root,stack;split;[exact Live|auto].
Qed.

Theorem YfG0 {F}(start s t:state 64 F)k:
mapped s ->YSI start s ->Y8 s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
(YfFp s t k ->YSI start t) ->YSI start t.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks)Arena Run Work Rest.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfFq s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YUV start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfFu s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec,tail,root,stack;auto 7.
Qed.

Lemma YfG1 {F}(start s:state 64 F)child rec parent prev tail:
YSI start s ->YaK s child rec((parent,prev)::tail) ->
YfFr(memory s)parent prev tail=true.
Proof.
intros(ev&r&older&root&stack&Live&Nest&Spill&Launch&Banks)(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Yls s child rec _ Spill _ C)as Eq;injection Eq as ->;apply Bool.andb_true_iff in Banks;exact(proj1 Banks).
Qed.

Definition YL6 {F}(start:state 64 F):=forall lower,
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
forall head x,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->lower+1<=clock x ->YSI start x.

Lemma YfG2 {F}(start:state 64 F):YL6 start ->Ye1I start.
Proof. intros All lower U P head pre At Prefix On Cut;exact(YfFx start pre(All lower U P head pre At Prefix On Cut)). Qed.
End QkN.

Module QW4.
Import Qcn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QBK QyA Qh9 QNo Qde QJ Qaf Qaa Qav Qaj Qau Qbe QaX Qcm QbB QiN Qix Qcx Qnm Qji Qd1 QlQ Qwb QoR Qdn QbC QbH QmA Qkn QnV Qac QQ Qab QN QT QaY Qce Qky QaL QaM QDk QY QU Qak QaF Qa4 Qag Qah QEW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import QaK8 QjW Qap Qbz QZ QbF Qae QEX QXJ QfW QbI Quj Qiy Ql9 Qb7 Qky QNo Qjy QnO Qro QbP Qbn.
 
Lemma YfG3 {F}(start s:state 64 F)lower rec:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->lower<=clock s ->
YbLt start s rec ->YYh(Yaa(memory s)rec 48)(Yaa(memory s)rec 56)=true.
Proof.
intros M Base U P Cut(sp&fp&S&Fm&Site).
destruct(YcCp QG.entry_call start(lower+1)(clock s+1)ltac:(lia)U P)as(U' &P').
destruct(YcLI start s sp fp M Base U' P' Site)as(End&Al&Order).
unfold Yaa;change(YYh(theWord(Yj s rec 48))(theWord(Yj s rec 56))=true).
rewrite S,Fm;change(YYh sp fp=true);unfold YYh;rewrite !andb_true_iff,N.leb_le,YcCi;auto.
Qed.

Theorem YfG4 {F}(start s t:state 64 F)lower root stack child rec parent prev tail:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
lower<=clock s ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->
launch_chain start s root prev stack ->
YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
(forall i,List.In i[16;48;56] ->Yj t prev i=Yj s prev i) ->Y0W t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _((parent,prev)::tail) |- _=>
destruct(YaM _ _ _ H)as((Fr&Gap&Rest) &_)end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:YH child|- _=>destruct H as(Low&_)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold Yaa;change(YYh(theWord(Yj t prev 48))(theWord(Yj t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(YfG3 start s lower prev M Base U P Cut);assumption.
Qed.
End QW4.

Module QbAv.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qgp Qnu.

Import Qgu Qag QbF Qa5x QQ Qacm.

Import Qmi QcI Qfd Qam QbT QaM Qaa QJ Qac QDk QOa.
 
Theorem YfG5 {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:
reached root start YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiQ s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->
Ya s(strlit "child_mem_mark")fp ->YiP s(strlit "csnap"::YfD) ->
YbLp start s sp fp ->evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists entry final out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\
clock t<=clock final/\clock final<=clock entry<=clock s/\globals entry=globals s/\YiQ entry rec parent prev kind msg/\YbLt start entry rec/\
(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path M Cur(Parent&Prev&Kind&Msg)Mark Mem Keys Launch Run.
assert(Path0:reached YmC s Yawv s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold YmC in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(YeN YmC s s t _ _ _ _ _ ret Path0 Bound)
as(vs&b&ls&sh&v&mid&last&Args&Lookup&_&Call&Here&Tail&End&_).
pose proof(Yo1 _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;
destruct(_<=? 32)in Call;try discriminate Call;injection Call as _<-.
set(u:=set_var(strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s)))))in*.
assert(Ks:forall off key,List.In(off,key)YIJ ->off<104/\exists x,Ya u key x).
{ intros off key I;cbn[YIJ List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfD List.map List.In];intuition))as(x&X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(YdBY YmC s YIJ u last rec ret Here M Cur Ks Tail)
as(entry&final&out&Site&Me&Ge&Fields&Keep&Body&Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->Yj entry rec i=Yj s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with|-Yj _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(YaE _ _ _ _ Site). }
exists entry,final,out;split;[exact(Yn _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(Ya6 _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold Yj in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold YiQ;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p&site&args&Visit&Called&Cut&Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal(@Yy F)End)Last))).
Qed.
End QbAv.

Module QbAw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ Qeh Qgy QlL QNg QmD QlN Qda Qmr Qkh Qax QkS QNf Qbq Qag Qb7 Qdv QdG.
Local Example child_start_cap:
excludes_site YCT neutral(Yh guestFn_frame_start)=true/\
check_live false(Yh guestFn_frame_start)=true/\Yqc(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbAw.

Module Q6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ QbAv QOa Qgu QaM QbT Qeh QAe Qyl Qdt QkY QaZ QZ Qag Qav QbAw QlL QmD QwJ QdP Qbq Qbg QcD Q1l Qao Qbw Qiu QdG.
Lemma YfG6 {F}(en z:state 64 F)a lower rr:
code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yaf rr ->lower<=clock z ->
(forall site f args u body ls rt r t,YGb f=true ->YN site f args ->
reached prologue en site u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->lower<=clock t ->
memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,Yy t=Yy u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:YdW prologue en P prologue).
{ refine(Yyl prologue en P Frame(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f||YGb f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(Ydk prologue_reads(@YbMk F)p Q u t r(YP _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+destruct Enter as(vs&_&L&_);pose proof(YP _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(YbMk _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z(reached_root _ _)eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Q6b.

Module QbAx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ QbAv QOa Qgu QaM QbT Qeh QAe Qyl Qdt QkY QaZ QZ Qag Qav QbAw QlL QmD QwJ QdP Qbq Qbg QcD Q1l Qao Qbw Qiu QdG Q6b QQ.

 
Lemma YfG7 {F}(en z:state 64 F)(P:state 64 F->Prop)lower rr:
code en=Yi ->evaluate(prologue,en)=(rr,z) ->Yaf rr ->lower<=clock z ->
(forall u t,Yy t=Yy u ->P u ->P t) ->P en ->
(forall site f args u body ls rt r t,YGb f=true ->YN site f args ->
reached prologue en site u ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->lower<=clock t ->P u ->
P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:YdW prologue en P prologue).
{ refine(Yyl prologue en P Frame(arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f||YGb f)_ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(Ydk prologue_reads(@YbMk F)p Q u t r(YP _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+destruct Enter as(vs&_&L&_);pose proof(YP _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(YbMk _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia)Prev).
}
apply(Plan en rr z(reached_root _ _)Init Run);destruct rr;[exact Flow|contradiction].
Qed.

 
Definition YfG8 {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,Yy y=Yy x ->mapped y ->Q y.
Lemma YfG9 {F}(Q:state 64 F->Prop)u t:Yy t=Yy u ->YfG8 Q u ->YfG8 Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma YfGA {F}(Q:state 64 F->Prop)x:mapped x ->YfG8 Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End QbAx.

Module Q8m.
Import Base.
Import list.
Import panLang.
Import panSem.
Import QgI Qos QaO Qvq Qbw QAv Qbg QcD Qag QmZ SiteEm Qbq QaU QJ Qaf QN QT Qci Qao.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb YoO(callees p))
(invariant_sites Ylh Yg8)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfGB {F}(en t:state 64 F)r(frame:heap_assertion):
code en=Yi ->
(forall site s f args body ls rt,
In site(invariant_sites Ylh Yg8) ->
reached Yg8 en site s ->YN site f args ->
YoO f=true ->QJ.entry_call s f args body ls rt ->
forall a,cells frame a ->Yn6 a s body ls) ->
evaluate(Yg8,en)=(r,t) ->Yaf r ->
holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:YdW Yg8 en P Yg8).
{ refine(YbPq Yg8 en P Same Ylh YbPv
Yg8 complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(Ydk _(@Yg5 F)p Pure s u o
(YP _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:YoO f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t(reached_root _ _)Own Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Q8m.

Module QYD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu Qah QCw QqO QgC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QvP Qt9 QBe.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S[].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f")then[(1%nat,64)]else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g")then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))]else[].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp[] [] [] [] (bodyof b2R)=true/\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true/\
root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque[b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma YfGC f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(Yri f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem YfGD b0 e0 de dv(s:state 64 F)dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YfGC b0 e0 de dv s dst). Qed.
Theorem YfGE b0 e0 q(s:state 64 F)f args:act isW3(bodyof b2R)start b0 e0 q s ->YN q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start[] []C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 YfGC b0 e0 q s f args). Qed.


End Closed4.
End QYD.

Module Q79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu Qah QCw QqO QgC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QvP Qt9 QBe QDH.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition isWB f:=isW3 f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init")then Some[]else
if bool_decide(f=strlit "fq12_inv")then match args with[d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen
|f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000[] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5[].
Definition nTB:=iter3 30 nSB[].
Definition hasfld f:=match QiA.params f with(k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with[]=>None|(y,_)::r=>if bool_decide(y=x)then Some n else pidx r x(S n)end.
Definition pnames f:=map fst(QiA.params f).
Definition wrooms(f:funname):list(varname*N):=
if memb(strlit "out")(pnames f)then[(strlit "out",3)]else if memb(strlit "pt")(pnames f)then[(strlit "pt",3)]
else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):=
(flat_map(fun p=>match pidx(QiA.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[]end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce")then[(0%nat,544)]else
if bool_decide(f=strlit "fq12_frob")then[(0%nat,384)]else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12]else[(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r))closed5=true/\
forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque[nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma YfGF:chkA isWB wreqB nalts(fun g=>memb g nSB)statB[] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YfGG f:memb f nSB=true ->fcheckA isWB wreqB nalts(fun g=>memb g nSB)statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(Yri f _ M)). Qed.
Lemma okH5:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok[]start.
Proof. intros x sh G;discriminate G. Qed.


Theorem YfGH b0 e0 de dv(s:state 64 F)dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YfGF HGB okH5 sok5 YfGG b0 e0 de dv s dst). Qed.
Theorem YfGI b0 e0 q(s:state 64 F)f args:act isWB(bodyof r)start b0 e0 q s ->YN q f args ->isWB f=true ->
exists ie rs,iok ie s/\wreqB f(map(csub ie)args)=Some rs/\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts(fun g=>memb g nSB)statB H(bodyof r)start[] []C Hd HS HAall YfGF HGB okH5 sok5 YfGG b0 e0 q s f args). Qed.


End Closed5.
End Q79.

Module QbAy.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QvP QgC Qxu QiA QH4 Qos QqO ShaEffect RmdEffect QzL QzV QIo Qe8 QdW QCc QFV QGI QHn Qvq Qap Qnf QG QJ Qao Qaf QN QT QQ Qae Qad QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>Yyu f||memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>YeTF isW3
(QgC.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases f:isW3 f=true ->
Yyu f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yri in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yri;exact Other.
- apply Yri in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->YoO r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Ypw:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YfGJ input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YeTB ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeTD isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y8O isW3 wreq3 spT3 _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)Ypw(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YeSH r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeSJ r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeSK r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YeTE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcF s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeTm r scratchStart en Batch(proj1 Map)Ypw
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcF s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeTn r scratchStart en Batch(proj1 Map)Ypw
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YeTH isW3(QgC.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbAy.

Module QbAz.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QgC QvP QYD Qxu QiA QBe QH4 Qos QqO QCc QGI QHn Qvq Qap QG QJ Qao Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>YRs isW1
(QgC.bodyof r)(rootS r)Yyu)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
YRs isW3
(QgC.bodyof b2R)b2S Yyu=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->YoO r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example Ypw:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YfGK input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YeTB ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeTD isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y8O isW1 wreq1 spT _[]scratchStart(QgC.bodyof r)en[] []
(proj1 Map)Ypw(N.le_refl _)Heap(YdzI r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdzH r Batch)).
- exact(YdzJ r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en
(rootS r)Yyu b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YdzK r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YeTE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem YfGL input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site b2R args ->
QJ.entry_call caller b2R args(QgC.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YeTB ev a ->
Yn6 a caller(QgC.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YoO b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller b2R args
(QgC.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeTD isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QgC.bodyof b2R)en
[] [] (proj1 Map)Ypw(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfGC).
- exact(YfGD scratchStart en(proj1 Map)Ypw(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW3(QgC.bodyof b2R)en
b2S Yyu b be p s f actual(proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(YB8 caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGE scratchStart en(proj1 Map)Ypw(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YeTE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbAz.

Module QbB0.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QgC QzC Qxu QiA QH4 QI6 Qos QHn Qm6 Qan Qj2 Qcb Qsw QfE Qex Qa1 Qah QJ Qaf Qao QG QN QT QQ QaO.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition YfGM(args:list(exp 64)):bool:=
match nth_error args 1 with
|Some(Const size)=>bool_decide(size=n2w 64)
|_=>false
end.

Local Example signature_keccak_arguments:
forallb(fun r=>YeTF isW1(QgC.bodyof r)(rootS r)
(strlit "keccak256")YfGM)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example signature_keccak_keys:
forallb(fun r=>keeps_key(strlit "keccak_st")YSE(QgC.bodyof r) &&
keeps_key(strlit "keccak_pad")YSE(QgC.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example observed_keccak_decl:
FLOOKUP Yi(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],
(Yh guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->YoO r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.

Local Opaque Yi.

Theorem YfGN input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
forall b entry p s actual bd actual_ls actual_rt ret t,
act isW1(QgC.bodyof r)en b entry p s ->
YN p(strlit "keccak256")actual ->
QJ.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->
evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t
At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:YLI site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Enter)
as(Map&Rooms&_&_&Alloc).
assert(Code:code en=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(YjR isW1 _ _ _ _ _ _ At)as Path.
pose proof(YP _ _ Code _ _ Path)as SiteCode.
destruct(Ydzj r scratchStart en Batch Code Hd(N.le_refl _)Alloc Rooms
b entry p s(strlit "keccak256")actual At Call eq_refl)as(rs&Need&Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(YeTH isW1(QgC.bodyof r)en(rootS r)
(strlit "keccak256")YfGM b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as<-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(Ydh s(strlit "keccak256")[source;Const(n2w 64);dest]
bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(out& -> &EvalOut&Out).
destruct(Ydh s(strlit "keccak256")[source;Const(n2w 64);dest]
_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(n&_&EvalLen&Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as<-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(YeQp input ctxt initial k site caller Decls Visit Mark)
as(_&StatePtr&PadPtr&AlignState&AlignPad&StateRoom&PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState&KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState&ClosedPad).
pose proof(proj2(Yak _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(Yak _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n YG<=scratchStart)by(vm_compute;discriminate).
assert(Fits:YxW frame Yc8 Yc7 out).
{ repeat split;intros a Cell[Hit _];specialize(Above a Cell);lia. }
exact(YbIg(set_locals als(dec_clock s))t
Yc8 Yc7 out 64 ret SiteCode StateAt PadAt Out Len
ltac:(vm_compute;reflexivity)AlignState AlignPad ltac:(lia)ltac:(lia)ltac:(lia)
Return frame Fits Own).
Qed.
End QbB0.

Module QbB1.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzC QgC Qxu QiA QH4 Qos QqO QCc QGI QHn Qvq Qap QbB0 QvN Qci Qax Qaa Qe8 QdW QG QJ Qao Qaf QN QT QQ QaO Qnf QbX QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(YaG byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=Yyu f||
bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>YRs isW1(QgC.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->YoO r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Ypw:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YfGO input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YeTB ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YeTD isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y8O isW1 wreq1 spT _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)Ypw(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydzg r Batch)).
- exact(Ydzi r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en(rootS r)
signature_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Ydzj r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YeTE s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YFi s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yjn de)as[offset|]eqn:Place.
-- assert(Descendant:reached(QgC.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YeTC caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YXF.
pose proof(Ye03 r scratchStart en Batch(proj1 Map)Ypw
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(Yeq _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcF s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(YiB a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(YiB a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfGN input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(YiB a(memory s a))Fits Own).
Qed.
End QbB1.

Module QbB2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzt QaK Qak QaB Qcb Qae QaS QqO QiA Qah ProtectedGlobal Qqh QN QT QJ QrR.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YfGP(g:fmap mlstring(panSem.v 64)):Prop:=
exists gamma exponents,
FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\
FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\
gamma<>n2w 0/\w2n gamma+384<=scratchStart/\w2n exponents+352<=scratchStart.

Definition YfGQ {F}(s:state 64 F):Prop:=YfGP(globals s).
Definition YfGR:=[strlit "bn_gamma";strlit "bn_expw"].

Definition YfGS:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].

Local Abbreviation bn_initializer:=(Yh guestFn_bn254_init).
Local Definition YfGT:exp 64:=
Cmp NotEqual(Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition YfGU:prog 64:=If YfGT(panLang.Return(Const(n2w 0)))panLang.Skip.

Local Definition YfGV key left right:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition YfGW:=YfGV(strlit "bn_gamma")6 64.
Local Definition YfGX:=YfGV(strlit "bn_expw")44 8.
Local Definition YfGY:prog 64:=
match bn_initializer with Seq _(Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition YfGZ:=after_stores 12 YfGY.
Local Definition YfGa:prog 64:=
match YfGZ with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:
bn_initializer=Seq YfGU(Seq YfGW YfGY) /\
YfGZ=Seq YfGX YfGa.
Proof. split;reflexivity. Qed.

Local Lemma YfGb {F}(s:state 64 F)gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->
eval s YfGT=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold YfGT;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=
Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.

Local Lemma YfGc {F}(s:state 64 F)gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(YfGU,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn YfGU);cbn[YfGU evaluate_body].
rewrite(YfGb s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test;
[apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.

Theorem YfGd {F}(s:state 64 F)gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(YfGc s gamma Pointer Nonzero);reflexivity.
Qed.

Local Lemma YfGe {F}(s:state 64 F)key e n:
eval s e=Some(ValWord(n2w n)) ->
evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=
evaluate(Ylk key n,s).
Proof.
intro Exact;unfold Ylk.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.

Local Lemma YfGf {F} n p(s t:state 64 F)ret:
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en,globals en=globals s/\code en=code s/\
evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Tail).
destruct(IH _ _ Tail)as(en&Globals&Code&Rest).
exists en;split;[rewrite Globals;exact(proj2(Ybj _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.

Theorem YfGg {F}(s t:state 64 F)hp ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
sourceBase<=w2n hp<=w2n Yz ->
evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->
YfGQ t.
Proof.
intros Code Zero Heap(Low&High)Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn YfGU)in Run;cbn[YfGU evaluate_body]in Run.
rewrite(YfGb s(n2w 0)Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(YaD YfGW YfGY s t ret eq_refl Run)as(u&GAllocate&Gamma).
unfold YfGW,YfGV in GAllocate;
rewrite(YfGe s(strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)])384 eq_refl)in GAllocate.
destruct(Ysj s u(strlit "bn_gamma")384 hp Code Heap High
ltac:(vm_compute;reflexivity)GAllocate)as(Grow&NextLimit&_&GGlobals).
set(next:=Yab hp(n2w 384))in*.
destruct(YfGf 12 YfGY u t ret Gamma)as(v&Before&CodeBefore&Exp).
change(evaluate(YfGZ,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(YaD YfGX YfGa v t ret eq_refl Exp)as(w&EAllocate&End).
unfold YfGX,YfGV in EAllocate;
rewrite(YfGe v(strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)])352 eq_refl)in EAllocate.
assert(Cv:code v=Yi).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(Ysj v w(strlit "bn_expw")352 next Cv NextHeap NextLimit
ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom&ExpLimit&_&ExpGlobals).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(Yap _ _(Yb2C _) (YfGa,w)Cw
ltac:(vm_compute;reflexivity)_ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(Yap _ _(Yb2C _) (YfGa,w)Cw
ltac:(vm_compute;reflexivity)_ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n Yz)with scratchStart in*.
split.
+intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.

Lemma YfGh {F}(s:state 64 F)p t:
YfGQ s ->child_run bn_initializer s p t ->
YbL6 YfGR p/\YfGQ t.
Proof.
intros Live Step;pose proof Live as(gamma&exponents&G&E&NZ&B&C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(YfGU,s)=(None,_)|-_=>
rewrite(YfGc s gamma G NZ)in Run;discriminate Run end.
Qed.
End QbB2.

Module QbB3.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qah QrR Qbu Qcs QJ Qao Qaf QN Qa2.

Open Scope N_scope.

Section GuardedGlobals.
Context {F:Type} (keys:list mlstring) (valid:fmap mlstring(panSem.v 64) ->Prop).
Hypothesis agrees:forall g h,
(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.

Variable guarded:prog 64 ->Prop.
Hypothesis Yb8e:forall p(s:state 64 F),
guarded p ->YXm valid 0 p s.
Hypothesis guarded_child:forall p(s:state 64 F)q u,
guarded p ->valid(globals s) ->child_run p s q u ->
YbL6 keys q/\ valid(globals u).
Hypothesis checked_entry:forall(s:state 64 F)f args body ls rt,
code s=Yi ->QJ.entry_call s f args body ls rt ->
guarded body \/YbL6 keys body.

Local Definition screened p:=guarded p \/YbL6 keys p.
Local Opaque evaluate Yi.

Local Lemma YfGi p(s:state 64 F)q u:
YbL6 keys p ->lchild p s q u ->YbL6 keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.

Local Lemma checked_child p(s:state 64 F)q u:
code s=Yi ->YbL6 keys p ->child_run p s q u ->screened q.
Proof.
intros Code Check Step.
destruct(YdOJ p s q u Step)as[Local|(f&args&ls&rt&_&Entry& ->)].
- right;exact(YfGi p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.

Local Lemma YfGj(x:prog 64*state 64 F) :
code(snd x)=Yi ->screened(fst x) ->YXm valid 0(fst x) (snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code[Guard|Check];[exact(Yb8e p s Guard)|].
refine(YbLB keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=Yi).
{ exact(YP p s Code q u(reached_child _ _ _ _ _ _(reached_root p s)Step)). }
exact(IH(q,u)(YL9 _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.

Theorem YfGk root(start:state 64 F) :
code start=Yi ->YbL6 keys root ->valid(globals start) ->
forall p s,reached root start p s ->valid(globals s).
Proof.
intros Code Check First p s Route.
assert(Each:screened p/\ valid(globals s)).
{ induction Route as[|a en b out Route[Safe Live]Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+assert(Ce:code en=Yi)by exact(YP _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->YXm valid 0 q u).
{ intros q u Edge.
pose proof(YP _ _ Code _ _(reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(YfGj(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
*exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)Live).
*exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2
ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)Live).
*exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live).
*exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End QbB3.

Module QbB4.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB2 QbB3 QrR Qah QoO QN QT QJ Qaf Qq2 Qos Qjp Qvt QjX QbK Qav Qae QQ Qbl QcT Qp8 Qay Qam Qau QG Qaj Qaa QiA QqO.

Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation init_body:= (Yh guestFn_bn254_init).
Local Definition YfGl:=strlit "bn254_init".

Local Definition YfGm p:=
keeps_key(strlit "bn_gamma") (fun _=>true)p&&
keeps_key(strlit "bn_expw") (fun _=>true)p.
Local Definition YfGn(e:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst e=YfGl) ||YfGm(fst(snd(snd e))).
Local Example bn_entries_checked:
forallb YfGn(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:
FLOOKUP Yi YfGl=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Local Lemma YfGo p:YfGm p=true ->YbL6 YfGR p.
Proof.
unfold YfGm,YfGR;rewrite andb_true_iff;intros[A B]k[<-|[<-|[]]];assumption.
Qed.

Local Lemma YfGp {F}(s:state 64 F)f args body ls rt:
code s=Yi ->QJ.entry_call s f args body ls rt ->
body=init_body \/YbL6 YfGR body.
Proof.
intros Code(vs&Args&Lookup&Tick).
destruct(bool_decide(f=YfGl))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(Yai _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _
(QoO.guest_table_in _ _ Decl))as Check.
unfold YfGn in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(YfGo _ Check).
Qed.

Local Lemma YfGq g h:
(forall k,In k YfGR ->FLOOKUP h k=FLOOKUP g k) ->
YfGP g ->YfGP h.
Proof.
intros Same(gamma&exponents&G&E&NZ&B&C).
exists gamma,exponents;rewrite(Same(strlit "bn_gamma")),(Same(strlit "bn_expw"))by(cbn[YfGR In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.

Lemma YfGr {F}(s:state 64 F):
YfGQ s ->
evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma&exponents&G&E&NZ&B&C).
exact(YfGd s gamma G NZ).
Qed.

Theorem YfGs {F} p(s:state 64 F):
code s=Yi ->YfGm p=true ->YfGQ s ->
forall q t,reached p s q t ->YfGQ t.
Proof.
intros Code Check First.
refine(YfGk YfGR YfGP YfGq
(fun body=>body=init_body)_ _ YfGp p s Code(YfGo _ Check)First).
- intros body en ->r out Run _ _ Live.
rewrite(YfGr en Live)in Run;injection Run as<- <-;exact Live.
- intros body en q out ->Live Step;exact(YfGh en q out Live Step).
Qed.

Local Definition YfGt:=fst(split_sequence 7 Yo7).
Local Definition YfGu:=fst(split_sequence 6 YnD).
Local Definition YfGv:prog 64:=panLang.Call(Some(None,None))YfGl[].
Local Definition YfGw:=snd(split_sequence 8 Yo7).

Local Definition YfGx f:=YPk f&&negb(bool_decide(f=YfGl)).
Local Example bn_cold_closed:
forallb(Qah.entry_ok(strlit "bn_gamma")YfGx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example bn_startup_checked:
init_spine YLI YPk 8 Yo7=true/\
arena_check Yy0 YfGu=true/\
keeps_key(strlit "bn_gamma")YfGx YfGt=true/\
YfGm YfGw=true/\
declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque YfGt YfGu YfGw.

Local Lemma YfGy {F} a b(s t:state 64 F):
evaluate(Seq a b,s)=(None,t) ->
exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.

Local Transparent YfGt YfGu.
Local Lemma YfGz {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
evaluate(fst(split_sequence 8 Yo7),s)=(None,t) ->
YfGQ t.
Proof.
intros Map Base Zero Boot.
pose proof(Ya0i 7(fst(split_sequence 8 Yo7))s)as Split.
change(evaluate(fst(split_sequence 8 Yo7),s)=
evaluate(Seq YfGt(Seq YfGv panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(YfGy _ _ _ _ Boot)as(en&Prefix&Rest).
destruct(YfGy _ _ _ _ Rest)as(done&Init&End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as<-.
pose proof(YQ _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_&ArenaCheck&KeepGamma&_&_).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(Yap _ _ bn_cold_closed(YfGt,s) (proj1 Map)KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:Y8 en).
{ change(evaluate(Seq YfX YfGu,s)=(None,en))in Prefix.
destruct(YfGy _ _ _ _ Prefix)as(mid&Mem&Tail).
exact(YvZ Yy0 YIj _ ArenaCheck
mid en None(YQ _ _ _ _ Mem Map)(YxV s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp&fp&sp& (Heap&_&_) & (Low&High&_)).
destruct(YbC _ _ _ _ _ Init Logic.I)
as(vs&body&ls&sh&value&out&Args&Lookup&Return&_& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 At)bn_init_decl Lookup)as ->.
exact(YfGg(set_locals ls(dec_clock en))out hp value
(proj1 At)Gamma Heap(conj Low High)Return).
Qed.

Local Transparent Yi YfGw.
Theorem YfH0 input ctxt initial k site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YLI site=true ->
forall p t,reached site caller p t ->YfGQ t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YR guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yae _ _ _ Decls).
destruct bn_startup_checked as(Spine&_&_&Safe&CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(Ybeb(strlit "bn_gamma")(n2w 0)guestAst _ initial false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&used&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs&Args&Lookup&Tick);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybcx YLI YPk 8 Yo7 main site caller
(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)
as(ready&Boot&At).
change(reached YfGw ready site caller)in At.
pose proof(YfGz main ready Map Base Zero Boot)as Rooms.
pose proof(YQ _ _ _ _ Boot(Map:mapped main))as Ready.
exact(YfGs YfGw ready(proj1 Ready)Safe Rooms p t
(Yn _ _ _ _ _ _ At Tail)).
Qed.

Lemma bn_workspace_okG {F}(s:state 64 F):
YfGQ s ->okG scratchStart YfGS s.
Proof.
intros(gamma&exponents&G&E&NZ&B&C)key size ptr Member Bind.
cbn[YfGS In]in Member;destruct Member as[Eq|[Eq|[]]];
injection Eq as<- <-.
- rewrite G in Bind;injection Bind as<-;exact B.
- rewrite E in Bind;injection Bind as<-;exact C.
Qed.
End QbB4.

Module QbB5.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QbB2 QbB4 Q79 QH4 Qos QqO QiA QgC QG QJ Qaf Qao QN QT Qaa QQ Qae Qad Qci.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma batch5_portable r:In r closed5 ->YoO r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Local Example batch5_keeps_statics:
forallb(fun r=>root_keeps(QgC.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfH1 input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en/\
(forall y sh args0 tail s,reached(QgC.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,Yo s hp/\w2n hp<=scratchStart) /\
(forall p s,reached(QgC.bodyof r)en p s ->
YfGQ s/\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YLI site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply Yn;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(YfH0 input ctxt initial k site caller Decls Visit Mark p s FromCaller)
as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart(QgC.bodyof r)en(proj1 Map)
(proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++YfGS)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.

Theorem YfH2 input ctxt initial k site caller p s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YLI site=true ->
reached site caller p s ->YN p(strlit "bn254_init")args ->
code s=Yi ->QJ.entry_call s(strlit "bn254_init")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(YfH0 input ctxt initial k site caller
Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qci.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(Yh guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(YfGr _ Warm)in Run;injection Run as<- <-;reflexivity.
Qed.
End QbB5.

Module Q96.
Import QLR.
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
Import SourceSemantics Parameters.
Import Q79 QgC QvP Qxu QiA QDH QbB5 Qos QCc QFV QGI QHn Qm6 Qvq Qap QG QJ Qao Qaf QN QT Qaa QQ QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=Yyu f||
bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>YRs isWB
(QgC.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->YoO r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Ypw:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
Yn6 a s body ls.

Theorem YfH3 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YeTB ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(QgC.bodyof r)en p s ->
YN p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YLI site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfH1 input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(QgC.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(YeTD isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(QgC.bodyof r)en[] [] (proj1 Map)Ypw(N.le_refl _)Heap
(YfGF r Batch)Room(okH5 _ _)(sok5 _)(YfGG)).
- exact(YfGH r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isWB(QgC.bodyof r)en nSB
pairing_helper b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGI r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YeTE s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfH2 input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfGI r scratchStart en Batch(proj1 Map)Ypw(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydh s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Q96.

Module QbB6.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6U QB7 Qav QQ QU QN QT Qa3X Qa2b QY Qd9.

Open Scope N_scope.
Local Opaque evaluate.

Definition YfH4 {F}(s:state 64 F)key:Prop:=
exists base,Ya s key base/\Yb2q base.




Theorem YfH5 {F}(s t:state 64 F)dst shift degree ret a:
code s=Yi ->
Ya s(strlit "a")dst ->Ya s(strlit "s")(n2w shift) ->
Ya s(strlit "db")(n2w degree) ->shift+degree<13 ->
w2n dst+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(YaiP s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold YaUN;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite YvQ in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.

Import Qa3b Qa3W Qa0 QaP QaK Qgv Qbg QcD Qag Qbc QaD.

Local Ltac array_name:=cbn[YPZ map In];auto 8.

Theorem YfH6 {F}(s t:state 64 F):
code s=Yi ->
(forall key,In key YPZ ->YfH4 s key) ->
evaluate(Yaij,s)=(None,t) ->
forall key,In key YPZ ->YfH4 t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a&R0&A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b&R1&B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x&S0&X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y&S1&Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp&Tmp&T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q&Q&Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_&Bound&_);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Yain s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)
as(R0' &R1' &S0' &S1' &Tmp' &_).
assert(Q':Ya t(strlit "q")q).
{ unfold Ya;rewrite(Ybk(strlit "q")Yaij eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[YPZ map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.

Theorem YfH7 {F}(s t:state 64 F)tmp a:
code s=Yi ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Yaij,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(Ya4 _ _ _ _ Run)as(v&Copy&Decl).
destruct(YdU _ _ _ _ _ _ Decl)as(j&z& [= <-] &Tail& ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(Ya4 _ _ _ _ Tail)as(u&Loop&Swap).
destruct(Qgv.copy_call_range s v
(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416
Code Tmp eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)
Copy)as(Locals&Copied).
assert(TmpStart:Ya entry(strlit "tmp")tmp).
{ unfold entry,Ya;cbn[set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(Ydk _(@Yg5 F)
YaiH eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->YaUN tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite YvQ in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(YaiW entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End QbB6.

Module QbB7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qa6U Qp8 QiA Qxu QU QT QN Qci QbB6 Qax Qvq QGI QfI Qm6 QDt QJ QmZ SiteEm Qnf Qbu.

Open Scope N_scope.
Local Opaque evaluate.

Definition YfH8:=fst(split_sequence 9 Yb2x).
Definition YfH9:=
match snd(split_sequence 9 Yb2x)with Seq p _=>p|_=>panLang.Skip end.
Definition YfHA:=
match snd(split_sequence 9 Yb2x)with Seq _ p=>p|_=>panLang.Skip end.

Lemma YfHB {F}(s:state 64 F):
evaluate(Yb2x,s)=
evaluate(Seq YfH8(Seq YfH9 YfHA),s).
Proof. exact(Ya0i 9 Yb2x s). Qed.

Local Definition YfHC:renv:=(strlit "d",384)::map(fun x=>(x,416))YPZ.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition YfHD f args:=
if arithmetic_function 20 f then Some[]else wreq1 f args.
Local Definition YfHE f:bool:=arithmetic_function 20 f||
memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition YfHF f:=negb(bool_decide(f=strlit "alloc")).
Local Definition YfHG p:bool:=
match p with Store dst _=>match Yjn dst with Some _=>false|None=>true end|_=>true end.

Local Definition YfHH p:bool:=
chk summarized YfHD no_span ordinary[] []YfHC[]p&&
forallb YfHE(Qci.callees p) &&
forallb YfHF(Qci.callees p) &&
forallb(fun q=>YeSf q&&YfHG q)(Qci.subs p) &&
Ypk p.
Local Example inverse_prefix_checked:YfHH YfH8=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:YfHH YfHA=true.
Proof. vm_compute;reflexivity. Qed.

Import Qa2 QdZ Qao Qaf QFV QbX Qag.

Local Opaque Yi YfH8 YfHA.

Local Lemma YfHI {F}(s:state 64 F)out:
(forall key,In key YPZ ->YfH4 s key) ->
Ya s(strlit "d")out ->w2n out+384<=scratchStart ->
okH scratchStart YfHC s.
Proof.
intros Rooms D Output key size ptr[Item|Item]Read.
- injection Item as<- <-;unfold Ya in D;rewrite D in Read;injection Read as<-;exact Output.
- apply in_map_iff in Item as(name&Eq&Member).
injection Eq as<- <-.
destruct(Rooms name Member)as(base&Has&_&Fits&_).
unfold Ya in Has;rewrite Has in Read;injection Read as<-;exact Fits.
Qed.

Local Example Ypw:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Lemma YfHJ {F} root(start:state 64 F)a:
code start=Yi ->YfHH root=true ->
okH scratchStart YfHC start ->scratchStart<=w2n a ->
YeSg a root start.
Proof.
intros Code Check Input Above.
unfold YfHH in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body&Calls) &NoAlloc) &Sites) &Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof Ypw;lia).
assert(Alloc:forall y sh args tail s,
lreach root start(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(YJU root(DecCall y sh(strlit "alloc")args tail)
(strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart[]s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok[]start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->
exists se env ix,chk summarized YfHD no_span ordinary[]se env ix p=true/\
okH scratchStart env s/\okIx ix s/\sok se s).
{ intros p s At.
exact(YdjC summarized YfHD no_span ordinary[]scratchStart root start
Code Hd(N.le_refl _)Alloc Globals[]YfHC[]p s
Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,
lreach root start(fst x)(snd x) ->YeSg a(fst x)(snd x)).
{ induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=Yi)by exact(Yc2 root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers&Ordinary).
destruct(ReachedCheck p s At)as(se&env&ix&Valid&Room&Indices&Shapes).
refine(YeSh a p s
(Y1G _ _ _ _ Code Writes(Yac _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+intros dst v Address Value.
cbn[YfHG]in Ordinary;destruct(Yjn e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply YXF.
exact(N.le_trans _ _ _
(YdjD summarized YfHD no_span ordinary[]scratchStart se env ix e e0
s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(YdjE summarized YfHD no_span ordinary[]scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(YL9 _ _ _ _(Yvb _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(YJU _ _ _ _ Member Here))as Known.
unfold YfHE in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+intros r t Eval _.
destruct Entry as(vs&Args&Lookup&Tick);rewrite Cs in Lookup.
pose proof(@Yta F 20 f Arithmetic vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+change(memb f(map strlit["memzero";"memcpy";"heap_release"])=true)in Known;apply Yri in Known.
destruct(YdjG summarized YfHD no_span ordinary[]scratchStart env ix f args s
Hd(YdjF summarized YfHD no_span ordinary[]se env ix p f args Valid Here)
eq_refl Room Indices(Globals _ _ At))as(rs&Need&Fits).
unfold YfHD in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
*apply(YFi s _ args body ls rt a Cs Entry).
exact(YdkE s args body ls rt scratchStart rs Cs Entry
Need Fits Ypw a Above).
*apply(YFi s _ args body ls rt a Cs Entry).
exact(YdkF s args body ls rt scratchStart rs Cs Entry
Need Fits Ypw a Above).
*intros r t Eval _.
exact(YeSz s t(strlit "heap_release")args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.

Theorem YfHK {F} p(s:state 64 F)out a:
p=YfH8 \/p=YfHA ->
code s=Yi ->
(forall key,In key YPZ ->YfH4 s key) ->
Ya s(strlit "d")out ->w2n out+384<=scratchStart ->
scratchStart<=w2n a ->
YeSg a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:YfHH p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(YfHJ p s a Code Check(YfHI s out Rooms D Out)Above).
Qed.
End QbB7.

Module QbB8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters SourceSemantics.
Import QTZ Qa2v QTY QaD Qa0 QeY Qa21 Qa2i QfI QcD Qag Qvk QaK QU QT QN Qd9 Qa2d QbB6 Qa6U QB7 QQ QaP Qhm QTP QTX Qa2b QcK Qa6 Qa3a.
Import extra.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YfHL {F} name sh f es p(s t:state 64 F)r:
resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->
exists vs b ls rt val z u,
extra.OPT_MMAP(eval s)es=Some vs/\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\
evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\
t=YcQ s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];
try solve[intros[= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros[= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.

Local Lemma YfHM v:shape_of v=Yg9 ->exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=Yg9)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.

Local Lemma YfHN {F}(s t:state 64 F)q d n cf x a:
Ya s(strlit "q")q ->Ya s(strlit "d0")(n2w d) ->
Ya s(strlit "d1")(n2w n) ->n<=d<13 ->
FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->
w2n q+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Store YaVW(Var Local(strlit "cf")),s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Q D Nn Bound V(w0&w1&w2&w3& -> &Num)Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVW=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[YaVW YaVV eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=
Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(YaSu s t YaVW(Var Local(strlit "cf"))
q(32*(d-n))w0 w1 w2 w3 At V StoreRun a).
assert(Apart:YaUN q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite YvQ in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite<-N.add_assoc.
repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.

Local Lemma YfHO {F}(s t:state 64 F)base:
code s=Yi ->Ya s(strlit "r0")base ->Yyz s base ->
evaluate(YaVN(strlit "r0"),s)=(None,t) ->
exists fuel,YaX8 t base fuel.
Proof.
intros Code Base Access Run.
destruct(YaVP s t _ base Code Base Access Run)as(v&Locals&Mem&Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> &_)|(d&D& -> &_&Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold YVv,Ytr in*;rewrite Mem;exact Above.
Qed.

Theorem YfHP {F}(s t:state 64 F)dst src qb d n a:
mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->
Ya s(strlit "d1")(n2w n) ->n<=d<13 ->
Yb2q dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(division_iteration,s)=(None,t) ->
memory t a=memory s a/\exists fuel,YaX8 t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(YdU _ _ _ _ _ _ Run)as(top&lead&_&Bind& ->).
set(st:=set_var(strlit "top")top s)in*.
destruct(YfHL _ _ _ _ _ _ _ None Logic.I Bind)
as(vs&body&ls&rt&cf&z&finish&Args&Lookup&Mul&Shape&Tail& ->).
destruct(YfHM cf Shape)as(x&Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Lookup
(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya4 _ _ _ _ Tail)as(mid&StoreRun&Rest).
assert(Locals:Ya sc(strlit "q")qb/\Ya sc(strlit "d0")(n2w d) /\
Ya sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc&Dc&Nc&Cf).
pose proof(YfHN sc mid qb d n cf x a Qc Dc Nc Degree Cf Number
Qroom Above StoreRun)as StoreMemory.
destruct(QaK.Ybj _ _ _ _ StoreRun)as(Lm&_).
assert(Cm:code mid=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:Ya mid(strlit "r0")dst/\Ya mid(strlit "r1")src/\
Ya mid(strlit "d0")(n2w d) /\Ya mid(strlit "d1")(n2w n) /\
YoC mid(strlit "cf")x).
{ unfold Ya,YoC;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0&M1&Md&Mn&Mx).
destruct(Ya4 _ _ _ _ Rest)as(u&Reduce&Scan).
destruct(YaVR mid u dst src d n x Cm M0 M1 Md Mn(proj1 Degree)Mx Reduce)
as(en&last&ret&SubArgs&Db&EnMem&Sub&UMem&UL).
destruct SubArgs as(EnCode&EnDst&_&Sh&_).
pose proof(YfH5 en last dst(d-n)n ret a EnCode EnDst Sh Db
ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:Ya u(strlit "r0")dst)by(unfold Ya;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(YQ _ _ _ _ Reduce(YQ _ _ _ _ StoreRun
(YQ _ _ _ _ Mul Map))). }
pose proof(Yb2r u dst Um Room)as Access.
destruct(YfHO u finish dst(proj1 Um)U0 Access Scan)as(fuel&Index).
destruct(YaVP u finish _ dst(proj1 Um)U0 Access Scan)as(_&_&Scanned&_).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree&Cap&Rank&Word&TailZero)].
+left;destruct Neg as(-> &Word);split;[reflexivity|].
apply YcJ;[discriminate|apply YcJ;[discriminate|exact Word]].
+right;exists degree;repeat split;try assumption.
apply YcJ;[discriminate|apply YcJ;[discriminate|exact Word]].
Qed.

Import QmZ.

Lemma YfHQ {F} g body P(s t:state 64 F)a:
(forall(u v:state 64 F)flag r,
P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(body,dec_clock u)=(r,v) ->
resumes r ->P v/\memory v a=memory u a) ->
P s ->evaluate(While g body,s)=(None,t) ->
P t/\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as<-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as<-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next&Mem).
all:rewrite<-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.

Lemma YfHR {F}(s t:state 64 F):
(forall key,In key YPZ ->YfH4 s key) ->
evaluate(While YQf division_iteration,s)=(None,t) ->
forall key,In key YPZ ->YfH4 t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base&Bound&Span).
assert(Check:framed key(While YQf division_iteration)=true).
{ cbn[YPZ map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
reflexivity. }
exists base;split;[|exact Span].
unfold Ya in*;rewrite(Ybk key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.


Definition YfHS {F}(s:state 64 F):Prop:=
Ya s(strlit "d0")(n2w 0-n2w 1)%w \/
exists d,d<13/\Ya s(strlit "d0")(n2w d).

Local Lemma YfHT {F}(s:state 64 F)n flag:
n<13 ->YfHS s ->Ya s(strlit "d1")(n2w n) ->
eval s YQf=Some(ValWord flag) ->flag<>n2w 0 ->
exists d,n<=d<13/\Ya s(strlit "d0")(n2w d).
Proof.
intros N[Neg|(d&D&Word)]Nn Guard Nonzero.
- rewrite(Yaig s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(Yaif s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.

Local Lemma YfHU {F}(s:state 64 F)dst fuel:
YaX8 s dst fuel ->YfHS s.
Proof. intros[(_&Word)|(d&D&_&Word&_)];[left;exact Word|right;exists d;auto]. Qed.

Theorem YfHV {F}(s t:state 64 F)dst src qb n a:
mapped s ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "q")qb ->Ya s(strlit "d1")(n2w n) ->
n<13 ->YfHS s ->Yb2q dst ->
w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(While YQf division_iteration,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u/\Ya u(strlit "r0")dst/\
Ya u(strlit "r1")src/\Ya u(strlit "q")qb/\
Ya u(strlit "d1")(n2w n) /\YfHS u).
refine(proj2(YfHQ _ _ P s t a _(conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r(M&Dr&Sr&Qr&Nr&I)G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;
exact(False_rect _(Yio division_iteration eq_refl(dec_clock u)v _ Body)). }
subst r.
destruct(YfHT u n flag N I Nr G Active)as(d&Degree&D).
destruct(YfHP(dec_clock u)v dst src qb d n a
M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem& (fuel&New)).
refine(conj(conj(YQ _ _ _ _ Body M)_)Mem).
unfold Ya in*;repeat split;try exact(YfHU v dst fuel New);
match goal with|-FLOOKUP _ ?key=_=>
rewrite(Ybk key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End QbB8.

Module QbB9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6Y Qa6E Qa3d Qa6A Qa6W Qa6X Qa3b QbB8 QbB6 QbB7 Qa6U QB7 QTZ QQt QaP QU QN QT QQ QTY QaD Qa0 Qig QeY QfI QaD7 Qag QcD QbX QaK QTP Qay.
Import extra.

Open Scope N_scope.
Local Opaque evaluate.

Definition Y5q {F}(s:state 64 F)out:Prop:=
Ya s(strlit "d")out/\forall key,In key YPZ ->YfH4 s key.
Local Definition YfHW key:=key=strlit "d" \/In key YPZ.

Local Ltac array_name:=cbn[YPZ map In];auto 8.
Local Definition YfHX key:bool:=
existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::YPZ).
Local Lemma YfHY key:YfHX key=false ->~YfHW key.
Proof.
intros Absent Member.
assert(Yes:YfHX key=true).
{ unfold YfHX;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply YfHY;vm_compute;reflexivity.

Local Lemma YfHZ {F}(s t:state 64 F)out:
Y5q s out ->
(forall key,YfHW key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
Y5q t out.
Proof.
intros(D&Rooms)Same;split.
- unfold Ya in*;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base&Word&Room).
exists base;split;[|exact Room];unfold Ya in*;rewrite Same by(right;exact Member);exact Word.
Qed.

Local Lemma YfHa {F}(s u:state 64 F)out key value:
~YfHW key ->Y5q s out ->
Y5q(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(YfHZ s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Lemma YfHb {F}(s t:state 64 F)out key:
~YfHW key ->Y5q t out ->Y5q(YcQ s t key)out.
Proof.
intros Temp Slots;apply(YfHZ t _ out Slots);intros k K.
cbn[YcQ set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Example degree_decl:
FLOOKUP Yi(strlit "fq_poly_deg")=
Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma YfHc {F} key src tail(s t:state 64 F)base r:
mapped s ->Ya s src base ->Yb2q base ->resumes r ->
evaluate(Yb3I key src tail,s)=(r,t) ->
exists v en finish,YaVO s base v/\memory en=memory s/\mapped en/\
locals en=locals s|+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=YcQ s finish key/\
(forall out,~YfHW key ->Y5q s out ->Y5q en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(YfHL _ _ _ _ _ _ _ r Flow Run)
as(vs&body&ls&rt&val&z&finish&Args&Lookup&Read&_&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(Yb2r s base Map Room)as Access.
pose proof(YaVL callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst(@YSG F _(Yta 2)
(Yh guestFn_fq_poly_deg)eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(YQ _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(YfHa s z out key val Temp Locals).
Qed.

Local Lemma YfHd {F}(s t:state 64 F)r:
evaluate(Yb3K,s)=(r,t) ->r=None/\t=s \/r=Some panSem.Break/\t=s \/~resumes r.
Proof.
unfold Yb3K;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];
intros[= <- <-];auto.
Qed.

Local Lemma YfHe {F}(s t:state 64 F)q a:
code s=Yi ->Ya s(strlit "q")q ->Yb2q q ->
scratchStart<=w2n a ->evaluate(Yb3C,s)=(None,t) ->
locals t=locals s/\memory t a=memory s a.
Proof.
intros Code Q(_&Room&Align)Above Run.
destruct(YbC _ _ _ _ _ Run Logic.I)
as(vs&body&ls&rt&val&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as<-.
destruct(Y4L s z 416 q body ls rt val ltac:(vm_compute;reflexivity)
eq_refl Code Look Align ltac:(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.

Local Lemma YfHf {F}(s t:state 64 F)out n a:
mapped s ->Y5q s out ->Ya s(strlit "d1")(n2w n) ->
n<13 ->YfHS s ->scratchStart<=w2n a ->
evaluate(YKa,s)=(None,t) ->
Y5q t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(Ya4 _ _ _ _ Run)as(u&Div&Rot).
destruct Slots as(D&Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst&R0&Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src&R1&Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q&Q&Qroom).
pose proof(YfHV s u dst src q n a Map R0 R1 Q D1 Cap Index Dst
(proj1(proj2 Qroom))Above Div)as Division.
pose proof(YfHR s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp&Tmp&TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(YfH7 u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _(YfH6 u t Cu U Rot))(eq_trans Rotation Division)).
unfold Ya in*.
rewrite(Ybk(strlit "d")Yaij eq_refl _ _ _ Rot Logic.I).
rewrite(Ybk(strlit "d") (While YQf division_iteration)eq_refl _ _ _ Div Logic.I).
exact D.
Qed.

Local Lemma YfHg {F}(s t:state 64 F)out n a:
mapped s ->Y5q s out ->Ya s(strlit "d1")(n2w n) ->
n<13 ->YfHS s ->scratchStart<=w2n a ->
evaluate(Yb38,s)=(None,t) ->
Y5q t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(YdU _ _ _ _ _ _ Run)as(lead&v&_&Bind& ->).
set(with_lead:=set_var(strlit "lead")lead s)in*.
destruct(Yhk _ _ _ _ _ _ _ Bind)
as(vs&body&ls&rt&inv&z&finish&_&Lookup&Read&Tail& ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=
Some([(strlit "a",Yg9)],(Yh guestFn_fq_inv,Yg9))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst(@YSG F _(Yta 9)
(Yh guestFn_fq_inv)inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(MapE:mapped en)by exact(YQ _ _ _ _ Read Map).
assert(SlotsE:Y5q en out).
{ refine(YfHa with_lead z out(strlit "linv")inv _ _).
- missing_inverse_key.
- exact(YfHa s s out(strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:Ya en(strlit "d1")(n2w n)).
{ unfold en,with_lead,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:YfHS en).
{ unfold YfHS,Ya in*;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(YfHf en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)
as(Final&Rotate).
split.
- apply YfHb;[missing_inverse_key|].
apply YfHb;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Local Lemma YfHh {F}(s t:state 64 F)out n a:
mapped s ->Y5q s out ->Ya s(strlit "d1")(n2w n) ->
n<13 ->scratchStart<=w2n a ->evaluate(Yb3L,s)=(None,t) ->
Y5q t out/\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst&Dst&Room).
destruct(YfHc _ _ _ s t dst None Map Dst Room Logic.I Run)
as(v&en&final&Degree&Mem&MapE&Locals&Tail& -> &SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(Ya4 _ _ _ _ Tail)as(u&Clear&Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q&Q&Qroom).
destruct(YfHe en u q a(proj1 MapE)Q Qroom Above Clear)as(Lu&Low).
assert(Counter:YfHS u).
{ unfold YfHS,Ya;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> &_)|(d&D& -> &_)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:Ya u(strlit "d1")(n2w n)).
{ unfold Ya in*;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:Y5q u out).
{ apply(YfHZ en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(YfHg u final out n a
(YQ _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done&Rest).
split;[apply YfHb;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.

Theorem YfHi {F}(s t:state 64 F)r out a:
mapped s ->Y5q s out ->scratchStart<=w2n a ->
evaluate(YD6,s)=(r,t) ->resumes r ->
Y5q t out/\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base&Ptr&Room).
rewrite pass_scan_shape in Run.
destruct(YfHc _ _ _ s t base r Map Ptr Room Flow Run)
as(v&en&finish&Degree&Mem&MapE&Locals&Tail& -> &SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:Y5q finish out/\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(Yb3K,en))as[guard u]eqn:Guard.
destruct(YfHd en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(Ybg3 Yb3L eq_refl _ _ Tail)).
- exact(False_rect _(Yb02 _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> &_)|(n&Cap& -> &_)].
+exact(False_rect _(Yb3M en en Word Guard)).
+exact(YfHh en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as<- <-;auto.
- destruct guard;[injection Tail as<- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final&Kept).
split;[apply YfHb;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.

Theorem YfHj {F}(s t:state 64 F)out a:
mapped s ->Y5q s out ->scratchStart<=w2n a ->
evaluate(YMk,s)=(None,t) ->
Y5q t out/\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall(u v:state 64 F)flag r,mapped u/\Y5q u out ->
eval u YazJ=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(YD6,dec_clock u)=(r,v) ->resumes r ->
(mapped v/\Y5q v out) /\memory v a=memory u a).
{ intros u v flag r(M&Slots)_ _ Body Flow.
destruct(YfHi(dec_clock u)v r out a M Slots Above Body Flow)as(Next&Mem).
exact(conj(conj(YQ _ _ _ _ Body M)Next)Mem). }
destruct(YfHQ YazJ YD6
(fun u=>mapped u/\Y5q u out)s t a Step(conj Map Locals)Run)
as((_&Slots) &Keep);exact(conj Slots Keep).
Qed.
End QbB9.

Module QbBA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6U QB7 QbB6 Qdy Qcv Qae QbJ QQ QU QN QT QaD.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma YfHk {F} key sh f args tail(s t:state 64 F)ret:
evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->
exists vs body ls rt v z finish,
extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(body,(ls,rt)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\
t=YcQ s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.

Local Example alloc_decl:FLOOKUP Yi(strlit "alloc")=
Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Definition YfHl {F}(s:state 64 F)hp i:Prop:=
mapped s/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(Y0z hp i)) /\
Ytn(Y0z hp i) /\w2n(Y0z hp i)=w2n hp+416*i.

Local Lemma YfHm {F}(s t:state 64 F)hp i body ls rt val key:
YfHl s hp i ->
lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let en:=set_var key val(set_locals(locals s)t)in
val=ValWord(Y0z hp i) /\YfHl en hp(i+1) /\memory en=memory s.
Proof.
intros(Map&Ptr& (Low&High&Align) &Offset)Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(Yd1 _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(YdT(set_locals ls(dec_clock s))t(n2w 416)val Code Arg Run)
as(old&Old&Room&Fit&Value&Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as<-.
pose proof(Yb2s(Y0z hp i)Align High)as Next.
change(w2n(Yab(Y0z hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:Yab(Y0z hp i)(n2w 416)=Y0z hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,Yb2t;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(YQ _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Y0z hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+split;[rewrite<-Add,Next;lia|split;[rewrite<-Add;exact Fit|]].
rewrite<-Add;unfold Yab;apply aligned_align.
+rewrite<-Add,Next,Offset;lia.
Qed.

Local Lemma YfHn {F} names tail hp i(s t:state 64 F)ret:
YfHl s hp i ->evaluate(Yb2w names tail,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,YfHl en hp(i+N.of_nat(length names)) /\
locals en=bind_arrays hp i names(locals s) /\memory en=memory s/\
evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(YfHk _ _ _ _ _ _ _ _ Run)
as(vs&body&ls&rt&val&z&last&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
destruct(YfHm s z hp i body ls rt val key Entry Lookup Alloc)
as(-> &New&Same).
destruct(IH _ _ _ New Tail)as(en&finish&Cursor&Locals&Before&End&After).
exists en,finish;split.
+change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.

Theorem YfHo {F}(s t:state 64 F)ret out:
mapped s ->Ygd s ->Ya s(strlit "d")out ->
evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,
mapped en/\(forall key,In key YPZ ->YfH4 en key) /\
Ya en(strlit "d")out/\memory en=memory s/\
evaluate(Yb2x,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp&Ptr&Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(YfHk _ _ _ _ _ _ _ _ Run)
as(vs&body&ls&rt&mark&z&last&Args&Lookup&Mark&Tail& ->).
injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 Map),YOn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
unfold Yh in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Entry:YfHl start hp 0).
{ unfold YfHl,Y0z;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(YfHn YPZ Yb2x hp 0 start last ret Entry Tail)
as(en&finish& (MapE&_& (_&Upper&_) &Offset) &Locals&Before&End&After).
assert(Space:Yb2u hp).
{ destruct Bounds as(Low&_&Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _(conj _(conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx&Item).
exists(Y0z hp(N.of_nat idx));split.
+exact(Yb2z en hp _ Locals key idx Item).
+assert(I:(idx<length YPZ)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(Yb2v hp(N.of_nat idx)Space ltac:(lia)).
- unfold Ya in*;rewrite Locals.
unfold start;cbn[YPZ map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End QbBA.

Module QbBB.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab Qa6U QbB6 QbB7 QbB9 Qa6A QbBA Qcv QQ QfQ QiY QG Qau Qaj Qao Qaf Qaa QiA QaP QU QN QT QcH Qay Qe8 QdW Qvq Qm6 QJ.

Open Scope N_scope.
Local Opaque evaluate.

Local Example outer_is_euclid:YfH9=YMk.
Proof. reflexivity. Qed.

Local Example inverse_prefix_preserves_slots:
forallb(fun k=>framed k YfH8)(strlit "d"::YPZ)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_prefix_no_ret:no_return YfH8=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_outer_no_ret:no_return YMk=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_quiet:YeH(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_decl:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YfHp input ctxt initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=Yi.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.

Local Opaque Yi YfH8 YfHA YMk.

Local Lemma YfHq {F}(s t:state 64 F)key:
In key(strlit "d"::YPZ) ->evaluate(YfH8,s)=(None,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(Ybk key YfH8
(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member)_ _ _ Run Logic.I).
Qed.

Theorem YfHr {F}(s t:state 64 F)ret out a:
mapped s ->Ygd s ->Ya s(strlit "d")out ->
w2n out+384<=scratchStart ->scratchStart<=w2n a ->
evaluate(Yh guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(YfHo s t ret out Map Arena D Run)
as(en&last&MapE&Rooms&Dx&Before&Tail&Mem).
rewrite YfHB,outer_is_euclid in Tail.
destruct(Ydq _ _ _ _ _
(fun u v w E=>no_return_sound(YfH8,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)
as(mid&Prefix&LoopPost).
destruct(Ydq _ _ _ _ _
(fun u v w E=>no_return_sound(YMk,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)
as(after&Loop&Post).
assert(Slots:Y5q mid out).
{ split.
- unfold Ya in*;rewrite(YfHq en mid(strlit "d")
(or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base&Bound&Span).
exists base;split;[|exact Span].
unfold Ya in*;rewrite(YfHq en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(YQ _ _ _ _ Prefix MapE).
destruct(YfHj mid after out a MapM Slots Above Loop)as((Da&Ra) &Kept).
assert(MapA:mapped after)by exact(YQ _ _ _ _ Loop MapM).
pose proof(YfHK YfH8 en out a(or_introl eq_refl)
(proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(YfHK YfHA after out a(or_intror eq_refl)
(proj1 MapA)Ra Da Dest Above(Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.

Theorem YfHs {F}(s:state 64 F)args body ls rt a:
mapped s ->Ygd s ->scratchStart<=w2n a ->
QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
Yn6 a s body ls.
Proof.
intros Map Arena Above Entry(dst&src&addr& -> &Addr&Fit)r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(YcF s t(strlit "fq12_inv")_ body ls rt r
Code inverse_quiet Entry Run Flow)as(ret& ->).
destruct(Ydh s(strlit "fq12_inv")[dst;src]body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w& -> &Actual&Dest).
rewrite Addr in Actual;injection Actual as<-.
exact(YfHr(set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.

Local Example inverse_heap_mark:
QiY.heap_observer(Yh guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.

Theorem YfHt input ctxt initial k p s args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)p s ->
YN p(strlit "fq12_inv")args ->scratchStart<=w2n a ->
code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
Yn6 a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(YfHp input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YR guestAst _ initial Decls). }
pose proof(Qau.Yae _ _ _ Decls)as Base.
assert(Body:body=Yh guestFn_fq12_inv).
{ destruct(Dest)as(dst&src&addr& -> &_&_).
destruct(Ydh s(strlit "fq12_inv")[dst;src]body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w&Exact&_).
exact Exact. }
subst body.
assert(Entered:reached QG.entry_call start(Yh guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(YbL4 start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(YfHs s args _ ls rt a(path_mapped _ _ _ _ Map Visit)
Cursor Above Entry Dest).
Qed.
End QbBB.

Module QR2.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA Qci QaO QaU QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:
forallb(fun f=>memb f dispatch_cases)YeQh=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases f:YoO f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YoO;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yri _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev:YmA(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YfHu input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args Yg8 ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YeTB ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(Yg8,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YP _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yg8 en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(YfGB en t r(YiB a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 active_writer_table)Yg8 en
p s Code Preserve At));exact Active. }
pose proof(YP Yg8 en Code p s At)as Cs.
pose proof(Qci.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YfGK input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YfGO input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YfGJ input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YfGL input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(YfH3 input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfHt input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YeTo input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.

Theorem YfHv input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args Yg8 ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(Yg8,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros D At Call Entry Active Fr Above Outside.
exact(YfHu input ctxt initial k site caller args ls rt ev a r t
D At Call Entry Active Fr Above(or_introl Outside)).
Qed.
End QR2.

Module QbBC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ Qoa QcH QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_handles_log(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_log se a&&ev_stores_avoid_handles_log se b
|While _ b=>ev_stores_avoid_handles_log se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_log((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_log(srem key se)b
|Store dst value=>match Yjn dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((24<=?w2n offset) && (w2n offset+8*count<=?88)) ||
((96<=?w2n offset) && (w2n offset+8*count<=?112)) ||
((120<=?w2n offset) && (w2n offset+8*count<=?136)) ||
((144<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YfHw {F} p(s:state 64 F)q u se:
ev_stores_avoid_handles_log se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_log se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_log]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YEp _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEW(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEW(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y8m se s _ key Shape);intros x Apart.
rewrite Ygt by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YEp se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YfHx {F} root(start s:state 64 F)se p:
ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_log se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YfHw a u b t se' Ok Exact Edge).
Qed.

Theorem YfHy {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_handles_log se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yjn dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YfHx root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_log]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydj3 se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_log:
forallb(fun item=>negb(YZI(fst item)) ||
ev_stores_avoid_handles_log(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YZI].
Local Lemma YfHz {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YZI f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _
(QoO.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QCc Q5Q.
Theorem YfI0 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YH ev ->(off=88 \/off=136 \/off=112) ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YB8 caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YdAg u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YM2 body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YfHy body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfHz caller f args body ls rt Code(YeSl f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YP body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeSm caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(YfHy b(set_locals als(dec_clock s))u(params g)e value offset v
(YfHz s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdJI;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbBC.

Module QbBD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRb QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

Import QayA QCc QZ.
 
Import QLR QbBC.

 
Definition YfI1(ev a:word 64) :=
YeTB ev a \/(exists off, (off=88 \/off=136 \/off=112) /\ a=(ev+n2w off)%w).

Theorem YfI2 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YH ev ->YfI1 ev a ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Old|(i&Off& ->)]Offset Address Value.
- exact(YeTC caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact(YfI0 caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem YfI3 {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yjn dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YN site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->Yn6 a s pc ls0) ->
Yn6 a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeSj summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YeSn caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yjn e)as[offset|]eqn:Place.
*exact(YfI2 caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(YjR _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YXF.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import Qvq QDt Qxu QayB Qm6 QdW Qe8 Qd9 Qap Qbu QbX QmZ SiteEm QJ QN QT.

Import QGI.
Local Example buffer_read_quiet:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YfI4 {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->Yyu f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
Yn6 a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Old|(off&Handle& ->)].
{ exact(YeTE s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold Yyu in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeSz s t f args body ls rt r Code Heap Entry Run a).
- apply(YFi s f args body ls rt a Code Entry).
exact(YeT9 s f args body ls rt scratchStart rs
(Yri _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yri in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkE s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkF s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdkH s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeT0 s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvQ in Eq
by(destruct Record as(_&Room&_);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbBD.

Module QbBE.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QgC QvP QYD Qxu QiA QBe QH4 Qos QqO QCc QGI QHn Qvq Qap QG QJ Qao Qaf QN QT QQ.

Open Scope N_scope.
Local Opaque evaluate.

Import QbAz QbBD.
Local Example batch1_call_check_lh:
forallb(fun r=>YRs isW1
(QgC.bodyof r)(rootS r)Yyu)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
YRs isW3
(QgC.bodyof b2R)b2S Yyu=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->YoO r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[b2S rootS].

Theorem YfI5 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfI3 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y8O isW1 wreq1 spT _[]scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(YdzI r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdzH r Batch)).
- exact(YdzJ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en
(rootS r)Yyu b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YdzK r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfI4 s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem YfI6 input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site b2R args ->
QJ.entry_call caller b2R args(QgC.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
Yn6 a caller(QgC.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YoO b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller b2R args
(QgC.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfI3 isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(QgC.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfGC).
- exact(YfGD scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW3(QgC.bodyof b2R)en
b2S Yyu b be p s f actual(proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(YB8 caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGE scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfI4 s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End QbBE.

Module QbBF.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzC QgC Qxu QiA QH4 Qos QqO QCc QGI QHn Qvq Qap QbB0 QvN Qci Qax Qaa Qe8 QdW QG QJ Qao Qaf QN QT QQ QaO Qnf QbX QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QbB1 QbBD QbBE.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:
forallb(YaG byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=Yyu f||
bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>YRs isW1(QgC.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->YoO r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rootS].
Local Opaque Yi.

Theorem YfI7 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed2 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfI3 isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(Y8O isW1 wreq1 spT _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydzg r Batch)).
- exact(Ydzi r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isW1(QgC.bodyof r)en(rootS r)
signature_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(Ydzj r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfI4 s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YFi s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yjn de)as[offset|]eqn:Place.
-- assert(Descendant:reached(QgC.bodyof r)en(Store de dv)u).
{ eapply Yn;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YfI2 caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply YXF.
pose proof(Ye03 r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(Yeq _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaT _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcF s t(strlit "keccak256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(YiB a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(YiB a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfGN input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(YiB a(memory s a))Fits Own).
Qed.
End QbBF.

Module QbBG.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QvP QgC Qxu QiA QH4 Qos QqO ShaEffect RmdEffect QzL QzV QIo Qe8 QdW QCc QFV QGI QHn Qvq Qap Qnf QG QJ Qao Qaf QN QT QQ Qae Qad QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QbAy QbBD QbBE QbBF.
Local Definition omitted3_lh:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>Yyu f||memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>YeTF isW3
(QgC.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
Yyu f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yri in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yri;exact Other.
- apply Yri in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->YoO r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YfI8 input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed3 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller r args
(QgC.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfI3 isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Y8O isW3 wreq3 spT3 _ statT scratchStart(QgC.bodyof r)en[] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _)
(YeSH r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeSJ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeSK r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfI4 s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcF s t(strlit "sha256")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeTm r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcF s t(strlit "ripemd160")actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeTn r scratchStart en Batch(proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YeTH isW3(QgC.bodyof r)en
(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbBG.

Module QbBH.
Import QLR.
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
Import SourceSemantics Parameters.
Import Q79 QgC QvP Qxu QiA QDH QbB5 Qos QCc QFV QGI QHn Qm6 Qvq Qap QG QJ Qao Qaf QN QT Qaa QQ QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Q96 QbBD QbBE QbBF QbBG.
Local Definition pairing_helper_lh f:=Yyu f||
bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>YRs isWB
(QgC.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->YoO r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:
QJ.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition YfI9 {F}(s:state 64 F)args body ls rt a:Prop:=
code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
Yn6 a s body ls.

Theorem YfIA input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
In r closed5 ->YN site r args ->
QJ.entry_call caller r args(QgC.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(QgC.bodyof r)en p s ->
YN p(strlit "fq12_inv")actual ->YfI9 s actual body als art a) ->
Yn6 a caller(QgC.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YLI site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfH1 input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(QgC.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(YfI3 isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart
(QgC.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(YfGF r Batch)Room(okH5 _ _)(sok5 _)(YfGG)).
- exact(YfGH r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YSC isWB(QgC.bodyof r)en nSB
pairing_helper_lh b be p s f actual(proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YB8 caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(YfGI r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)),
(Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)),
(Ordinary(strlit "sha256")ltac:(cbn[map In];auto)),
(Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YfI4 s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply Yn;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfH2 input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfGI r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydh s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbBH.

Module QbBI.
Import QLR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QA8 QFd QgC QvP QiA QEc LinRel QCc QFV QGI QHn Qm6 Qvq Qap QDt QdW Qe8 QqB QH4 Qwz QAO QJ Qao Qaf QN QT QG QQ QmZ SiteEm Qos QU QqO.

Open Scope N_scope.
Local Opaque evaluate.

Import QxC QbBD QbBE QbBF QbBG QbBH.
Local Definition modular_helpers_lh f:=YeSw f||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
YRs isWR(QgC.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:YoO mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth_lh {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YSa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeSa vs j 1%Z[]len AtL),YeSZ in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YOK _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydh s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len&_&EvalL&Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbeK(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydh s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len&_&EvalL&Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
refine(YcNt(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst& -> &EvalD&Dst).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n&_&EvalL&Size).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total&_&_&Length).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off&_&_&Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret& ->).
pose proof scratch_word_lh as Narrow.
destruct(YbVG(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition YfIB(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition YfIC {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YfIB vs scratchStart ->
Yn6 a s body ls.

Theorem YfID input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site mR args ->
QJ.entry_call caller mR args(QgC.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
@YfIC HostMemory.HostMemory a ->
Yn6 a caller(QgC.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
refine(YfI3 isWR caller mR args _ ls rt ev a Code modular_portable_lh Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(QgC.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeSW)
retsR_sound rrelR_sound).
- exact(YeSX scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ en Code _ _ AtSite)as Cs.
pose proof(YSC isWR(QgC.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeSY scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeSz s out f actual bd als art r Cs Heap Enter Run a).
+apply Yri in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YB8 caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(YfI4 s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(YeSb scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbBI.

Module QbBJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiA Qt9 QBe QDH QET LinDom LinRel QEc Qab QaD QE2 Qa0 QsE QdZ QaP QGc Qx3 QEC.
Import QKl Qci QKc QKu QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
 
Lemma YfIE:FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma division_lookup(q r u m v n un vn:panSem.v 64)body ls rt:
lookup_code Yi(strlit "bn_divmnu")[q;r;u;m;v;n;un;vn]=Some(body,(ls,rt)) ->
body=YW3/\
ls=(FEMPTY|+ (strlit "q",q) |+ (strlit "r",r) |+ (strlit "u",u) |+ (strlit "m",m) |+ (strlit "v",v) |+ (strlit "n",n) |+ (strlit "un",un) |+ (strlit "vn",vn)).
Proof. unfold lookup_code;rewrite YfIE;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
 
Theorem YfIF {F}(en:state 64 F)(H:N)q r m n un vn:code en=Yi ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
YeSA en H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck&Na&No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach YW3 en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H/\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold YeSC in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach YW3 en p s0 ->okG H[]s0)by(intros p s0 _ g c p0[]).
assert(OR:okR H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as<- <-.
+rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);exists(8*Z.of_N(w2n m))%Z;split;[exact(YeRH en 8(lx vm)_(YeRQ en vm m Lm))|lia].
+rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(YeRH en 8(lx vn')_(YeRQ en vn' n Ln))|lia].
+rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(YeRG en(lconst 8)(lscale 8(lx vm))_ _(Y9G en 8)(YeRH en 8(lx vm)_(YeRQ en vm m Lm)))|lia].
+rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(YeRH en 8(lx vn')_(YeRQ en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(YXx en(lx vn')(lx vm)_ _(YeRQ en vn' n Ln)(YeRQ en vm m Lm))|lia].
+exists(1-Z.of_N(w2n n))%Z;split;[exact(YXx en(lconst 1)(lx vn')_ _(Y9G en 1)(YeRQ en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(chkL_sound(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H YW3 en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] []dv_lr[]dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se&env&lr&ix&ie&A&O&ORs&Oi&Is&So).
assert(K:Yjn de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[YeSD]in X;destruct(Yjn de);[discriminate X|reflexivity]. }
exact(storeL_site(fun _=>true)dvA(fun _=>false)[]dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
 
Theorem YfIG {F} a(s:state 64 F)args body ls rt q r u m v n un vn(H:N):
code s=Yi ->H<=w2n a ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs&Args&Look&_)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as<-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s))in Run.
assert(Ce:code en=Yi)by exact Code.
assert(Bd:YeSA en(w2n a)).
{ apply(YfIF en(w2n a)q r m n un vn Ce(w2n_lt a));try reflexivity;try assumption;
intros p E;[pose proof(Bq p E)|pose proof(Br p E)|pose proof(Bun p E)|pose proof(Bvn p E)];lia. }
exact(YeSB en t a res Ce Bd Run).
Qed.
End QbBJ.

Module Qns.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QxC QbBJ QA8 QFd QgC QvP QiA QEc LinRel QCc QFV QGI QHn Qm6 Qvq Qap QDt QdW Qe8 QqB QH4 Qwz QAO QJ Qao Qaf QN QT QG QQ QmZ SiteEm Qos QU QqO.

Open Scope N_scope.

 
Theorem Y1m {F}(a:word 64):scratchStart<=w2n a ->@modular_division_memory_frame F a.
Proof.
intros Above s args vs body ls rt Code Entry Ops Room.
destruct Room as(q&r&u&m&v&n&un&vn& -> &Nm&N1&M4&Bq&Br&Bun&Bvn).
intros res t Run _.
exact(YfIG a s args body ls rt q r u m v n un vn scratchStart Code Above Entry Ops
Nm N1 M4 Bq Br Bun Bvn res t Run).
Qed.

 
End Qns.

Module QbBK.
Import QLR.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA Qci QaO QaU QmZ SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import QR2 QbBD QbBE QbBF QbBG QbBH QbBI.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)YeQh=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:YoO f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold YoO;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(Yri _ _(proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:YmA(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.

Theorem YfIH input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args Yg8 ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfI1 ev a ->
let en:=set_locals ls(dec_clock caller)in
@YfIC HostMemory.HostMemory a ->
evaluate(Yg8,en)=(r,t) ->Yaf r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(YP _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yg8 en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(YfGB en t r(YiB a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(Yn _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 active_writer_table)Yg8 en
p s Code Preserve At));exact Active. }
pose proof(YP Yg8 en Code p s At)as Cs.
pose proof(Qci.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YfI5 input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YfI7 input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YfI8 input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YfI6 input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(YfIA input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply Yn;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfHt input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YfID input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qns QZ.
 
Theorem YfII input ctxt initial k site caller args ls rt ev off r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site(strlit "run_precompile")args ->
QJ.entry_call caller(strlit "run_precompile")args Yg8 ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->(off=88 \/off=136) ->
let en:=set_locals ls(dec_clock caller)in
evaluate(Yg8,en)=(r,t) ->Yaf r ->
memory t(ev+n2w off)%w=memory caller(ev+n2w off)%w.
Proof.
intros D Visit Here Entry Active Record Off en Run Flow.
assert(Above:scratchStart<=w2n(ev+n2w off)%w).
{ pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yq by(destruct Off as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Wide:off=88 \/off=136 \/off=112)by tauto.
exact(YfIH input ctxt initial k site caller args ls rt ev _ r t D Visit Here Entry Active Record Above
(or_intror(ex_intro _ off(conj Wide eq_refl))) (Y1m _ Above)Run Flow).
Qed.
End QbBK.

Module QbBL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QZ Qoa QcH QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

 
Fixpoint ev_stores_avoid_buffers(se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_buffers se a&&ev_stores_avoid_buffers se b
|While _ b=>ev_stores_avoid_buffers se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_buffers((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_buffers(srem key se)b
|Store dst value=>match Yjn dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma YfIJ {F} p(s:state 64 F)q u se:
ev_stores_avoid_buffers se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_buffers se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_buffers]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YEp _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YEW(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YEW(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(Y8m se s _ key Shape);intros x Apart.
rewrite Ygt by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YEp se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma YfIK {F} root(start s:state 64 F)se p:
ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_buffers se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(YfIJ a u b t se' Ok Exact Edge).
Qed.

Theorem YfIL {F} root(start s:state 64 F)se dst value offset v:
ev_stores_avoid_buffers se root=true ->sok se start ->
lreach root start(Store dst value)s ->
Yjn dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(YfIK root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_buffers]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(Ydj3 se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_buffer_table:
forallb(fun item=>negb(YZI(fst item)) ||
ev_stores_avoid_buffers(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.
Local Strategy opaque[YZI].
Local Lemma YfIM {F}(s:state 64 F)f args body ls rt:
code s=Yi ->YZI f=true ->
QJ.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _
(QoO.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import QCc Q5Q.
Theorem YfIN {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev off:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YH ev ->(off=24 \/off=32 \/off=40) ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(YB8 caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(YdAg u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(YM2 body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p&s&g&actual&b&als&art&Site&Here&Call&Within)].
- exact(YfIL body(set_locals ls(dec_clock caller))u(params f)e value offset v
(YfIM caller f args body ls rt Code(YeSl f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=Yi).
{ exact(YP body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(YeSm caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(YfIL b(set_locals als(dec_clock s))u(params g)e value offset v
(YfIM s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdJI;rewrite !Yq by
(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbBL.

Module QbBM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QRb QFV Qos Qce Qah Qap Qnf Qdv QJ Qaf QN QT QiA QvN Qa2 QbX QoO Qox Qvq Qbu Qao.

Open Scope N_scope.

Import QbBL QCc QZ.
 
Definition YfIO(ev a:word 64) :=
(w2n a<w2n ev \/w2n ev+280<=w2n a) \/
(exists off, (off=24 \/off=32 \/off=40) /\ a=(ev+n2w off)%w).

Theorem YfIP {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
YH ev ->YfIO ev a ->
Yjn e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Away|(i&Off& ->)]Offset Address Value.
- exact(YeSp caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Away Offset Address Value).
- exact(YfIN caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem YfIQ {F}
summary(caller:state 64 F)f args body ls rt ev a:
code caller=Yi ->YoO f=true ->
QJ.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfIO ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->
Yjn dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->YN site g actual ->summary g=true ->
QJ.entry_call s g actual pc ls0 sh0 ->Yn6 a s pc ls0) ->
Yn6 a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeSj summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(YeSn caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yjn e)as[offset|]eqn:Place.
*exact(YfIP caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active(YjR _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YXF.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qvq QDt Qxu QayB Qm6 QdW Qe8 Qd9 Qap Qbu QbX QmZ SiteEm QJ QN QT.

Import QGI.
Local Example buffer_read_quiet:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem YfIR {F}(s:state 64 F)f args body ls rt ev a rs:
code s=Yi ->Yyu f=true ->
QJ.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfIO ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
Yn6 a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Beyond|(off&Handle& ->)].
{ exact(YeTA s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold Yyu in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeSz s t f args body ls rt r Code Heap Entry Run a).
- apply(YFi s f args body ls rt a Code Entry).
exact(YeT9 s f args body ls rt scratchStart rs
(Yri _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yri in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkE s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YFi s _ args body ls rt a Code Entry).
exact(YdkF s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdkH s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeT0 s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YvQ in Eq
by(destruct Record as(_&Room&_);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbBM.

Module QbBN.
Import QbBM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QA8 QFd QgC QvP QiA QEc LinRel QCc QFV QGI QHn Qm6 Qvq Qap QDt QdW Qe8 QqB QH4 Qwz QAO QJ Qao Qaf QN QT QG QQ QmZ SiteEm Qos QU QqO.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=YeSw f||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
YRs isWR(QgC.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable:YoO mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example Ypw:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl:
FLOOKUP Yi(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:
FLOOKUP Yi(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:
FLOOKUP Yi(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:YeH(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:
FLOOKUP Yi(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[rS].
Local Opaque Yi.

Local Lemma evaluated_nth {A B}(f:A->option B)xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room {F}(s:state 64 F)args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
YSa scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeSa vs j 1%Z[]len AtL),YeSZ in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length {A B}(f:A->option B)xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:
code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YOK _ _ Shape).
Qed.

Local Lemma entered_arguments_length {F}(s:state 64 F)f args body ls rt params rt0:
code s=Yi ->QJ.entry_call s f args body ls rt ->
(exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydh s(strlit "memcpy")[dst;src;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memcpy")[dst;src;size]_ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)
as(len&_&EvalL&Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(YbeK(set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof Ypw;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydh s(strlit "memzero")[dst;size]body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)
as(base& -> &EvalD&Base).
destruct(Ydh s(strlit "memzero")[dst;size]_ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)
as(len&_&EvalL&Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YFi s _ _ _ ls rt a Code Enter).
refine(YcNt(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof Ypw;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:
code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
YSa scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->Yn6 a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)
as(dst& -> &EvalD&Dst).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)
as(n&_&EvalL&Size).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)
as(total&_&_&Length).
destruct(Ydh s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)
as(off&_&_&Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcF s t(strlit "buffer_read")_ _ ls rt r
Code buffer_quiet Enter Run Flow)as(ret& ->).
pose proof Ypw as Narrow.
destruct(YbVG(set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room(vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame {F}(a:word 64):Prop:=
forall(s:state 64 F)args vs body ls rt,
code s=Yi ->
QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
Yn6 a s body ls.

Theorem YfIS input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site caller ->
YN site mR args ->
QJ.entry_call caller mR args(QgC.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
YH ev ->scratchStart<=w2n a ->
YfIO ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
Yn6 a caller(QgC.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YTa input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof Ypw;lia).
refine(YfIQ isWR caller mR args _ ls rt ev a Code modular_portable Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart
(QgC.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeSW)
retsR_sound rrelR_sound).
- exact(YeSX scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YjR isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YP _ en Code _ _ AtSite)as Cs.
pose proof(YSC isWR(QgC.bodyof mR)en rS
modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeSY scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeSz s out f actual bd als art r Cs Heap Enter Run a).
+apply Yri in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YB8 caller mR args _ ls rt ev Code modular_portable Entry Active
_ _ AtSite)as Current.
exact(YfIR s(strlit "charge_gas")actual bd als art ev a[]Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(YeSb scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QbBN.

Module Q48.
Import QZ4 Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).

Import QbAb Qyg QbAq QafN Qbg QfI Qag QlW Qaw Qac Qay QaB QmG Qat QaE Qb56 QaF Qjt QbAr Qax Ql3 QcG Qcs QbN Qft Qan2 QfO QaS QbAK QbAs.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.

Import QbAu QbAt QfN QU8 QbA1 QsJ QQ QiP QDa QEk QRx QbAx QR2 QbBK QY Qyy QZ.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma Y5G {F}(s t:state 64 F)p r a:
Yct s p r ->(forall b,Yec s p b ->memory t b=memory s b) ->
Yec t p a ->Yec s p a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)Keep A.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(K136:Yj t p 136=Yj s p 136)by(unfold Yj;apply Keep;left;exists tab;split;[exact P136|right;left;reflexivity]).
assert(Bd:forall b,YP2 s tab b ->memory t b=memory s b)by(intros b B;apply Keep;left;exists tab;split;[exact P136|right;right;exact B]).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite K136,P136 in T';injection T' as<-.
left;exists tab;split;[exact P136|exact(proj1(Yf9z s t tab p Room Bd a)D)].
- destruct Own as(l' &data&count&c&L88&_).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Keep;left;exists tab;split;[exact P136|left;reflexivity]).
rewrite K88,L88 in L;injection L as<-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

 
Lemma YfIT {F}(s t:state 64 F)p r a:
Yct s p r ->(forall tab,Yj s p 136=panSem.Word tab ->forall b,YxS s tab p b ->memory t b=memory s b) ->
Yec t p a ->Yec s p a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)Keep A.
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
specialize(Keep tab P136).
assert(K136:Yj t p 136=Yj s p 136)by(unfold Yj;apply Keep;right;left;reflexivity).
assert(Bd:forall b,YP2 s tab b ->memory t b=memory s b)by(intros b B;apply Keep;right;right;exact B).
destruct A as[(t' &T' &D)|(l&L&i&I& ->)].
- rewrite K136,P136 in T';injection T' as<-.
left;exists tab;split;[exact P136|exact(proj1(Yf9z s t tab p Room Bd a)D)].
- destruct Own as(l' &data&count&c&L88&_).
assert(K88:Yj t p 88=Yj s p 88)by(unfold Yj;apply Keep;left;reflexivity).
rewrite K88,L88 in L;injection L as<-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

Import QJ Qaa Qah QkT QdG QwJ Qj4 Qab Qaf Qe8 QgI QbBN QGK QaF QG Qns Qci QaU QQ QZ Qad Qae.

 
Definition YfIU {F}(p:state 64 F)ev rec(x:state 64 F):=
Yct x ev rec/\(forall a,Yec x ev a ->Yec p ev a) /\
memory x(ev+n2w 8)%w=memory p(ev+n2w 8)%w/\memory x(ev+n2w 232)%w=memory p(ev+n2w 232)%w/\
memory x(ev+n2w 88)%w=memory p(ev+n2w 88)%w.

Lemma YfIV {F}(p x y:state 64 F)ev rec:
Yy y=Yy x ->mapped x ->mapped y ->YfIU p ev rec x ->YfIU p ev rec y.
Proof.
intros E Mx My(Pk&Ow&K8&K232&K88).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split;[|split;[|split;[|split]]].
- apply(Ynl x y ev rec Pk(YzT x y Mx My));[intros low L;unfold YaJ in*;rewrite Gl;exact L|intros a _;rewrite Mem;reflexivity].
- intros a A;apply Ow;exact(Y5G x y ev rec a Pk ltac:(intros b _;rewrite Mem;reflexivity)A).
- rewrite Mem;exact K8.
- rewrite Mem;exact K232.
- rewrite Mem;exact K88.
Qed.

Lemma q_step {F}(p u t:state 64 F)ev rec:
YfIU p ev rec u ->mapped u ->mapped t ->
(forall low,YaJ low(globals u) ->YaJ low(globals t)) ->
(forall a,Yec u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->memory t a=memory u a) ->
YfIU p ev rec t.
Proof.
intros(Pk&Ow&K8&K232&K88)Mu Mt Mono Keep.
assert(O88:Yec u ev(ev+n2w 88)%w)
by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[|split;[|split]]].
- exact(Ynl u t ev rec Pk(YzT u t Mu Mt)Mono(fun b B=>Keep b(or_introl B))).
- intros a A;apply Ow;exact(Y5G u t ev rec a Pk(fun b B=>Keep b(or_introl B))A).
- rewrite(Keep _(or_intror(or_introl eq_refl)));exact K8.
- rewrite(Keep _(or_intror(or_intror eq_refl)));exact K232.
- rewrite(Keep _(or_introl O88));exact K88.
Qed.

Lemma Y3g f:YGb f=true ->f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log".
Proof.
unfold YGb,YbMj;cbn[existsb];intros H;rewrite !orb_true_iff in H.
destruct H as[H|[H|[H|H]]];try discriminate H;apply bool_decide_spec in H;tauto.
Qed.

Local Example writer_bodies:bodyof(strlit "run_precompile")=Yg8/\
bodyof(strlit "emit_transfer_log")=Yh guestFn_emit_transfer_log/\YeH(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.

 
Theorem YfIW input ctxt s0 k p z rr ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YF p ev ->YH ev ->Yct p ev rec ->
(forall a,Yec p ev a ->scratchStart<=w2n a) ->
(forall a,Yec p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,Yec p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Ywz p a) ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->YfIU p ev rec z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(YfGA _ z(YQ _ _ _ _ Run Mp)).
apply(YfG7 p z _ 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E L;exact(YfG9 _ u t E L).
- intros y E My;apply(YfIV p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My.
pose proof(Yn _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YP _ _ Cp _ _ At)as Cu.
pose proof(YfGA _ u Mu Pu)as Qu.
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u body en).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YQ _ _ _ _ Ex Men)as Mt.
apply(YfIV p t y ev rec E Mt My).
pose proof(eq_trans(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaJ low(globals u) ->YaJ low(globals t))
by(intros low L;exact(YXT u t f args body ls rt r low Cu(Y3g f Wr)Enter L Ex Fl)).
destruct Qu as(Pk&Ow&K8&K232&K88).
assert(Sub:forall a,Yec u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yec p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
destruct(Y3g f Wr)as[->|[->| ->]].
+apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qns.Y1m HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
*destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(YfII input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(YfII input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YfHu input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
*refine(YfHu input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
*refine(YfHu input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+pose proof(YrU u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(Yjw(_,en)(YP _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yo u hp/\w2n hp<=w2n Yz)
by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp&H&Hi).
assert(Pen:Yct en ev rec)by(apply(Ynl u en ev rec Pk eq_refl);[intros low L;exact L|intros;reflexivity]).
assert(Sen:forall a,Yec en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(Y5G u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split;[|split;[|split;[|split]]].
*exact(YfFk input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
*intros a A;apply Ow;apply(YfIT u t ev rec a Pk);[|exact A].
intros tab T b B;exact(YfFo input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
*rewrite(YfFm input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
*rewrite(YfFm input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
*rewrite(YfFm input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
Qed.
End Q48.

Module QbBO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag Qjy QjU QfN QsJ QU8 Qqe Qcs QbN Qft QfO Qax Qdk Qjt Qav Qda Q48 QaS QaE Qat.

Local Example prepare_heap_checks:YjS[]YaY=true/\YhI YaY=true/\
excludes_site YlQ Yl2 YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



Lemma YfIX {F}(x y:state 64 F)ev rec:
Yy y=Yy x ->mapped x ->mapped y ->Yct x ev rec ->
Yct y ev rec/\(forall a,Yec y ev a ->Yec x ev a).
Proof.
intros E Mx My Pk.
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
assert(Keep:forall a,Yec x ev a ->memory y a=memory x a)by(intros a _;rewrite Mem;reflexivity).
split;[|intros a A;exact(Y5G x y ev rec a Pk Keep A)].
apply(Ynl x y ev rec Pk(YzT x y Mx My));[intros low L;unfold YaJ in*;rewrite Gl;exact L|exact Keep].
Qed.

 
End QbBO.

Module QeN.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi Qn6 Qd5 Qaq QaI.
Open Scope N_scope.

 
Theorem YfIY {F}(s:state 64 F)bs tx msg fence first owns p len:
Y7 s bs tx msg fence first owns ->owns p len ->w2n msg+176<=w2n p ->
exists hp old fresh warm,Yo s hp/\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
(forall r,List.In r((old++fresh)++warm) ->Ybe s hp r) /\
forall a,Yh9 bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n p \/w2n p+len<=w2n a.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Own Above.
exists h,old,fresh,warm;split;[exact H|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[intros r I;exact(proj1(proj1 Gr r I))|]]]]].
intros a[B|[T|[Msg|(r&b&n&I&Seg&Cell)]]];unfold YB in*;try(left;lia).
pose proof(proj2(proj1 Gr r I)p len b n Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia.
Qed.

Import Qkm QbA8 QRG QAw QWH.
Import Parameters.
 
Definition Ycp {F}(s:state 64 F)bs tx msg fence first(frames:list(word 64*word 64)):=
exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,Yev s p b len ->owns b len/\w2n msg+176<=w2n b.

 
Theorem YfIZ {F}(u:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm:
Ycp u bs tx msg fence first frames ->List.In(parent,previous)frames ->
YV5 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall tab,Yj u parent 136=panSem.Word tab ->
forall keys nodes ord cap size stride,YmQ u tab keys nodes ord cap size stride ->
forall ns,Yj u tab 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,Yh9 bs tx msg((old++fresh)++warm)a ->YNn u tab stride a.
Proof.
intros(owns&Rt&Res)In Lay tab P136 keys nodes ord cap size stride R ns N40 Heap a A.
refine(YfAr u tab keys nodes ord cap size stride a R _ ns N40 Heap).
intros k o c K O C Small KO.
assert(Seg:Yev u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact P136|split;[exact K|split;[exact N40|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct(Res parent previous In _ _ Seg)as(Own&Above).
destruct(YfIY u bs tx msg fence first owns k _ Rt Own Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
destruct Lay as((Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd) &_).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybe u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Yhp u hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Yhp u hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Yhp u hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
destruct(Apart a A);[left|right];lia.
Qed.

Import QVx Qpt QaX QfN Qbz QaS Qad Qae.
 



Import QsJ QEk QDa.
 
Lemma YfIa {F}(s:state 64 F)p b len:
(forall a,Yec s p a ->scratchStart<=w2n a) ->Yev s p b len ->False.
Proof.
intros Scr(tab&keys&nodes&ord&cap&P136&K&N&O&C&Small&Heap&_).
assert(Own:Yec s p nodes).
{ left;exists tab;split;[exact P136|right;right;right;exists nodes,cap;repeat split;auto;lia]. }
pose proof(Scr nodes Own);lia.
Qed.

 
Lemma YfIb {F}(s:state 64 F)bs tx msg fence first owns ev rec:
Y7 s bs tx msg fence first owns ->(forall a,Yec s ev a ->scratchStart<=w2n a) ->
Ycp s bs tx msg fence first[(ev,rec)].
Proof.
intros Rt Scr;exists owns;split;[exact Rt|].
intros p r[E|[]]b len Seg;injection E as E1 E2;subst p r;exfalso;exact(YfIa s ev b len Scr Seg).
Qed.

Import QaA Qpd.
 



Import QmS QfN Qyy QoA QZ.
 
Theorem YfIc {F}(s t:state 64 F)bs tx msg fence first frames:
Ycp s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->Yct s p r) ->
memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall p r,List.In(p,r)frames ->forall a,Yec s p a ->memory t a=memory s a) ->
Ycp t bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res)Full Dom Be Keys Low Keep.
exists owns;split;[exact(YiS s t bs tx msg fence first owns Rt Dom Be Keys Low)|].
intros p r I b len(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
apply(Res p r I).
destruct(Full p r I)as(tab0&keys0&nodes0&ord0&cap0&size0&stride0&P136&_&Order&_).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
pose proof(Keep p r I)as Kp.
assert(A136:Yec s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hd:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i Li;unfold Yj;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite<-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.

Import QiP Qad Qae Qap.
 
Lemma YfId {F}(s t:state 64 F)(hp sp:word 64)(frames:list(word 64*word 64)):
Yo s hp ->w2n hp<=w2n Yz ->
(forall p r,List.In(p,r)frames ->Yct s p r/\YH p/\w2n sp<=w2n r+104) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
forall p r,List.In(p,r)frames ->forall a,Yec s p a ->memory t a=memory s a.
Proof.
intros Hp Lim Frames Low High p r I a A.
destruct(Frames p r I)as(Pk&Fr&Sp).
change(w2n Yz)with scratchStart in Lim.
destruct(YfA8 s p r hp(YeK s p r Pk)Hp Fr a A)as[B|B];[apply Low;lia|apply High;lia].
Qed.

 
Theorem YfIe {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:
Ycp s bs tx msg fence first frames ->Yo s hp ->w2n hp<=w2n Yz ->
(forall p r,List.In(p,r)frames ->Yct s p r/\YH p/\w2n sp<=w2n r+104) ->
memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
Ycp t bs tx msg fence first frames.
Proof.
intros C Hp Lim Frames Dom Be Keys Low High.
apply(YfIc s t bs tx msg fence first frames C(fun p r I=>proj1(Frames p r I))Dom Be Keys);[intros a A;apply Low;lia|].
exact(YfId s t hp sp frames Hp Lim Frames Low High).
Qed.

Import QiU Qgp Qav Qa3 Qbz QbF QU QN QT QcZ.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_open))Yx5=true.
Proof. vm_compute;reflexivity. Qed.

 



Import Qmi Qgu Qsk QU8 Qag QJ.
 



Import QbAB Qgy QeZ Qf4 Qxi Qd3 QdG QaU QQ QbBO QlL Qah QkT Qce QbI.
Local Example handler_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)Yx5=true.
Proof. vm_compute;reflexivity. Qed.

Definition YDd {F}(x:state 64 F)bs tx msg fence first frames:=
Ycp x bs tx msg fence first frames/\forall p r,List.In(p,r)frames ->Yct x p r.

 



 
Lemma YfIf {F}(s:state 64 F)bs tx msg fence first frames child rec:
Ycp s bs tx msg fence first frames ->(forall a,Yec s child a ->scratchStart<=w2n a) ->
Ycp s bs tx msg fence first((child,rec)::frames).
Proof.
intros(owns&Rt&Res)Scr;exists owns;split;[exact Rt|].
intros p r[E|I]b len Seg;[injection E as E1 E2;subst p r;exfalso;exact(YfIa s child b len Scr Seg)|exact(Res p r I b len Seg)].
Qed.

Import Qu1 Qbp.
 
Lemma YfIg {F}(s t:state 64 F)p r b len:
Yct s p r ->(forall a,Yec s p a ->memory t a=memory s a) ->
Yev t p b len ->Yev s p b len.
Proof.
intros Pk Kp(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
destruct Pk as(tab0&keys0&nodes0&ord0&cap0&size0&stride0&P136&_&Order&_).
pose proof Order as(_&_&_&_&Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(A136:Yec s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hd:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i).
{ intros i Li;unfold Yj;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite Yq by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite<-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.

 
Theorem YfIh {F}(s t:state 64 F)bs tx msg fence first hp top frames:
Ycp s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->Yct s p r) ->
table_heap_frame s t hp top ->
(forall p r,List.In(p,r)frames ->forall a,Yec s p a ->memory t a=memory s a) ->
Ycp t bs tx msg fence first frames.
Proof.
intros(owns&Rt&Res)Full[H Top Al Size BG TG Dom Byte Older]Keep.
exists owns;split;[exact(YFz s t bs tx msg fence first hp top owns Rt H Top Al Size BG TG Dom Byte Older)|].
intros p r I b len Seg;exact(Res p r I b len(YfIg s t p r b len(Full p r I)(Keep p r I)Seg)).
Qed.

Import QbAO QbAN QbI.
 
Theorem YfIi {F}(en t:state 64 F)hp ret bs tx msg fence first frames:
mapped en ->YhL en(strlit "vm_system_address") ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YfCG en ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
YDd en bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YH p) ->
(forall p r,List.In(p,r)frames ->forall a,Yec en p a ->w2n r+104<=w2n a ->memory t a=memory en a) ->
YDd t bs tx msg fence first frames.
Proof.
intros M Sys H Al Max Layout Run(C&Full)Frs High.
pose proof(YfCH en t hp ret M Sys H Max Layout Run)as Older.
destruct(YfCF en t _ hp ret ltac:(left;reflexivity)M H Al Max Run Older)as(top&Th&_&_).
assert(Keep:forall p r,List.In(p,r)frames ->forall a,Yec en p a ->memory t a=memory en a).
{ intros p r I a A;destruct(YfA8 en p r hp(YeK en p r(Full p r I))H(Frs p r I)a A)as[B|B];
[exact(Older a B)|exact(High p r I a A B)]. }
split;[exact(YfIh en t bs tx msg fence first hp top frames C Full Th Keep)|].
destruct Th as[H0 Top Al2 Size BG TG Dom Byte Ow].
pose proof(YQ _ _ _ _ Run M)as Mt.
intros p r I;apply(Ynl en t p r(Full p r I)(YzT en t M Mt));[|exact(Keep p r I)].
intros low(h&Hh&L);exists top;unfold Yo in H,H0;rewrite H in Hh;injection Hh as<-;split;[exact Top|lia].
Qed.

 
Theorem YfIj {F}(s t:state 64 F)bs tx msg fence first(hp sp:word 64)frames:
YDd s bs tx msg fence first frames ->mapped s ->mapped t ->Yo s hp ->w2n hp<=w2n Yz ->
(forall p r,List.In(p,r)frames ->YH p/\w2n sp<=w2n r+104) ->
be t=be s ->(forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
YDd t bs tx msg fence first frames.
Proof.
intros(C&Full)Ms Mt Hp Lim Frs Be Keys Low High.
assert(Frames:forall p r,List.In(p,r)frames ->Yct s p r/\YH p/\w2n sp<=w2n r+104)
by(intros p r I;exact(conj(Full p r I)(Frs p r I))).
pose proof(YfId s t hp sp frames Hp Lim Frames Low High)as Keep.
split;[exact(YfIe s t bs tx msg fence first hp sp frames C Hp Lim Frames(YzT s t Ms Mt)Be Keys Low High)|].
intros p r I;apply(Ynl s t p r(Full p r I)(YzT s t Ms Mt));[|exact(Keep p r I)].
intros low(h&H&L);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(left;reflexivity));exact(conj H L).
Qed.

 
Theorem YfIk {F}(s t:state 64 F)parent kind msg hp fp sp len gas bank ret bs tx msgR fence first frames:
mapped s ->Ybh s ->YaL s hp fp sp ->YbI hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
YDd s bs tx msgR fence first frames ->
(forall p r,List.In(p,r)frames ->YH p/\w2n sp<=w2n r+104) ->
YDd t bs tx msgR fence first frames.
Proof.
intros M Em Ar Ord Place Room L120 Lr L40 L48 Ev Cont K Ms Run C Frames.
assert(Lt:w2n(Yaa(memory s)msg 120)+63<dimword 64)by(unfold Yaa;unfold Yj in L120;rewrite L120;exact Lr).
destruct(YUN s t parent kind msg hp fp sp ret M Em Ar Ord Place Room Lt Ev Cont K Ms Run)as(_&Low&_).
pose proof Ar as(Hp&Fp&Sp).
pose proof Ord as(_&HpLim&_&FS&_).
destruct(YS1 s t parent kind msg fp sp len gas bank ret M Ev Cont K Ms Fp Sp FS Place Room L120 Lr L40 L48 Run)
as(child&Far&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Keys:forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k H;pose proof open_registered_keys as Checked;rewrite forallb_forall in Checked.
exact(YbG k _(Ybx k 5)_(Checked k H)s t _(proj1 M)Run). }
exact(YfIj s t bs tx msgR fence first hp sp frames C M(YQ _ _ _ _ Run M)Hp ltac:(change(w2n Yz)with scratchStart;lia)Frames Be Keys Low(Far Em)).
Qed.

Theorem YfIl {F} root(start s t:state 64 F)rec ret bs tx msg fence first(hp:word 64)frames:
reached root start YmC s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiP s(strlit "csnap"::YfD) ->evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n rec ->w2n rec+104<dimword 64 ->
YDd s bs tx msg fence first frames ->Yo s hp ->w2n hp<=w2n Yz ->
(forall p r,List.In(p,r)frames ->YH p/\w2n rec+104<=w2n r+104) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\
globals entry=globals s/\(forall a,~YIK rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final/\
YDd entry bs tx msg fence first frames.
Proof.
intros Path Map Rec Keys Run Lo Room C Hp Lim Frames.
destruct(YdBZ root start s t rec ret Path Map Rec Keys Run)as(entry&final&out&Re&Me&G&_&_&Keep&Body&End).
exists entry,final,out;split;[exact Re|split;[exact Me|split;[exact G|split;[exact Keep|split;[exact Body|split;[exact End|]]]]]].
assert(Out:forall a,(w2n a<scratchStart \/w2n rec+104<=w2n a) ->~YIK rec a).
{ intros a Ra(off&Off& ->);rewrite Yq in Ra by lia;lia. }
apply(YfIj s entry bs tx msg fence first hp(rec+n2w 104)%w frames C Map Me Hp Lim).
- intros p r I;destruct(Frames p r I)as(Fr&B);rewrite Yq by lia;auto.
- rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Path);reflexivity.
- intros k _;rewrite G;reflexivity.
- intros a A;apply Keep,Out;left;exact A.
- intros a A;apply Keep,Out;right;rewrite Yq in A by lia;exact A.
Qed.

Theorem YfIm {F}(s t:state 64 F)ev rec ret bs tx msg fence first frames:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall en z rr,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(rr,z) ->Yaf rr ->YDd en bs tx msg fence first frames ->YDd z bs tx msg fence first frames) ->
YDd s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->YH p/\w2n ev+280<=w2n r+104) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YDd t bs tx msg fence first frames.
Proof.
intros M Empty Ev Cur Fr Gap Rlow Pro Cs Frames Run.
destruct(YS2 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Cen:YDd en bs tx msg fence first frames).
{ destruct Cs as(Cc&Pk);split.
- apply(YfIc s en bs tx msg fence first frames Cc Pk);
[exact(f_equal memaddrs Entry)|exact(f_equal be Entry)|intros k _;rewrite Glo;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(YfIX s en p r ltac:(unfold Yy;rewrite Mem,Glo;reflexivity)M Men(Pk p r I))). }
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Ev].
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|rewrite Glo;exact Cur]. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k Yx5 ->FLOOKUP(globals before)k=FLOOKUP(globals z)k) /\
memaddrs before=memaddrs z/\be before=be z/\
forall a,YeC ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|split;[exact(f_equal memaddrs S)|split;[exact(f_equal be S)|intros a _;reflexivity]]]]]].
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnI st u ev rec err rv Yx5 handler_registered_keys Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
destruct(evaluate_invariants _ _ _ _ Hand)as(Du&_&Bu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(f_equal memaddrs Res:memaddrs before=memaddrs u),(f_equal be Res:be before=be u).
split;[exact B|split;[reflexivity|split;[exact Cu|split;[|split;[|split]]]]].
+intros k H;rewrite(Keys k H);exact(f_equal(fun g=>FLOOKUP g k)Gs).
+rewrite Du;exact(f_equal memaddrs Hst).
+rewrite Bu;exact(f_equal be Hst).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Kb&Db&Bb&Mb).
destruct(YJD _ _ _ _ Rb Tail)as(G&W).
destruct(evaluate_invariants _ _ _ _ Tail)as(Dt&_&Bt&_).
pose proof(Pro en z rr Site Entry B Flow Cen)as(Cz&Pz).
pose proof Cz as(owns&Rt&_).
pose proof Rt as(hz&_&_&_&Hz&_&HzLim&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->YeC ev rec a).
{ intros a A;split;[intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in A by lia;lia
|intro E;subst a;rewrite R32 in A;lia]. }
assert(Kt:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->memory t a=memory z a).
{ intros a A;rewrite(f_equal memory End:memory t=memory last),<-(Mb a(Away a A)).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2(Away a A)))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
apply(YfIj z t bs tx msg fence first hz(ev+n2w 280)%w frames(conj Cz Pz)Mz(YQ _ _ _ _ Run M)Hz HzLim).
- intros p r I;destruct(Frames p r I)as(Fp&Lp);rewrite Off by lia;exact(conj Fp Lp).
- rewrite(f_equal be End:be t=be last),Bt;exact Bb.
- intros k H;rewrite(f_equal globals End:globals t=globals last),G;exact(Kb k H).
- intros a A;apply Kt;left;exact A.
- intros a A;apply Kt;right;rewrite Off in A by lia;exact A.
Qed.

Import QbA6.
 



 
Lemma YfIn {F}(s:state 64 F)bs tx msg fence first frames frames':
Ycp s bs tx msg fence first frames ->(forall x,List.In x frames' ->List.In x frames) ->
Ycp s bs tx msg fence first frames'.
Proof. intros(owns&Rt&Res)Sub;exists owns;split;[exact Rt|intros p r I;exact(Res p r(Sub _ I))]. Qed.

 
Lemma YBJ {F}(s t:state 64 F)p tab b len:
Yj s p 136=panSem.Word tab ->memory t(p+n2w 136)%w=memory s(p+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->
Yev t p b len ->Yev s p b len.
Proof.
intros P136 K136 Kh(tab' &keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
unfold Yj in*;rewrite K136,P136 in T136;injection T136 as<-.
rewrite(Kh 32 ltac:(cbn;auto))in K;rewrite(Kh 40 ltac:(cbn;auto))in N;rewrite(Kh 48 ltac:(cbn;auto))in O;rewrite(Kh 80 ltac:(cbn;auto))in C.
exists tab,keys,nodes,ord,cap;unfold Yj;auto 10.
Qed.

 
End QeN.

Module QR3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Definition segQ {F}(Q:word 64->N->Prop)(x:state 64 F)(ev:word 64):=forall b len,Yev x ev b len ->Q b len.

 
Theorem packet_state_preciseQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->
memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->
(forall a,Yec s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->Yev s p b len ->forall a,YB b len a ->memory t a=memory s a) ->
segQ Q s ev ->Yt5 t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Sq;split;[exact(YR5 s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
intros b len R;apply Sq;exact(YfIg s t ev rec b len(proj1 Ps)Own R).
Qed.

Theorem swap_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail i j sp hp rv:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->mapped s ->
Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yay s ev rec ->
(forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
(forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->Yt5 t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye2X s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaJ in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ylw.
destruct(YRj s ev rec b(w2n c)hp(YeK s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ylw;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ylw.
destruct(YGR s p r b0 len a(YeK s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yz)with scratchStart in Hi2;left;lia.
Qed.

Theorem stack_phrase_packetQ {F}(Q:word 64->N->Prop)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->
Y0X s ev rec ->Yj s ev 88=panSem.Word l ->YCn s ev rec l ->
evaluate(stmt,s)=(r,t) ->YaW r ->segQ Q s ev ->Yt5 t ev rec tail/\segQ Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Ys5 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YtZ s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YlN ev rec a ->YtZ s ev a ->memory t a=memory s a)
by(intros a K A;exact(YfAn stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YlN ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YP5 YdAI Yiy YlS];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YRj s ev rec base(w2n cap)hp(YeK s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YfAo s ev rec hp a(YeK s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YGR s p q b len a(YeK s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.

Theorem exception_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail hp err rv:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->Yo s hp ->mapped s ->
Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->Yt5 t ev rec tail/\segQ Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(YnI s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->YeC ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(YfAl s ev rec hp a(YeK s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YGR s p q b len a(YeK s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb;lia.
Qed.
End QR3.

Module Q0Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import QR3 QEo QkM QwG QPM Qet Qbw.
Local Opaque Yi guestAst evaluate.

 
Lemma YfIo {F} root(start:state 64 F)rootf stack ev rec tail l:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,YcH f=true ->YN site f args ->
YcE root start(fun x=>xinv ev rec tail l x)site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At Lx Enter Body Fl.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(Y3w root start ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Plx L88))Enter Body Fl)as(St&Plt&L88t).
split;[exact St|split;[|exact(conj Plt L88t)]].
destruct(YQL x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YDi root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YtZ x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YlN ev rec a ->YtZ x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YB6 root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YlN ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(YR5 x t rootf stack ev rec tail hp N Px Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Body)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YP5 YdAI Yiy YlS];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YRj x ev rec base(w2n cap)hp(YeK x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YfAo x ev rec hp a(YeK x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros pp q b len In Rs a Cw.
destruct(YGR x pp q b len a(YeK x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.


Import Qu1 QeN QoN QEk QaR.
 
Lemma YfIp {F} root(start:state 64 F)rootf stack ev rec tail l bs tx msg fence first:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,YcH f=true ->YN site f args ->
YcE root start(fun x=>xinv ev rec tail l x/\Ycp x bs tx msg fence first((ev,rec)::tail))site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At(Lx& (owns&Rt&Res))Enter Body Fl.
split;[exact(YfIo root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl)|].
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YQL x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YDi root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YtZ x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YlN ev rec a ->YtZ x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YB6 root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YlN ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
assert(Owned:forall a,Yec x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YRj x ev rec base(w2n cap)hp(YeK x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YfAo x ev rec hp a(YeK x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YP5)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YP5 YdAI Yiy YlS];cbn;auto 12).
exists owns;split.
- apply(YFz x t bs tx msg fence first h h owns Rt H);
[unfold Yo in*;rewrite(Keys _(Kin _(or_introl eq_refl)));exact H|exact Ah|lia
|exact(Keys _(Kin _(or_intror(or_introl eq_refl))))|exact(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl)))))|exact Dom|exact Be|].
intros a A;apply Words;change(w2n Yz)with scratchStart in Hi;lia.
- intros pp q[E|I]b len Seg.
+injection E as E1 E2;subst pp q.
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ x t ev tab b len P136);[|intros i Ii|exact Seg].
*apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
*apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YeK x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YBJ x t pp tab' b len Q136);[|intros i Ii|exact Seg].
*apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Q0Z.

Module QbBP.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import QaT Qax Qao QcP.


Import Qab QbE Qck Qaz1 QkU Qat QaE.
Definition YfIq(p:prog 64):=match p with Assign Global k(Op asm.Sub _) =>bool_decide(k=journal_key)|_=>false end.
Definition YfIr(p:prog 64):=match p with Seq a _=>YfIq a|_=>false end.
Example decrement_origins:YpH YfIq journal_body/\YpH YfIr YFB.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfIs {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start YebT s ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n.
Proof.
intros C At;destruct decrement_origins as(A&B).
destruct(Yki _ _ _ _ _ A C At eq_refl)as(body&AtBody&Step).
destruct(Yki _ _ _ _ _ B C AtBody eq_refl)as(head&AtHead&Enter).
change(child_run(Seq YebT journal_tail)body YebT s)in Step;inversion Step;subst.
change(child_run(While QkU.journal_guard journal_body)head journal_body s)in Enter;inversion Enter;subst.
match goal with G:eval _ QkU.journal_guard=Some(ValWord _),Nz:_<>n2w 0|- _=>
destruct(YapJ _ _ G Nz)as(snap&n&S&N&Less);exists n;split;[exact N|lia]end.
Qed.
End QbBP.

Module QbBQ.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import Qck Qao QcP.

Import QkU QaCw ProtectedGlobal Qah QrR QaT Qax.

Import QaxC Qaz2 QbBP Qaz1.
Definition YfIt(p:prog 64):=match p with Assign Global k(Op asm.Add _)=>bool_decide(k=journal_key)|_=>false end.
Definition YfIu(p:prog 64):=match p with If(Cmp asm.NotLower(Var Global k)(Var Global c))_ _=>bool_decide(k=journal_key)&&bool_decide(c=cap_key)|_=>false end.
Definition YfIv(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "trap_with").
Definition YfIw live p:=YfIu p||(live&&keeps_key journal_key YfIv p).
Fixpoint checks_room(live:bool)(p:prog 64):bool:=
(negb(YfIt p)||live) &&
match p with
|Seq a b=>checks_room live a&&checks_room(YfIw live a)b
|If _ a b=>checks_room live a&&checks_room live b
|Dec _ _ _ a=>checks_room live a
|DecCall _ _ f _ a=>checks_room(live&&YfIv f)a
|While _ a=>checks_room false a
|Call(Some(_,Some(_,(_,a))))_ _=>checks_room false a
|_=>true end.
Definition YfIx(d:funname*(list(varname*shape)*(prog 64*shape))):=checks_room false(fst(snd(snd d))).
Example room_checks:forallb YfIx(functions guestAst)=true/\
forallb(entry_ok journal_key YfIv)(functions guestAst)=true/\
YeZ YfIu QG.entry_call=[Qth.journal_guard;YeM4].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent Yi.
Local Opaque guestAst checks_room YfIx.
Lemma YfIy {F}(s:state 64 F)f args b ls sh:
code s=Yi ->QJ.entry_call s f args b ls sh ->checks_room false b=true.
Proof.
intros C(vs&A&L&Tick);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
assert(Table:forall fs,forallb YfIx fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,rt)) ->checks_room false q=true).
{ intros fs T Found;rewrite FLOOKUP_FUPDATE_LIST in Found;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate Found];injection Found as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply forallb_forall with(x:=(f,(ps,(q,rt))))in T;assumption. }
apply(Table(functions guestAst));[exact(proj1 room_checks)|unfold Yi in D;exact D].
Qed.
Local Opaque Yi guestAst.
Definition has_room {F}(s:state 64 F):=exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<YbE.
Lemma YfIz {F}(start s t:state 64 F)live a:
code start=Yi ->YebZ(globals start) ->reached QG.entry_call start a s ->
evaluate(a,s)=(None,t) ->(live=true ->has_room s) ->YfIw live a=true ->has_room t.
Proof.
intros C Seed At E Was H;unfold YfIw in H;apply orb_true_iff in H as[G|Old].
- pose proof(Yc5 YfIu _ _ _ _ C At G)as Sites;rewrite(proj2(proj2 room_checks))in Sites.
destruct(Yeba start C Seed _ _ At)as(cap&V&Size);pose proof(YP _ _ C _ _ At)as Cs.
destruct Sites as[<-|[<-|[]]];[destruct(Yd4H s t cap Cs V E)as(-> &n&N&L)|destruct(YeM5 s t cap Cs V E)as(-> &n&N&L)];exists n;split;[exact N|lia|exact N|lia].
- apply andb_true_iff in Old as[On Keep];destruct(Was On)as(n&N&Size);exists n;split;[|exact Size].
rewrite(Yap _ _(proj1(proj2 room_checks))(a,s)(YP _ _ C _ _ At)Keep _ _ E);exact N.
Qed.
End QbBQ.

Module QbBR.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb.

Import Qck Qao QcP.

Import QkU QaCw ProtectedGlobal Qah QrR QaT Qax.

Import QbBQ Qaz2 QbBP Qaz1 Qat QaE.
Local Opaque guestAst Yi.
Lemma YfJ0 {F}(start:state 64 F):
code start=Yi ->YebZ(globals start) ->
forall p s,reached QG.entry_call start p s ->
exists live,checks_room live p=true/\(live=true ->has_room s).
Proof.
intros C Seed p s At;induction At as[|p u q z At IH Step].
{ exists false;split;[reflexivity|discriminate]. }
destruct IH as(live&Check&Room);pose proof(YP _ _ C _ _ At)as Cu.
destruct Step;cbn[checks_room YfIt negb orb andb]in Check;repeat rewrite andb_true_iff in Check.
- exists live;split;[exact Check|exact Room].
- exists live;split;[tauto|exact Room].
- eexists;split;[exact(proj2 Check)|eapply YfIz;[exact C|exact Seed|eapply reached_child;[exact At|apply seq_left_run]|eassumption|exact Room]].
- exists live;destruct(negb _);split;tauto.
- exists false;split;[eapply YfIy;eassumption|discriminate].
- exists false;split;[eapply YfIy;eassumption|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists(live&&YfIv f);split;[exact Check|].
intros Flag;apply andb_true_iff in Flag as[On Allowed];destruct(Room On)as(n&N&Size);exists n;split;[|exact Size].
pose proof(Yz8 journal_key YfIv(proj1(proj2 room_checks))_ _ _ _ _ _ Cu H Allowed)as K.
lazymatch type of H0 with evaluate(?b,?en)=(_,?fin)=>change(FLOOKUP(globals fin)journal_key=Some(ValWord n));rewrite(Yap _ _(proj1(proj2 room_checks))(b,en)Cu K _ _ H0);exact N end.
Qed.
End QbBR.

Module QbBS.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU Q5z Q6D QQi QTQ Qam QcV Q4h Q7k QUJ Qvl Qqt Qc2 QbK QkJ QbS QAQ Qa6g Qa6D QB7 Qav QU QbW.
Import alignment.
Import Quc QaJJ QaJM QHw QkU QaC QbBR Q3w.
Definition YfJ1 driver:=fold_left YOW YbqY
(YbqX driver|+(strlit "state_restore",YapL YbE)).
Local Opaque Yauy YbqV YbqW Yi Yh guestAst YaX.




Definition YfJ2:=YaX(YfJ1 YcLC)(strlit "process_message_call").
End QbBS.

Module QbBT.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qnh QG QT QQ Qav QJ Q09 Qsj QsL Qob QzQ.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qwc QmV Qb0 QLj QzE Q3N Qyz QN Qw8 Qi6 Qja Qw9 Qmx Qom Q4R QWk QWW QuO QjN Q5M QnU QaF7 QG0 QaF8 Quc QTQ Qam QGA QiN QcV QlY Qa6S QsO Qgq Qqo Qa4v.
Import HostMemory.
Import QaX QaF9 QaFA Qvv Qa7R Qis QyL QaFF QcT QGm QtR Qqs Qa5f QGl QGy QHc QBB QjQ QCC QqN QaFR QaFS QG5 QBR QsB Qa6R QaFl QaG5 Qa7q QaJG QaDg QIj Q2m QHq QFi QHr QHw QaJN Qn0 Q19 Qaj QG1 QjJ QjC Qat QU Qaa Qi0 QzN QDg Qbi QbW Qa4y Qau Qqf QaJY QaJW QaJS Qjc QY Qa4 QPF QP3 QgM QaJO QaJc QMS QaAz Qak Qaw QaJX.
Import words.

Import QaJq Qbf QaE Qat QaJr QpD QO8 Qbe QyY Qju QaJs Qbz Qep QQa QCm QCp QaFg QBR Qbn QbY Q9s Qba QqN QaJt.
Import Parameters.
Import QyA QnD QaJx QaJu QaJv Qa83 Qa81 Qa84 QaJw Qa80 Qp9 Q19 Qna Qaf QzN QaJy QaJz QaK0 Qod Qof QHe Qcy Qvv Quc Q3w QbBS.
Definition YfJ3:=Eval vm_compute in match YfJ2 with Some n=>n|None=>0 end.


Definition YfJ4:=Y6p YfJ3 YbqR.
Definition YfJ5:=Eval vm_compute in match YfJ4 with Some n=>n|None=>0 end.












Local Opaque YaX YbqZ Yb2 Y6p YanP YfJ3 YfJ5 YbqO YbqR YcCc Ybsb.
End QbBT.

Module QbBU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn QakL Qn5 Qaqm Qbg Qj7 QbD Q5L.

Import Qaqr.

Import Qaqp Qaqk Qaql Qaqn Qaqo Qaqq Qaqs Qaqt Qaqu QdX Qad7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfJ6 {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Yil u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(YdDI en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height FitsI FitsJ(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YfJ7 {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
YgT x ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Ye2j key a b,x)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye2f key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye2f eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye2g key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye2g;change(match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye2f key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye2j in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Yil x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye2h a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YfJ6 x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(YfJ6 x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Ysc Ye2i u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YfJ8 {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye2p,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye2p in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgT u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdDD s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye2n en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye2o,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2o,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yil last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfJ7 x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Yil u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yil u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfJ9 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye2r,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye2r in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgT u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdDD s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye9 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye2p,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2p,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yil last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfJ8 x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval(Yil u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yil u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfJA {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye2r,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysc _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfJ9 x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YQ _ _ _ _ Charge M)Fr(Ysc _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem YfJB {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye30,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye30 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgT u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdDD s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(Yad6 false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye2z,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2z,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YQ4 false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadA false i j)as Bound;cbn iota in Bound.
match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yil last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfJ7 x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YQ4 false i j)res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Yil u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yil u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfJC {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye37,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye37 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye33,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Ysc Ye33 s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live Branch Flow).
- pose proof(Ye36 s x _ _ Q R Branch)as Facts.
pose proof(Ye2y imm Small)as Fit;unfold Ye2w in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);
exact(YfJB x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first account storage(YQ _ _ _ _ Branch M)Fr I J Bi Bj(Yil s x ev rec bs pl rows n bo arr tx log builder msg fence first account storage E Live)Run Flow).
Qed.
Theorem YfJD {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye39,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye39 in Run;destruct(Ye3A _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye3A _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye3A _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye3A _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye3A _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Yil t5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage ltac:(congruence)).
exact(YfJC s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Small eq_refl eq_refl(Yil s s5 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)E5 Flow).
Qed.
Lemma YfJE {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye3D,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye3D in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye3C,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Ysc Ye3C s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye3C Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(YfJD s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Imm Small Live E Good).
Qed.
Theorem YfJF {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Ye3F,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye3F in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:YgT u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(YdDD s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye2v en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye3D,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye3D,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(Yil last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(YfJE x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval Small(Yil u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- YgT ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(Yil u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem YfJG {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YH ev ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->YgT t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye3F,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysc _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- exact(YfJF x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(YQ _ _ _ _ Charge M)Fr(Ysc _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QbBU.

Module QbBV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 Q6j QadG QadH QIf Qtn QbBU Qid.
Theorem YfJH {F}(s t:state 64 F)b bs pl rows n bo arr tx log builder msg fence first:
(b=231 \/b=232) ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->
YlU bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(YA,s)=(None,t) ->YlU bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Choices Fetch M(ev&rec&a&st&Fr&Low&Gap&Live)Call.
exists ev,rec,a,st;refine(conj Fr(conj Low(conj Gap _))).
apply(YdDF s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=Ya0 s(n2w b))in*.
pose proof(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
destruct Choices as[E|E];subst b.
- apply(YdDk en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_swapn")=Some([],(Yh guestFn_op_swapn,One)))by(vm_compute;reflexivity);rewrite H;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;exact(YfJA entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yil en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
- apply(YdDk en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+vm_compute;eexists;reflexivity.
+unfold lookup_code;assert(H:FLOOKUP Yi(strlit "op_exchange")=Some([],(Yh guestFn_op_exchange,One)))by(vm_compute;reflexivity);rewrite H;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+reflexivity.
+intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in*;exact(YfJG entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yil en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body Good).
Qed.
End QbBV.

Module QbBW.
Import Base Classical.
Import words.
Import Qid QadI QIK QeF QdX Qe2 Qeo.
Import panSem.
Open Scope N_scope.
Definition YfJI:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.

 
Definition YfJJ(i:nat):=
if List.existsb(Nat.eqb i)YfJI then true
else YdDo(N.of_nat i).
Lemma YfJK:List.forallb YfJJ(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfJL {F}(s:state 64 F)(op:word 8):~Yf85 s op ->List.In(N.to_nat(w2n op))YfJI.
Proof.
intros Other.
pose proof YfJK as Check.
apply List.forallb_forall with(x:=N.to_nat(w2n op))in Check.
2:{ apply List.in_seq;pose proof(w2n_lt op)as Bound;change(w2n op<256)in Bound;lia. }
unfold YfJJ in Check;rewrite N2Nat.id in Check.
destruct(List.existsb _ _)eqn:E.
- apply List.existsb_exists in E as(i&Inside&Equal).
apply Nat.eqb_eq in Equal;now rewrite Equal.
- exfalso;apply Other;left;now left.
Qed.
End QbBW.

Module QbBX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH Qid QNZ Qd1 Qcx QhB QlQ QeZ QCI.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Let live:=@YlU F bs pl rows n bo arr tx log builder msg fence first.


End Finish.
End QbBX.

Module QbBY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH Qid QNZ Qd1 Qcx QhB QlQ QeZ QCI.
Import extra.
Import QaU QBo Qad5 QmG QaE Qc2 QbBX.


Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Let live:=@YlU F bs pl rows n bo arr tx log builder msg fence first.




End Finish.
End QbBY.

Module QbBZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH QcP Qid.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.


End Initialized.
End QbBZ.

Module QbBa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH QcP Qid QbBV QbBW QbBY QbBZ QbBX Qd1 QlQ Qcx QaU.
Definition YfJM:=List.filter(fun i=>negb(Nat.eqb i 231||Nat.eqb i 232))YfJI.


Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Let live:=@YlU F bs pl rows n bo arr tx log builder msg fence first.


End DriverRows.
End QbBa.

Module QbBb.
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
Import QN QT QJ Qaf QfF QvJ QBT Qrg QdT.
Import alignment.
Import QFq QE4 Ql8 Qpl Qav QyZ QfE Qex QaO QKm Qow QJo Qrg QfF QvJ QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 Qjp QdE QbV QrZ QaS QfO Ql3 QcY QbN Qaj Qau Qah Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qgx Qad ProtectedGlobal Qbk.
Import QJv Qck QB0 QbD.

Import QJZ QHP QGn QGg QJM Qao QaT QFl QJL QdJ QzZ QZ QFw QKo QKn QFO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Division.
Variable wide:bool.
Let arith_body:=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Example arith_writers_checked:effect_body YcSn(fun _ _=>false)(returning_tree YeUU 12)arith_body=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Definition YfJN {F}(en:state 64 F) (ws:word64):=
(forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->
exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) /\
(forall u,reached arith_body en QB0.scan_body u ->exists buf m,
FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\Ya u(strlit "u")buf/\Ya u(strlit "m")m/\
YPb u(strlit "d") /\w2n m<=16).
Theorem YfJO {F}(en z:state 64 F)ws a rv:
mapped en ->w2n ws+640<=w2n a ->YfJN en ws ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound(Pack&Dig)Run.
assert(Front:YbkB arith_body en a YeUU).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Pack _ At)as(p&Ptr&Fit).
apply(Yae8 _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(Yae4 u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(Dig _ At)as(buf&m&W&U&L&N&Cap).
exact(YeUK u t ws buf m a v(path_mapped _ _ _ _ M At)W U L N Cap Bound Body). }
exact(YbkD _ en a(proj1 M)YcSn(fun _ _=>false)
(returning_tree YeUU 12)(YcSp _ _ en a(proj1 M)Front 12)(YcSo _ en a)
ltac:(intros;discriminate)_ arith_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.

Theorem YfJP {F}(en u:state 64 F):code en=Yi ->
reached arith_body en QB0.scan_body u ->exists buf m,Ya u(strlit "u")buf/\Ya u(strlit "m")m/\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Yf8(Ycuc false)(fun _=>false)(fun f=>bool_decide(f=Y40 false))Decls Parents _ en u _ C
(ltac:(destruct wide;reflexivity):excludes_site(YhU(Ycuc false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)
as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call& (vs&Args&Lookup&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All&Root);pose proof(YaT _ _ All arith_body _ _ _ C ltac:(destruct wide;reflexivity)At)as Good.
assert(Count:YeUt args=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
change(negb(YeUt args)=false)in Good;now apply negb_false_iff in Good. }
destruct(YeUv st args vs Count Args)as(inp&m&d& -> &Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yazj,(QB0.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YP _ _ C _ _ At)in Lookup.
destruct(YeUw _ _ _ _ _ _ _ _ Fn Lookup)as(buf&U&L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import QdJ QGn.
Theorem YfJQ {F}(en z:state 64 F)ws a rv:
mapped en ->FLOOKUP(globals en)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached arith_body en(Yh guestFn_u256_to_digits)u ->
exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) ->
(forall u,reached arith_body en QB0.scan_body u ->YPb u(strlit "d")) ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(YfJO en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(YfJP en u(proj1 M)R)as(buf&m&U&L&Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)Yhq=Some(ValWord ws)).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(proj1 M)
(ltac:(destruct wide;reflexivity):keeps_key Yhq YJ7 arith_body=true)R));exact W.
Qed.

Theorem YfJR {F}(start en u:state 64 F):
code start=Yi ->reached QG.entry_call start arith_body en ->
reached arith_body en QB0.scan_body u ->YPb u(strlit "d").
Proof.
intros C Root R;pose proof(YP _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Yf8(Ycuc false)(fun _=>false)(fun f=>bool_decide(f=Y40 false))Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(YhU(Ycuc false)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)
as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All&Safe&Four&Wide);pose proof(YaT _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YeUo p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];
lazymatch type of Good with YeUp ?q=false=>change(negb(YeUo q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc5 _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=Y40 false/\ Yazl=args)in Call;destruct Call as[_<-].
exact(YeUr st(strlit "b")8 _ _ _(YP _ _ C _ _ Full)Entry(YctT _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(Yc5 _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];
destruct Call as[_<-];[exact(YeUr st(strlit "m")4 _ _ _(YP _ _ C _ _ Full)Entry(YeUg true _ _ C Full))|
exact(YeUr st(strlit "m")16 _ _ _(YP _ _ C _ _ Full)Entry(YeUg false _ _ C Full))].
Qed.

Theorem YfJS {F}(start en z:state 64 F)ws a rv:
mapped start ->reached QG.entry_call start arith_body en ->
FLOOKUP(globals en)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(YfJQ en z ws a rv Me W Room);[|intros u R;exact(YfJR start en u(proj1 M)Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark&_&Decls&Parents&_).
destruct(Yf8(Ycuc true)(fun _=>false)(fun f=>bool_decide(f=Y40 true))Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(YhU(Ycuc true)(fun _=>false))(fun _=>true)arith_body=true)ltac:(destruct wide;reflexivity)R Mark)
as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All&Safe&Pack);pose proof(YaT _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity)At)as Good.
assert(Sel:YeUz p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];
lazymatch type of Good with YeV0 ?q=false=>change(negb(YeUz q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)Yhq=Some(ValWord ws))by
(rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _ Ce(ltac:(destruct wide;reflexivity):keeps_key Yhq YJ7 arith_body=true)At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc5 _ _ _ _ _(proj1 M)Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]];
[exact(YeV2 false start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)|exact(YeV2 true start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k&_&P);pose proof(Yc5 _ _ _ _ _(proj1 M)Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(YeV3 k start st args ls rt ws(proj1 M)Full Wst Call Entry Fit).
Qed.

End Division.
End QbBb.

Module QbBc.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 QSJ QwC Qap Qbz Qgr Qun Qad1 Q6i Qa8 QgG Qbc QaI Qaq Qad2 QhE Qcp QeP Qb8 QqP.
Lemma YfJT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeT s hp child a b ->Ybg s child msg ->YH child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
YeT t hp child a b/\Ybg t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdCy s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yka bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaP s hp r ->Yav owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yep s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(Yet3 s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).

assert(KeepC:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply Around;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Small;unfold Yaa;f_equal;apply Around;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeT;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdH QdX Qd4 Qcg QaF QbF QBo Qid.
Theorem YfJU {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte W((Ev&Cur&Empty&St) &G& (hp&Rows) &Links).
pose proof(YfJT s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt&Lt).
pose proof(Yet4 s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Small;unfold Yj;apply W.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya3,YF,Ybh,Ygq in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbBc.

Module QbBd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw QqO Qt9 QdZ QIY Qa2 Qci Qbu QbX QJF QaXk QB0 QaXj QGn Qab.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaqQ Qay QaB QzZ QB0 QGg QaXh QaXi QfI QQ QaZ QaXj QaXk.
Import extra.
Import QKs QJ1 QKg QGn QHx Qa1 Qaa QaN QIB QHP QG QHl.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbBb QbBc QdX Qa3 Qo2 QaMi Qkw QdJ QaU.
Definition arithmetic_kernel(wide:bool):=if wide then Yh guestFn_u256_mulmod else Yh guestFn_u256_divmod.
Theorem YfJV {F} wide(start s t:state 64 F)ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:
mapped start ->reached QG.entry_call start(arithmetic_kernel wide)s ->YH ev ->
FLOOKUP(globals s)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n bs ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(arithmetic_kernel wide,s)=(r,t) ->Yaf r ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M At Fr Ws Fit L Run Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro key.
exact(YbG key _(Ybx key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfJU s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Gl Dom Byte);[|exact L].
intros addr Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfJS wide start s t ws addr rv M At Ws ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End QbBd.

Module Q4m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H.
Definition division_boundary(f:mlstring):=YcH f||bool_decide(f=strlit "u256_divmod") ||bool_decide(f=strlit "u256_mulmod").
Definition YfJW op:=Yws division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma YfJX site f args:YcH f=true ->YN site f args ->
YcE YA s P site f args.
Proof.
intros Check Here;pose proof(path_mapped _ _ _ _ M Root)as Ms.
intros x p ls rt o z Visit((Ex&Cur&Empty&St) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdD4 x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdD5(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(YoB x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YdDC(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(YoB x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YfJY site f args:division_boundary f=true ->YN site f args ->
YcE YA s P site f args.
Proof.
intros B Here;unfold division_boundary in B;repeat rewrite orb_true_iff in B.
destruct B as[[Stack|Div]|Mul];[exact(YfJX _ _ _ Stack Here)|apply bool_decide_spec in Div;subst f|apply bool_decide_spec in Mul;subst f];
intros x p ls rt o z Visit L Enter Run Good;
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C;
pose proof Enter as(vs&_&Look&_).
- assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(arithmetic_kernel false,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(arithmetic_kernel false)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
apply(YfJV false start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(Yn _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(Yil x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yhq YJ7 YA=true)Entry));exact Ws.
- assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(arithmetic_kernel true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(arithmetic_kernel true)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
apply(YfJV true start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M(Yn _ _ _ _ _ _ Root Entry)Fr);[|exact Fit|exact(Yil x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yhq YJ7 YA=true)Entry));exact Ws.
Qed.
Theorem YfJZ(t:state 64 F)op:
YfJW op=true ->eval s Yaq=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdDF s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfJW,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=Ya0 s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yup YA s P Transport _(YoW _ _ P Transport division_boundary YfJY Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End ArithmeticDispatch.
Example arithmetic_dispatch_bytes:List.forallb(fun i=>YfJW(n2w i))[4;5;6;7;9]=true.
Proof. vm_compute;reflexivity. Qed.
End Q4m.

Module QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH QcP Qid QbBV QbBW QbBY QbBZ QbBX Qd1 QlQ Qcx QaU QbBa.
Import SourceSemantics.
Import Q4m Qmz QcQ Qau Qaj QdJ.
Definition YfJa:list N:=[4;5;6;7;9].
Definition YfJb:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))YfJa))YfJM.




Theorem YfJc input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->List.In(w2n op)YfJa ->
eval s Yaq=Some(ValWord(w2w(op:word 8))) ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(YA,s)=(None,t) ->YlU bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(Y5m input ctxt s0 k s D Site)as(block&ws&B&W&Fit).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfJZ start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End QbBe.

Module QbBf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf QhT Qa2.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->Yhx root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem YfJd:YeR Ysu allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->YaW r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YN site f args ->Yhx root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.QhT.YdiB root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End QbBf.

Module QbBg.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 QSJ QwC Qap Qbz Qgr Qun Qad1 Q6i QgG Qbc QaI Qaq Qad2 QhE Qcp QeP Qb8 QqP QdH QdX Qd4 Qcg QaF QbF QBo Qid QFG QdI Q7w Qa8 Qaz.
Theorem YfJe {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b ret:
YH ev ->code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
Yaj bs tx ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr C Key Ord((Ev&Cur&Empty&St) &G& (hp&Rows) &Links)Run.
destruct Ord as(Lo&Hi).
destruct(Yjp s t(YE bs)ret C Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YdD3 s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr(conj Lo Hi)Dom Byte W)as(Rt&Lt).
pose proof(Ydbi s t _ _ _ _ _ _ _ _ _ _ _ _ G Lo Hi Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Small;unfold Yj;apply W;right.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya3,YF,Ybh,Ygq in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbBg.

Module QbBh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H QbBg Qby Qaz Qca QhP Qo2.
Definition YfJf(f:mlstring):=bool_decide(f=strlit "sk_make").
Section TransientRead.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis Ms:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Order:Yaj bs tx.
Hypothesis Keys:forall q u,reached YA s q u ->installed_key_address u.
Lemma YfJg:YdW YA s P(Yh guestFn_get_transient_storage).
Proof.
refine(Yup YA s P(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)YfJf _ Ms _ _).
2:vm_compute;reflexivity.
intros site f args Check Here x p ls rt r z At L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(YP _ _(proj1 Ms)_ _ At)as C.
assert(D:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
destruct(Keys _ _ At)as(bs' &B&K).
pose proof L as(_& (hp&old&fresh&warm&Ptr&Al&Limit&BsF&TxF&Mf&Top&First&Bs&_) &_).
rewrite Bs in B;injection B as<-.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- apply(YfJe(set_locals ls(dec_clock x))z ev rec bs pl rows n bo arr tx log builder msg fence first a b ret Fr C K Order);[exact(Yil x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
Qed.
End TransientRead.
End QbBh.

Module QbBi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx QqL Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a&&nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) &&nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) &&match k with Some(_,Some(_,(_,h)))=>nocall f h|_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F)q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F)q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~YN q f args.
Proof.
destruct q;cbn[nocall YN];intros N H;try exact H;destruct H as[->_];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F)q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p/\u=s) \/exists v,eval s e=Some v/\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
 
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F)k v:code s=Yi ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key/\code(set_var k v(set_locals(locals s)z))=Yi.
Proof.
intros C(vs&_&L&_)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(Ybx key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Import Qoo QbBc QdX QhP Qo2 QaU.
Theorem YfJh {F} fn(e u z:state 64 F)q args body ls rt r(ev rec kb:word 64)bs pl rows n bo arr tx log builder msg fence first a b:
List.In fn YGH ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
YH ev ->lreach(Yh fn)e q u ->YN q(strlit "u256_to_be32")args ->entry_call u(strlit "u256_to_be32")args body ls rt ->
let en:=set_locals ls(dec_clock u)in
YgT en ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(body,en)=(r,z) ->Yaf r ->YgT z ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros In C Kb Bound Fr R Here En en Live Run Flow;unfold en in*.
assert(Cu:code u=Yi)by exact(Yc2 _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdP7 fn e u q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock u))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YOA kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdP4 entry z kb rv Ce Out ltac:(pose proof(w2n_lt bs);lia)Run)as(Gl&W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfJU entry z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[intros;apply W;right;lia|exact Live].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
End QbBi.

Module QbBj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QbBf QbBh QdP QhT Qa2 Qoo QbBi Qca.
Definition YfJi f:=YcH f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "get_transient_storage").
Example tload_callees_checked:YeR Ysu YfJi(Yh guestFn_op_tload)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tload.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Hypothesis Order:Yaj bs tx.
Hypothesis Keys:forall q u,reached YA s q u ->installed_key_address u.
Theorem YfJj e kb:
reached YA s(Yh guestFn_op_tload)e ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
forall r z,P e ->evaluate(Yh guestFn_op_tload,e)=(r,z) ->YaW r ->P z.
Proof.
intros At Kb Fit;pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(path_mapped _ _ _ _ Ms At)as Me.
refine(YfJd _ e P(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)YfJi _ Me tload_callees_checked).
Unshelve.
intros site f args Check Here x p ls rt o z Reach L En Run Flow.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Reach))as Visit.
unfold YfJi in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Emit]|Get].
- exact(YfJX start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here x p ls rt o z Visit L En Run Flow).
- apply bool_decide_spec in Emit;subst f.
exact(YfJh guestFn_op_tload e x z site args p ls rt o ev rec kb bs pl rows n bo arr tx log builder msg fence first a b(or_intror(or_intror(or_introl eq_refl))) (proj1 Me)Kb Fit Fr Reach Here En(Yil x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)Run Flow).
- apply bool_decide_spec in Get;subst f.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _(proj1 Ms)_ _ Visit)D Look)as ->.
eapply(YfJg s ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Fr Order Keys).
+eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En].
+exact(Yil x(set_locals ls(dec_clock x))ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
+exact Run.
+destruct o;exact Flow||exact Logic.I.
Qed.
End Tload.
End QbBj.

Module QbBk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QbBj Qca Q8O QT7.
Definition YfJk(f:mlstring):=bool_decide(f=strlit "op_tload").
Definition YfJl op:=Yws YfJk 1 op.
Example tload_dispatch_checked:YfJl(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Section TloadDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Hypothesis Order:Yaj bs tx.
Hypothesis Keys:forall q u,reached YA s q u ->installed_key_address u.
Variable kb:word 64.
Hypothesis Kb:FLOOKUP(globals s)Yee=Some(ValWord kb).
Hypothesis Fit:w2n kb+32<=w2n bs.
Lemma YfJm site f args:YfJk f=true ->YN site f args ->YcE YA s P site f args.
Proof.
intros Check Here x p ls rt o z Visit L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(YP _ _(proj1 M)_ _ Root)as Cs.
assert(D:FLOOKUP Yi(strlit "op_tload")=Some([],(Yh guestFn_op_tload,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Cs _ _ Visit)D Look)as ->.
set(e:=set_locals ls(dec_clock x))in*.
assert(At:reached YA s(Yh guestFn_op_tload)e)by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]).
refine(YfJj start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr Order Keys e kb At _ Fit o z(Yil x e ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)Run _).
- change(FLOOKUP(globals e)Yee=Some(ValWord kb));rewrite(proj2(Yak _ _(proj1(proj2(proj2 evm_startup_checks)))_ _ _ _ Cs(eq_refl:keeps_key Yee YeL1 YA=true)At));exact Kb.
- destruct o;exact Flow||exact Logic.I.
Qed.
Theorem YfJn(t:state 64 F)op:
YfJl op=true ->eval s Yaq=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdDF s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfJl,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=Ya0 s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yup YA s P Transport _(YoW _ _ P Transport YfJk YfJm Ms 1)Ms leaf Check en r z At _ Body _).
- exact(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.

End TloadDispatch.
End QbBk.

Module QbBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qjp QaCw QrR Qbd QgN QbD QcY QaEp Qa9 QcU QcG Qdx Qeq.
Local Abbreviation txkey:=(strlit "ts").
Definition YfJo:=Ybnj txkey 72.
Definition YfJp:=Ybnl txkey 72.
Example tx_attempt_checks:
forallb(YaG YfJp Ydj)(functions guestAst)=true/\
excludes_site YfJp Ydj Yem=true/\
forallb(YaG YfJo QcG.writer_family)(functions guestAst)=true/\
forallb(entry_ok txkey QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfJq(low:N)(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g txkey=Some(ValWord w) /\(w=n2w 0 \/low<=w2n w).
Lemma YfJr {F}(s:state 64 F)low:code s=Yi ->YjA(Yks low)s ->YXm(YfJq low)0(Ybni txkey 72)s.
Proof.
intros C(hp&Hp&Floor)r t Run Ok Low(old&Old&OldRange).
unfold Ybni in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72)])as[[p[ls rt]]|]eqn:L;[|injection Run as<- <-;contradiction].
destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res fin]eqn:Body.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(proj2(proj2(proj2 tx_attempt_checks)))as Callees.
assert(G:FLOOKUP(globals fin)txkey=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(Yap _ _ Callees(body,entry)C ltac:(apply(Yaz1 _ _ _ _ _ _ Callees Yew);reflexivity)_ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as<- <-;contradiction|| (exists old;split;assumption)].
destruct(negb _)in Run;[injection Run as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<- <-|injection Run as<- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdT entry fin(n2w 72)v C eq_refl Body)as(ptr&Start&Space&End& -> &_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Start;rewrite Hp in Start;injection Start as<-.
exists hp;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|right;exact(proj1 Floor)].
Qed.
Theorem YfJs {F}(st:state 64 F)low:code st=Yi ->YjA(Yks low)st ->
FLOOKUP(globals st)txkey=Some(ValWord(n2w 0)) ->forall p s,reached Yem st p s ->YfJq low(globals s).
Proof.
intros C Floor Zero;destruct tx_attempt_checks as(Closed&Safe&Obs&Callees).
apply(Ybeg[txkey] (YfJq low)).
- intros g h Same(w&W&Bound);exists w;rewrite(Same _(or_introl eq_refl));auto.
- exact C.
- intros p s At Simple;pose proof(YaT _ _ Closed _ _ _ _ C Safe At)as Good.
unfold YfJp,Ybnl in Good;rewrite Simple in Good;cbn[negb andb]in Good.
destruct(keeps_key txkey(fun _=>true)p)eqn:Keeps;[left;intros k[<-|[]];exact Keeps|right].
assert(Mark:YfJo p=true)by(unfold YfJo;destruct(Ybnj txkey 72 p);[reflexivity|discriminate Good]).
pose proof(Ybnm _ _ _ Mark)as E;subst p.
apply YfJr;[exact(YP _ _ C _ _ At)|].
exact(Yo9 YfJo Yem st s _ low Obs C(proj1(proj2 initialized_tail_checked))Floor At Mark).
- exists(n2w 0);auto.
Qed.
End QbBl.

Module QbBm.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qan Qab Qdm QaVe QdJ.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm Qbk QaT QeL QbE QaB.
Import alignment.
Import QayT Q8O Qawt QT7 Qmz QaJ Qx8 QcQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YfJt:prog 64:=Seq(Assign Global(strlit "ts")(Const(n2w 0)))(panLang.Return(Const(n2w 0))).
Definition YfJu(p:prog 64):=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ts")|_=>false end.
Example tx_zero_reached:prefix_target YfJu[] (Yh guestFn_state_init)=Some YfJt.
Proof. vm_compute;reflexivity. Qed.
Lemma YfJv {F}(s t:state 64 F)ret:evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intro Run;set(root:=Yh guestFn_state_init)in*.
destruct(YgF _ _ _ _ tx_zero_reached root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
destruct(Yrs _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl;rewrite Gl.
destruct(YaD(Assign Global(strlit "ts")(Const(n2w 0)))_ u last ret eq_refl Whole)as(e&T&Done).
change(evaluate(panLang.Return(Const(n2w 0)),e)=(Some(panSem.Return ret),last))in Done;rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _<-.
rewrite evaluate_eqn in T;cbn[evaluate_body eval]in T;destruct(is_valid_value _ _ _ _)in T;[injection T as<-|discriminate T].
cbn[empty_locals set_locals set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YfJw input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem st ->FLOOKUP(globals st)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YfJv _ _ _ Run).
Qed.
End QbBm.

Module QwN.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qan Qab Qdm QaVe QdJ.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm Qbk QaT QeL QbE QaB.
Import alignment.
Import QayT Q8O Qawt QT7 Qmz QaJ Qx8 QcQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbBl QbBm Qca QaC QeE Qaz QgZ Qa8.
Theorem Yfr input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n Yz ->Yaj bs tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block&B&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From))in Bs;rewrite B in Bs;injection Bs as<-.
destruct(YAH start st M(Yae _ _ _ D)Visit)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:YjA(Yks(w2n(YE block)+64))st).
{ exists stop;split;[exact Pt|unfold Yks;lia]. }
destruct(YfJs st _ Cs Floor(YfJw input ctxt s0 k st D Visit)_ _ From)as(w&W&Bound).
rewrite Ts in W;injection W as<-;split;[exact(YlF _ Limit)|].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
End QwN.

Module QEe.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qdo QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qaq Qgb QdA Qec Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QcC Qn9 QpT Qnq Qmn Qv6 Qbo QlA Qvy Qlb QbQ QaH QaQ QaB Qd2 QAK QfV Qub QcF QDp Qib Qbd QrM QY QDD QDE QDL Qbr Qch QDc Qe6 Qcb Qav QbK QDd Qc8 Qey Qan Qab Qdm QaVe QdJ.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm Qbk QaT QeL QbE QaB.
Import alignment.
Import QayT Q8O Qawt QT7 Qmz QaJ Qx8 QcQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qca.
Theorem Ylp input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
reached YA s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YP _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QEe.

Module QbBn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH QcP Qid QbBV QbBW QbBY QbBZ QbBX Qd1 QlQ Qcx QaU QbBa.
Import SourceSemantics.
Import Q4m Qmz QcQ Qau Qaj QdJ QbBe QbBk QwN QayU QEe.
Definition YfJx:=List.filter(fun i=>negb(N.eqb(N.of_nat i)92))YfJb.




Theorem YfJy input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->w2n op=92 ->
eval s Yaq=Some(ValWord(w2w(op:word 8))) ->YlU bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(YA,s)=(None,t) ->YlU bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch(ev&rec&a&b&Fr&Lo&Gap&L)Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
destruct(YJZ input ctxt s0 k s D Site)as(block&key&Al&B&K&Space).
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&Ptr&A&Limit&BsF&TxF&Mf&Top&First&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BsF ltac:(lia))as Ord.
assert(Op:w2w op=(n2w 92:word 64))by(unfold w2w;now rewrite In).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(YfJn start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr Ord(fun q u=>Ylp input ctxt s0 k s q u D Site)key K ltac:(lia)t _ tload_dispatch_checked Fetch Lo Gap L Call).
Qed.
End QbBn.

Module QbBo.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qaq Qbt QcF QaI QaA Qbj QgG Qaz Qbc QkZ QqP.
Lemma YfJz {F}(s:state 64 F)hp r(bs:word 64)base len:
Ybe s hp r ->YZ r base len ->
YU(n2w 88)(w2n bs+80-88)base len ->w2n bs+80<=w2n base.
Proof.
intros(Base&Width&Wide&Rep)Seg Sep.
destruct(YcA s hp _ _ _ _ Rep Base Wide base len Seg)as(Low&Pos&_).
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma YfK0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

Yam s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall row,List.In row(block_rows++[YaF]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Gl Dom Byte Fields W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(Yka bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(YfJz s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QbBo.

Module QbBp.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 QSJ QwC Qap Qbz Qgr Qun Qad1 Q6i Qa8 QgG Qbc QaI Qaq Qad2 QhE Qcp QeP Qb8 QqP QbBo.
Lemma YfK1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YeT s hp child a b ->Ybg s child msg ->YH child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
YeT t hp child a b/\Ybg t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdCy s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yka bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaP s hp r ->Yav owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yep s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(YfJz s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).

assert(KeepC:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply Around;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Small;unfold Yaa;f_equal;apply Around;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeT;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdH QdX Qd4 Qcg QaF QbF QBo Qid.
Theorem YfK2 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaF]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte Fields W((Ev&Cur&Empty&St) &G& (hp&Rows) &Links).
pose proof(YfK1 s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt&Lt).
pose proof(YfK0 s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte Fields W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Small;unfold Yj;apply W.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya3,YF,Ybh,Ygq in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbBp.
