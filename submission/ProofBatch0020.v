From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0014 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0019 ProofBatch0016 ProofBatch0003 ProofBatch0010 ProofBatch0008 ProofBatch0015 ProofBatch0013 ProofBatch0001 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.

Module Qri.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.

Fixpoint Yaoe(p:prog 64):prog 64 :=
match p with
| Seq(Call _ f _)q => if bool_decide(f=strlit "start_child")then p else Yaoe q
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q => Yaoe q
| _ => Skip end.
Definition launch_tail:prog 64:=Seq(Call(Some(None,None)) (strlit "start_child")
[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";
local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)])
(panLang.Return(panLang.Const(n2w 1))).





Fixpoint Yoz(p:prog 64):prog 64 :=
match p with
| DecCall _ _ f _ q => if bool_decide(f=strlit "child_message")then p else Yoz q
| Seq _ q | Dec _ _ _ q => Yoz q
| _ => Skip end.
Definition YaFH:=List.map local_arg["caller";"to";"to";"gas";"reservoir";"value";"call_data";"in_size";"code_address";"code";"code_n";"transfer";"is_static";"disable_pre"].
Lemma YapU : Yoz(Yh guestFn_generic_call)=
DecCall(strlit "cm")One(strlit "child_message")YaFH launch_tail.
Proof. reflexivity. Qed.
Import Qbyt.
End Qri.

Module Ql4.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Import Qqs Qri Qbu Qb6 QPo QqD Qdn QdG.




Definition YTe:=panLang.If(fst(fst Yw8))YOy panLang.Skip.


Import panLang.
Import panProps.
Import extra.
Import Qdr Qav Qap Qa8 Qbl.
Definition launch_args:=match launch_tail with Seq(Call _ _ args)_=>args|_=>[]end.
Local Opaque evaluate source_work Yi.






 
Fixpoint ends_in_return(p:prog 64):bool:=match p with
| Seq _ q=>ends_in_return q|panLang.Return _=>true|_=>false end.
Lemma Yctb {F} p:ends_in_return p=true -> forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate.
- intros Q s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]mid];[discriminate|exact(IHp2 Q mid t E)].
- intros _ s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(_<=?_)|];discriminate.
Qed.
Lemma YblD {F} (s u:state 64 F) :
evaluate(YTe,s)=(None,u) -> u=s /\ source_work YI YTe s=Some 10.
Proof.
unfold YTe;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(fst(fst Yw8)))as[[[w]| | ]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Taken.
- exfalso;exact(Yctb YOy eq_refl _ _ E).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|].
rewrite Ybn;cbn[work_layer];rewrite G,Taken;reflexivity.
Qed.
Lemma YcOb {F} (s t:state 64 F)rv :
evaluate(YTe,s)=(Some(panSem.Return rv),t) -> rv=ValWord(n2w 0).
Proof.
apply(YK8(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun rv=>rv=ValWord(n2w 0))).
- intros e Test st v E;destruct e;try discriminate Test;apply bool_decide_spec in Test;subst;injection E;auto.
- reflexivity.
Qed.



Import Qaa.
End Ql4.

Module QKj.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Import Qqs Qri Qbu Qb6 QPo QqD Qdn QdG.
Definition YZr(p:panLang.prog 64):=match p with panLang.Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_start")|_=>false end.




Import Q7i.


Import QaX Qks Qa8 Qbl QgZ.
Import panLang.
Import panProps.
Import extra.

Definition Yaam:=YkV(strlit "frame_start").


Definition YjA {F} (s:state 64 F):=set_var(strlit "csnap")(ValWord(n2w 0))s.
Local Opaque evaluate source_work Yi Yh.
Lemma Ya9K {F} (s:state 64 F):Ya s(strlit "kind") (n2w 1) ->
evaluate(YfX,YjA s)=(None,YjA s) /\
source_work YI YfX(YjA s)=Some 5.
Proof.
intro K;assert(V:eval(YjA s)(Var Local(strlit "kind"))=Some(ValWord(n2w 1)))by
(change(FLOOKUP((locals s) |+ (strlit "csnap",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 1)));rewrite FLOOKUP_UPDATE;exact K).
set(g:=match YfX with If g _ _=>g|_=>Const(n2w 0)end).
assert(G:eval(YjA s)g=Some(ValWord(n2w 0))).
{ change(eval(YjA s)(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))=Some(ValWord(n2w 0))).
cbn[eval];change(FLOOKUP(locals(YjA s))(strlit "kind")=Some(ValWord(n2w 1)))in V;rewrite V;reflexivity. }
set(b:=match YfX with If _ b _=>b|_=>Skip end).
change(evaluate(If g b Skip,YjA s)=(None,YjA s) /\ source_work YI(If g b Skip)(YjA s)=Some 5).
split;[rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;rewrite evaluate_eqn;reflexivity|
rewrite Ybn;cbn[work_layer];rewrite G;reflexivity].
Qed.




Import Qdr Ql4 Qaa.
Lemma YeuT:lookup_code Yi(strlit "frame_start") (@nil(panSem.v 64))=
Some(Yh guestFn_frame_start,(FEMPTY,One)).
Proof. unfold lookup_code;assert(D:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
rewrite D;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End QKj.

Module QcBv.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Definition Yggx:=YjpY+7651819651708+135.



Definition remaining_launch(flag:panSem.v 64)j:=if bool_decide(flag=ValWord(n2w 1))then j else 0.
Definition Yjp4 {F} (s:state 64 F)op j residual:=
exists f(entry mid:state 64 F)flag work,
(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall) /\
reached(Yh f) (set_locals FEMPTY(dec_clock s)) (Yh guestFn_generic_call)entry /\
evaluate(Yh guestFn_generic_call,entry)=(Some(panSem.Return flag),mid) /\
source_work YI(Yh guestFn_generic_call)entry=Some work /\
residual=remaining_launch flag work /\ 48+j<=Yggx+residual.




Definition Yjqa {F} (s t:state 64 F)e residual :=
match e with opcode_returned b j=>if YcGj b then
exists pc z rv,let at_call:=Ybj(Ya2 s)pc in let entry:=YaY at_call(w2w b)in
eval s(Ya7(strlit "ev")0)=Some pc /\ eval at_call Yan=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ Yl t=Yl z /\
Yjp4 entry(w2n b)j residual else residual=Ya3Z e
| _=>residual=Ya3Z e end.
Inductive launch_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| launch_end s:launch_trace s s[] []
| launch_next s u t e es r rs:Yjqa(dec_clock s)u e r ->
evaluate(YU,dec_clock s)=(None,u) -> launch_trace u t es rs ->
launch_trace s t(e::es) (r::rs).
End QcBv.

Module QaUY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Import Qqs Qri Qbu Qb6 QPo QqD Qdn QdG.
Import QKj Ql4 QcBv Qaa Qa8 Qbl.
Definition Yh1h:=6416369603881+5856480364930.
Definition YjEk {F} f(s:state 64 F)k:=exists entry mid out,
reached(Yh f)s(Yh guestFn_frame_start)entry /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),mid) /\
source_work YI(Yh guestFn_frame_start)entry=Some k.


Definition Yljt {F} (s:state 64 F)e r :=
match e with opcode_returned b _=>if YcGj b then
r=0 \/ exists pc f,eval s(Ya7(strlit "ev")0)=Some pc /\
(w2n b=244 /\ f=guestFn_op_delegatecall \/ w2n b=250 /\ f=guestFn_op_staticcall) /\
let at_call:=Ybj(Ya2 s)pc in
eval at_call Yan=Some(ValWord(w2w b)) /\
YjEk f(set_locals FEMPTY(dec_clock(YaY at_call(w2w b))))r
else r=Ya3Z e | _=>r=Ya3Z e end.
Inductive start_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| start_end s:start_trace s s[] []
| start_next s u t e es r rs:Yljt(dec_clock s)e r ->evaluate(YU,dec_clock s)=(None,u) ->
start_trace u t es rs ->start_trace s t(e::es) (r::rs).
End QaUY.

Module Qoc.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.

Import Qdi Qb6 QG9.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Lemma Yeh0 {F} (s t:state 64 F)rv j:
eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(Yh guestFn_frame_epilogue,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_frame_epilogue)s=Some j ->
Yl t=Yl s /\ j=11.
Proof.
intros Err E W.
cbv[Yh guestFn_frame_epilogue body]in E,W.
lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(Yax6 p _ _ _ _ _(fun a b v H=>Yih p eq_refl a b _ H)E W)
as(mid & g & h & Choose & G & End & H & ->)end.
lazymatch type of Choose with evaluate(If ?test _ _,_)=_=>assert(Off:eval s test=Some(ValWord(n2w 0)))by
(change(eval s(Cmp NotEqual(Ya7(strlit "ev")160) (Const(n2w 0)))=Some(ValWord(n2w 0)));
cbn[eval]in *;rewrite Err;reflexivity)end.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite Off in Choose.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Choose.
rewrite evaluate_eqn in Choose;injection Choose as <-.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);try discriminate End;injection End as _ <-.
rewrite Ybn in G,H;cbn[work_layer]in G;rewrite Off in G;injection G as <-;injection H as <-;split;reflexivity.
Qed.

Definition YoH:prog 64:=match Ybv with If _(Seq _(Seq _(If _ p _)))_=>p|_=>panLang.Skip end.
Example root_finish_quote:Ybsd YI 0 YoH=Some 14.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydcv {F} g a b(s t:state 64 F)k:
eval s g=Some(ValWord(n2w 1)) -> evaluate(If g a b,s)=(None,t) ->
source_work YI(If g a b)s=Some k ->
exists j,evaluate(a,s)=(None,t) /\ source_work YI a s=Some j /\ k=1+operand_steps g+j.
Proof.
intros G E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
rewrite Ybn in W;cbn[work_layer]in W;rewrite G in W.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E,W;rewrite <-Ybn in W.
destruct(YaQ YI a s)as(j & J);rewrite J in W;injection W as <-;exists j;auto.
Qed.
Lemma YkUa {F} (s t:state 64 F)k:
code s=Yi -> Ya s(strlit "done")(n2w 1) ->
eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)) ->
evaluate(Ybv,s)=(None,t) -> source_work YI Ybv s=Some k ->
k<=40 /\ Ya t(strlit "go")(n2w 0).
Proof.
intros C D Err Root E W.
assert(On:eval s(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Ydcv _ _ _ _ _ _ On E W)as(j & Selected & J & K).
destruct(YaaR _ _ _ _ _ Selected J)as(u & a & b & Skip & A & Remaining & B & ->).
rewrite evaluate_eqn in Skip;injection Skip as <-;rewrite Ybn in A;injection A as <-.
destruct(YaaR _ _ _ _ _ Remaining B)as(z & c & d & Epi & Cost & Branch & U & ->).
destruct(YBG _ _ _ _ _ Epi Cost)as(vs & p & ls & sh & rv & fin & g & Args & L & Run & G & -> & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(Yeh0(set_locals ls(dec_clock s))fin rv g Err Run G)as(Data & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(R:eval start(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0))).
{ change(eval(Yl fin) (Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Data;exact Root. }
assert(Ctl:eval start(Cmp Equal(Ya7(strlit "cur_cont")16) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval]in *;rewrite R;reflexivity).
destruct(Ydcv _ _ _ _ _ _ Ctl Branch U)as(h & Finish & H & ->).
assert(Cz:code start=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
pose proof(YZv YI 0 YoH 14 root_finish_quote start h Cz H)as Cheap.
split.
- change(k=4+(1+1+(1+(1+11)+(7+h))))in K;lia.
- destruct(Ya3 _ _ _ _ Finish)as(x & _ & More);destruct(Ya3 _ _ _ _ More)as(y & _ & Put).
destruct(YcU _ _ _ _ Put)as(v & [= <-] & ->);apply YaS.
Qed.

Lemma Yh28 {F} (s t:state 64 F)k:
code s=Yi -> eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) ->
eval s(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)) -> YbM s t k -> 4+k<=75.
Proof.
intros C Err Root(mid & u & j & _ & D & Same & Run & J & End & Which).
assert(Cm:code mid=Yi)by(change(code(Yl mid)=Yi);rewrite Same;exact C).
assert(Em:eval mid(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)))by
(change(eval(Yl mid) (Ya7(strlit "ev")160)=Some(ValWord(n2w 0)));rewrite Same;exact Err).
assert(Rm:eval mid(Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)))by
(change(eval(Yl mid) (Ya7(strlit "cur_cont")16)=Some(ValWord(n2w 0)));rewrite Same;exact Root).
destruct(YkUa mid u j Cm D Em Rm Run J);lia.
Qed.
End Qoc.

Module Qj8.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.

Import Qdi Qb6 QG9.
Import ProtectedGlobal QXV QFl Qdn Qb3 QQ.
Definition journal_key:=strlit "journal_n".
Definition journal_guard:=Cmp Lower(Var Local(strlit "snap")) (Var Global journal_key):exp 64.
Definition journal_body:=match Yh guestFn_state_restore with Seq(While _ p)_=>p|_=>panLang.Skip end.
Definition journal_tail:=match journal_body with Seq _ p=>p|_=>panLang.Skip end.
Definition YcVd f:=if bool_decide(f=strlit "htab_del")then Yeny else YaZ access_leaf_table f.
Import QaP.
Definition Ybtr:=695403911365791095273.
Lemma YdBT:
(globals_check journal_key(routine_keeps_global journal_key 16)journal_tail,YdL YcVd journal_body)
=(true,Some Ybtr).
Proof. vm_compute;reflexivity. Qed.
Lemma YjkW {F}:@Ydk F YcVd.
Proof.
intros f args p sh n Fn Q;unfold YcVd in Q;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;apply(YfNN _ _ _ _ _ Fn);exact Q.
- exact(Yfly _ _ _ _ _ Fn Q).
Qed.
Definition YCO {F} (s:state 64 F):=
match FLOOKUP(locals s)(strlit "snap"),FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word snap)),Some(Val(panSem.Word n))=>w2n n-w2n snap |_,_=>0 end.
Lemma Yaj1 {F} (s:state 64 F)v:
eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
exists snap n,Ya s(strlit "snap")snap /\ FLOOKUP(globals s)journal_key=Some(ValWord n) /\ w2n snap<w2n n.
Proof.
cbn[journal_guard eval];destruct(FLOOKUP(locals s)_)as[[[snap]| | ]|]eqn:S,(FLOOKUP(globals s)_)as[[[n]| | ]|]eqn:N;try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(N.ltb_spec(w2n snap) (w2n n));intros[= <-]NZ;[|contradiction].
exists snap,n;split;[exact S|auto].
Qed.
Lemma YcVc {F} (s u:state 64 F)v:
mapped s -> eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(journal_body,s)=(None,u) -> YCO u < YCO s.
Proof.
intros M Guard Nz Run;destruct(Yaj1 _ _ Guard Nz)as(snap & n & S & N & Less).
destruct(Ya3 _ _ _ _ Run)as(mid & Dec & Restore).
assert(Post:FLOOKUP(globals mid)journal_key=Some(ValWord(n-n2w 1)%w)).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;try discriminate Dec;injection Dec as <-.
unfold journal_key;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(globals_check_sound journal_key _(@Yvk F journal_key 16)journal_tail
(f_equal fst YdBT)mid u _(eq_trans(evaluate_code_invariant _ _ _ _ Dec)(proj1 M))Restore)as Keep.
pose proof(Ybl(strlit "snap")journal_body eq_refl s u None Run I)as L.
unfold YCO;unfold Ya in S;rewrite Keep,L,S,Post,N.
change(w2n(n-n2w 1)%w-w2n snap<w2n n-w2n snap).
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia).
change(w2n n-1-w2n snap<w2n n-w2n snap);lia.
Qed.

Definition YEQ:prog 64:=While journal_guard journal_body.
Definition YgUN n:=7+(4+Ybtr)*n.
Local Opaque access_leaf_table YaZ YcVd Ybtr YdL.
End Qj8.

Module QcBw.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.

Import Qdi Qb6 QG9.
Import ProtectedGlobal QXV QFl Qdn Qb3 QQ.
Import Qj8 Qiz QaP.
Import SourceSemantics Parameters.
Definition YaOX:=strlit "journal".
Definition Yahj(base n:word 64):word 64:=(base+(n-n2w 1)*n2w 32)%w.
Lemma Yjlg {F} (s t:state 64 F)n:
mapped s -> FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate(journal_body,s)=(None,t) ->
exists base,FLOOKUP(globals s)YaOX=Some(ValWord base) /\
FLOOKUP(globals t)YaOX=Some(ValWord base) /\
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w) /\ ordinaryDomain(Yahj base n).
Proof.
intros M N Run;destruct(Ya3 _ _ _ _ Run)as(mid & Dec & Tail).
assert(Mid:mid=set_global journal_key(ValWord(n-n2w 1)%w)s).
{ rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
unfold journal_key in Sub;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-;reflexivity|discriminate Dec]. }
subst mid;set(st:=set_global journal_key(ValWord(n-n2w 1)%w)s)in *.
assert(Cn:FLOOKUP(globals st)journal_key=Some(ValWord(n-n2w 1)%w))by
(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:FLOOKUP(globals st)YaOX=FLOOKUP(globals s)YaOX)by
(unfold st;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdH _ _ _ _ _ _ Tail)as(v & u & Read & Body & Last).
assert(Addr:exists base,FLOOKUP(globals s)YaOX=Some(ValWord base) /\ v=ValWord(Yahj base n)).
{ cbn[eval extra.OPT_MMAP]in Read;unfold YaOX in Cb;unfold journal_key in Cn;rewrite Cb,Cn in Read.
destruct(FLOOKUP(globals s)(strlit "journal"))as[[[base]| | ]|]eqn:R;try discriminate Read.
change(Some(ValWord(base+((n-n2w 1)*n2w 32+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
exists base;split;[exact R|reflexivity]. }
destruct Addr as(base & Base & ->).
destruct(YdH _ _ _ _ _ _ Body)as(cell & z & V & _).
assert(D:memaddrs st(Yahj base n)).
{ cbn[eval]in V;rewrite(YaS st(strlit "r") (Yahj base n))in V.
cbn[ValWord mem_load mem_load_f]in V;destruct(classical_dec _)as[Ok|Bad];try discriminate V;exact Ok. }
assert(Check:globals_check YaOX(routine_keeps_global YaOX 16)journal_tail=true)by(vm_compute;reflexivity).
pose proof(globals_check_sound YaOX _(@Yvk F YaOX 16)_ Check st t _(proj1 M)Tail)as B.
pose proof(globals_check_sound journal_key _(@Yvk F journal_key 16)_(f_equal fst YdBT)st t _(proj1 M)Tail)as K.
exists base;split;[exact Base|split;[rewrite B,Cb;exact Base|split;[rewrite K;exact Cn|]]].
change(memaddrs s(Yahj base n))in D;rewrite(proj2 M)in D;exact D.
Qed.

Definition Ycyg(p:word 64):=let x:=w2n p in
if(sourceBase<=?x) && (x+8<=?heapEnd)then 2+(x-sourceBase)/32 else 1.
Definition Ya5C {F} (s:state 64 F):=
match FLOOKUP(globals s)YaOX,FLOOKUP(globals s)journal_key with
|Some(Val(panSem.Word base)),Some(Val(panSem.Word n))=>Ycyg(Yahj base n)
|_,_=>1 end.
Lemma YkzW base n:ordinaryDomain(Yahj base n) ->
Ycyg(Yahj base(n-n2w 1)%w)<Ycyg(Yahj base n).
Proof.
intro D;pose proof(YBS _ D)as(Lo & Hi).
assert(Next:Yahj base(n-n2w 1)%w=(Yahj base n-n2w 32)%w)
by(unfold Yahj;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
assert(Above:32<=w2n(Yahj base n))by(change(2701131776<=w2n(Yahj base n))in Lo;lia).
unfold Ycyg;rewrite Next,word_sub_w2n by(apply WORD_LS;exact Above).
change(w2n(n2w 32:word 64))with 32.
rewrite(proj2(N.leb_le _ _)Lo),(proj2(N.leb_le _ _)Hi).
destruct(N.leb_spec sourceBase(w2n(Yahj base n)-32)),(N.leb_spec(w2n(Yahj base n)-32+8)heapEnd);
cbn[andb];try lia.

Qed.
Lemma Yjlx {F} (s:state 64 F):Ya5C s<=972029937.
Proof.
unfold Ya5C;destruct(FLOOKUP(globals s)YaOX)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold Ycyg;destruct(N.leb_spec sourceBase(w2n(Yahj base n))),(N.leb_spec(w2n(Yahj base n)+8)heapEnd);cbn[andb];try lia.
change(2701131776<=w2n(Yahj base n))in H;change(w2n(Yahj base n)+8<=33806089704)in H0;unfold sourceBase;lia.
Qed.
Lemma Yjly {F} (s t:state 64 F)v:
mapped s -> eval s journal_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(journal_body,s)=(None,t) -> Ya5C t<Ya5C s.
Proof.
intros M Guard Nz Run;destruct(Yaj1 _ _ Guard Nz)as(_ & n & _ & N & _).
destruct(Yjlg s t n M N Run)as(base & B & B' & N' & Cell).
unfold Ya5C;rewrite B,B',N,N';apply YkzW,Cell.
Qed.

Lemma YlMS {F} (s:state 64 F):0<Ya5C s.
Proof.
unfold Ya5C;destruct(FLOOKUP(globals s)YaOX)as[[[base]| | ]|],(FLOOKUP(globals s)journal_key)as[[[n]| | ]|];try lia.
unfold Ycyg;destruct(_ && _)%bool;lia.
Qed.
Local Opaque Ybtr YcVd YdL.
Lemma YhpC {F} (s t:state 64 F)r k:
mapped s -> evaluate(YEQ,s)=(r,t) -> r<>Some TimeOut ->
source_work YI YEQ s=Some k -> k<=4+(4+Ybtr)*Ya5C s.
Proof.
intros M E Good W;refine(YnI YI journal_guard journal_body
(fun st n=>mapped st /\ n=Ya5C st)Ybtr _(Ya5C s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map & ->)Guard Nz Pos Run Nt;split.
- intros j J;exact(Ye7 _ YjkW _ _(f_equal snd YdBT) (dec_clock st)res u j Map Run Nt J).
- destruct res as[res|];[destruct res|];try exact(YlMS st).
+ exfalso;exact(Yih journal_body eq_refl(dec_clock st)u _ Run).
+ exists(Ya5C u);split;[exact(Yjly(dec_clock st)u v Map Guard Nz Run)|split;[exact(YP _ _ _ _ Run Map)|reflexivity]].
Qed.
Definition YcXw:=YgUN 972029937.
Lemma YgmV {F}:@Ycm F YI(Yh guestFn_state_restore)YcXw.
Proof.
intros s r t k M E Good W;change(evaluate(Seq YEQ(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YEQ(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W;destruct(evaluate(YEQ,s))as[[res|]u]eqn:Loop in E,W.
all:pose proof(N.mul_le_mono_l _ _(4+Ybtr) (Yjlx s))as Cap.
- injection E as <- <-;rewrite <-Ybn in W;destruct(YaQ YI YEQ s)as(j & J);rewrite J in W;injection W as <-.
pose proof(YhpC _ _ _ _ M Loop Good J);change(1+j<=7+(4+Ybtr)*972029937);lia.
- rewrite <-Ybn in W;destruct(YaQ YI YEQ s)as(j & J);rewrite J in W;injection W as <-.
pose proof(YhpC _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+Ybtr)*972029937);lia.
Qed.
End QcBw.

Module QcBx.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.

Import Qdi Qb6 QG9.
Import ProtectedGlobal QXV QFl Qdn Qb3 QQ.
Import Qoc QcBw Qj8 QpK QbP.
Definition Yh29:=List.map strlit[
"refill_frame_state_gas";"frame_halt";"charge_state_gas";"jset";"acct_copy";
"set_account";"htab_item";"htab_del";"jdel";"destroy_storage";
"destroy_account";"modify_state_commit";"set_code";"create_finish";"incorporate_child_on_error";
"min";"credit_state_gas_refund";"set_retdata";"lst_push";"log_append";
"htab_union_into";"incorporate_child_on_success";"address_to_u256";"frame_mem_release";"frame_exception";
"frame_epilogue"].
Definition Yh2E:=access_leaf_table |+ (strlit "state_restore",YcXw).
Definition Ydni:=List.fold_left YtH Yh29 Yh2E.
Definition YkgF repair:=Ydni |+ (strlit "rollback_child_access",repair).
Definition YetJ repair:=YdL(YaZ(YkgF repair)) (Yh guestFn_finish_child).




Import QqD QNH Qek.
Local Opaque access_leaf_table YaZ YcXw YtH YdL.




Local Opaque Ydni.
End QcBx.

Module QG3.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.

Import Qdi Qb6 QG9.
Import ProtectedGlobal QXV QFl Qdn Qb3 QQ.
Import Qoc Qj8 QpK QbP.
Import QcBx QJ QqD QNH Qek Qdt.
Local Opaque Ydni YdL Yi Yh.
Lemma Y8I {F} root(start:state 64 F)m f ps p sh n:
Ykr root start(YaZ m) -> FLOOKUP Yi f=Some(ps,(p,sh)) ->
Ycj root start p n -> Ykr root start(YaZ(m |+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold YaZ in Q;rewrite FLOOKUP_UPDATE in Q;
destruct(decide _)as[->|Dif];[rewrite Fn in D;injection D as _ <- _;injection Q as <-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque YaZ.
End QG3.

Module QUz.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QT QN Qay Qdn Qb6 QqD QaUY QJ QG3 Q7i QQ Qa8 Qbl.
Open Scope N_scope.
Import panLang.
Definition YchS base first p second q n:=
let m:=base |+ (first,n)in
match YdL(YaZ m)p with
|Some j=>YdL(YaZ(m |+ (second,j)))q|None=>None end.
Lemma YhYu {F} root(s:state 64 F)base pre_name params body ret name ps p rt q n cap :
Ykr root s(YaZ base) ->
FLOOKUP Yi pre_name=Some(params,(body,ret)) -> Ycj root s body n ->
FLOOKUP Yi name=Some(ps,(p,rt)) ->
YchS base pre_name p name q n=Some cap -> Ycj root s q cap.
Proof.
intros Base D Paid L;unfold YchS;set(m:=base |+ (pre_name,n)).
assert(M:Ykr root s(YaZ m))by exact(Y8I root s base pre_name params body ret n Base D Paid).
destruct(YdL(YaZ m)p)as[j|]eqn:P;[|discriminate].
intro Q;pose proof(YSo root s _ _ M p j(YVN p)P)as Pj.
pose proof(Y8I root s m name ps p rt j M L Pj)as Env.
exact(YSo root s _ _ Env q cap(YVN q)Q).
Qed.

Abbreviation entry_quote := (YchS YbEw(strlit "run_precompile")
(Yh guestFn_frame_prologue) (strlit "frame_prologue") (Yh guestFn_frame_start)).
Example startup_lookups :
FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yh guestFn_run_precompile,One)) /\
FLOOKUP Yi(strlit "frame_prologue")=Some([],(Yh guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.

Lemma Ykr5 {F} root(s:state 64 F):Ykr root s(YaZ YbEw).
Proof. intros f ps p sh price Fn Price;apply Yfu;exact(@YcL4 F _ _ _ _ _ Fn Price). Qed.
Definition YiCg {F} root(s:state 64 F)pre cap
(paid:Ycj root s(Yh guestFn_run_precompile)pre):
entry_quote pre=Some cap -> Ycj root s(Yh guestFn_frame_start)cap :=
YhYu root s YbEw(strlit "run_precompile") [(strlit "idx",One)]
(Yh guestFn_run_precompile)One(strlit "frame_prologue") [] (Yh guestFn_frame_prologue)One
(Yh guestFn_frame_start)pre cap(Ykr5 root s) (proj1 startup_lookups)paid(proj2 startup_lookups).





Local Opaque YchS Yi YbEw Yh.
End QUz.

Module QLl.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.

Import QJ Qml.
Lemma YfGE {F} (valid:prog 64 -> state 64 F -> Prop)project key guard body limit price
(step:forall s q u,mapped s -> valid(While guard body)s -> child_run(While guard body)s q u -> valid q u)
(next:forall w:word 64,project w<limit -> project(w+n2w 1)%w=project w+1)
(taken:forall(s:state 64 F)v,mapped s -> valid(While guard body)s -> eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:YCE valid body price) :
let p:=While guard body in YCE valid p(YI p+(YI p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set(rank:=fun st:state 64 F=>limit-Yuf project st key).
eapply N.le_trans with(m:=YI p+(YI p+price)*rank s);[|unfold rank;nia].
eapply(YnI YI guard body(fun st j=>valid p st /\ mapped st /\ j=rank st)price);
[|exact(conj Reach(conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u[Here[Map ->]]G nz fuel run ok;split.
- intros h H;exact(cost(dec_clock st)res u h(step _ _ _ Map Here(while_body_run _ _ _ _ G nz ltac:(lia)))Map run ok H).
- destruct(taken _ _ Map Here G nz)as(w & word & lt).
pose proof(YhS _ _ _ stride(dec_clock st)w word)as delta;rewrite run in delta.
unfold rank;rewrite(YvB _ _ _ _ word).
destruct res as[res|];[destruct res|];try solve[lia|contradiction].
exists(limit-project(w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact(YP _ _ _ _ run Map)|rewrite(YvB _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma Yejl {F} (valid:prog 64 -> state 64 F -> Prop)g body b extra
(step:forall s q u,mapped s -> valid(While g body)s -> child_run(While g body)s q u -> valid q u) :
Yagh YI g body b=Some extra -> YCE valid body b ->
YCE valid(While g body) (YI(While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn[Yagh]in Q;match type of Q with context[?l <? ?u]=>destruct(N.ltb_spec l u)as[safe|]end;[|discriminate Q];
destruct(nested_stride _ _)as[[|[x|x|]]|]eqn:S;try discriminate Q;injection Q as <-.
- eapply(YfGE valid w2n);[exact step| | |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change(1 mod dimword 64)with 1;rewrite N.mod_small;lia.
+ intros st v _ _ G nz;destruct(lower_true _ _ _ _ G nz)as(w & upper & word & U & L).
exists w;split;[exact word|pose proof(YbJq _ _ _ U);lia].
- eapply(YfGE valid YfG);[exact step| | |exact S|exact B].
+ intros;apply(YTR _ 1(Y4s g2));lia.
+ intros;eapply Yape;eassumption.
Qed.

Lemma YQU {F} root(start:state 64 F)callee d :
Ykr root start callee -> forall p n,Yl0 callee d p=Some n -> Ycj root start p n.
Proof.
intros env;induction d as[|d IH].
- intros p n;apply YSo;[exact env|apply YVN].
- intros p n;apply Y6m;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn[reached_loops];try exact Logic.I;try solve[split;apply rec|apply rec].
+ intros extra E;cbn[counted_loop_extra]in E.
destruct(normal_quote_using _ _ p)as[price|]eqn:P in E;[|discriminate].
eapply(Yejl(reached root start));[intros;eapply reached_child;eassumption|exact E|exact(IH p price P)].
+ destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QLl.

Module QdhW.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QmR Qdz QU QN QzV Qzp QbvF Qb6 Qdt Qb3 Qay QT QQ QfX Qoy QaH.
Open Scope N_scope.

Import asm.
Import Qwi QbBT QbvG QaP Qa6m QbN.
Import QbBU.
Definition Yfv8:=normal_quote_using(division_loop_extra 2)YaU0(Yh guestFn_bn_divmnu).
Lemma YhMZ {F}:@loop_obligations(division_loop_extra 2)F(Yh guestFn_bn_divmnu).
Proof. cbv[Yh guestFn_bn_divmnu body];division_obligations. Qed.
Theorem YhM0 {F} n:Yfv8=Some n -> @Ycm F YI(Yh guestFn_bn_divmnu)n.
Proof. apply YAk;[apply Ybd9|apply YhMZ]. Qed.
Definition YfRx:=43556142965880123370332700395151978135777.
Example checked_bn_division:Yfv8=Some YfRx.
Proof. vm_compute;reflexivity. Qed.
Import QqD Qdn.
Definition YgQs(m:Yoa):=m |+ (strlit "bn_divmnu",YfRx).
Lemma YkCw {F} m:@Ydk F(YaZ m) -> @Ydk F(YaZ(YgQs m)).
Proof.
intro Env;assert(D:FLOOKUP Yi(strlit "bn_divmnu")=Some(List.map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(Yh guestFn_bn_divmnu,One)))by(vm_compute;reflexivity).
exact(@YmI F m _ _ _ _ _ Env D(@YhM0 F _ checked_bn_division)).
Qed.
End QdhW.

Module Qcpm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QbRl QhI.
Import Qb7T QaDe Qbhp QaI5.
Definition YaK2 {F} (s:state 64 F)k n:=exists a b c d e f,YhX s k[a;b;c;d;e;f] /\ limbs_value[a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition Ye8t {F} fn(pred:N->N->v 64->Prop):=forall(s:state 64 F)k j a b args p ls sh ret t,
code s=Yi -> YaK2 s k a -> YaK2 s j b ->
extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code(code s)fn args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) -> pred a b ret.
Lemma Yhm0 {F} fn p sh(pred:N->N->v 64->Prop):
FLOOKUP Yi fn=Some([(strlit "a",YRc);(strlit "b",YRc)],(p,sh)) ->
(forall(entry t:state 64 F)a b c d e f i j k l m n ret,YhX entry(strlit "a") [a;b;c;d;e;f] ->
YhX entry(strlit "b") [i;j;k;l;m;n] -> evaluate(p,entry)=(Some(panSem.Return ret),t) ->
pred(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;n])ret) -> @Ye8t F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code(a & b & c & d & e & f & X & <-) (i & h & z & l & m & n & Y & <-)A L E.
unfold YhX in X,Y;cbn[limb_args extra.OPT_MMAP eval]in A;rewrite X,Y in A;injection A as <-.
change(lookup_code(code s)fn[six a b c d e f;six i h z l m n]=Some(q,(ls,shape)))in L.
rewrite Code,(YglM _ _ _ a b c d e f i h z l m n D)in L;injection L as <- <- <-.
eapply spec;[| |exact E];unfold YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YhMz {F}:@Ye8t F(strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(YOY(a<?b))).
Proof.
eapply Yhm0 with(p:=Yh guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite(YhMB _ _ _ _ _ _ _ _ _ _ _ _ _ X Y)in E;now injection E.
Qed.
Lemma Ylp8 xs ys c rs k:subtraction_chain xs ys c rs k -> List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma YhMA {F}:@Ye8t F(strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->
exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply Yhm0 with(p:=Yh guestFn_bls_fp_sub_raw)(sh:=Ya9x);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct(YhMC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E)as(rs & carry & chain & ->).
destruct(Ygvk _ _ _ _ chain Order)as[V _];pose proof(Ylp8 _ _ _ _ _ chain)as Len.
do 6(destruct rs as[|? rs];[discriminate Len|]);destruct rs;[|discriminate Len].
do 7 eexists;split;[reflexivity|exact V].
Qed.
End Qcpm.

Module Qb1r.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QaI4 QazA.
Local Opaque evaluate.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition YkgU:exp 64:=panLang.RStruct(List.map(fun w=>panLang.Const w)Yc0E).
Definition Yc2A:=[Var Local r_key;YkgU].
Lemma YeTc {F} (s:state 64 F)a b c d fn body shape args p ls sh :
code s=Yi -> YhX s r_key[a;b;c;d] ->
FLOOKUP Yi fn=Some(YcwW,(body,shape)) ->
extra.OPT_MMAP(eval s)Yc2A=Some args ->
lookup_code(code s)fn args=Some(p,(ls,sh)) ->
let entry:=set_locals ls(dec_clock s)in p=body /\ YhX entry(strlit "a") [a;b;c;d] /\ YhX entry(strlit "b")Yc0E.
Proof.
intros Code R D A L entry;unfold YhX in R;cbn[Yc2A extra.OPT_MMAP eval]in A;rewrite R in A;injection A as <-.
rewrite Code in L;change(lookup_code Yi fn[quad a b c d;quad(n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh)))in L.
rewrite(YcrU fn(strlit "a") (strlit "b")body shape _ _ _ _ _ _ _ _ ltac:(discriminate)D)in L.
injection L as <- <- <-;split;[reflexivity|];split;unfold entry,YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition Yd8L : prog 64 :=Seq(Assign Local r_key(panLang.RStruct[YO3 sa 0;YO3 sa 1;YO3 sa 2;YO3 sa 3]))
(Assign Local c_key(Op Add[Var Local c_key;YO3 sa 4])).
Definition Yd8H:=DecCall sa(Comb[One;One;One;One;One]) (strlit "u256_add_carry")Yc2A Yd8L.
Lemma YfnB {F} (s t:state 64 F)w a b c d k :
YhX s sa[a;b;c;d;k] -> Ya s c_key w ->
evaluate(Yd8L,s)=(None,t) ->
YhX t r_key[a;b;c;d] /\ Ya t c_key(w+k)%w.
Proof.
intros A W E;unfold YhX in A;unfold Yd8L in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval extra.OPT_MMAP YO3]in E;rewrite A in E;cbn in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP YO3 set_kvar set_var set_locals locals]in E;rewrite !FLOOKUP_UPDATE in E.
change(FLOOKUP(locals s)c_key=Some(ValWord w))in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as <-;unfold YhX,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change(Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt(w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma YhVQ w k : 0<w2n w -> w2n k<=1 -> debt(w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change(dimword 64)with radix.
pose proof(w2n_lt w)as B;change(w2n w<radix)in B.
assert(L:(w2n w=?0)=false)by(apply N.eqb_neq;lia);rewrite L.
destruct(N.eq_dec(w2n w+w2n k)radix)as[Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change(0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert(P:(w2n w+w2n k=?0)=false)by(apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma Yfnx {F} (s t:state 64 F)a b c d w :
code s=Yi -> YhX s r_key[a;b;c;d] -> Ya s c_key w -> 0<w2n w ->
evaluate(Yd8H,s)=(None,t) ->
exists i j k l w',YhX t r_key[i;j;k;l] /\ Ya t c_key w' /\
2*debt w'+YaS6 YSn Yaoi(limbs_value[i;j;k;l]) <
2*debt w+YaS6 YSn Yaoi(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
assert(D:FLOOKUP Yi(strlit "u256_add_carry")=Some(YcwW,(Yh guestFn_u256_add_carry,Comb[One;One;One;One;One])))by(vm_compute;reflexivity).
destruct(YeTc _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> & X & Y).
destruct(Yfnt _ a b c d _ _ _ _ X Y)as(i & j & k & l & carry & Result & Small & Balance).
rewrite Run in Result;injection Result as ->.
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in *.
assert(V:YhX entry sa[i;j;k;l;carry])by(unfold entry,YhX;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YfnB entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold YhX;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite(YhVQ w carry NZ Small);destruct Ygyb as(P & M & Half).
eapply Yhxb;try eassumption.
- exact(Yaj6[a;b;c;d]).
- exact(Yaj6[i;j;k;l]).
- unfold debt;destruct(N.eqb_spec(w2n w)0);[lia|];pose proof(w2n_lt w)as B;change(w2n w<radix)in B;lia.
- rewrite N.mul_comm;exact Balance.
Qed.
End Qb1r.

Module Qb71.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QaI4 QazA.
Local Opaque evaluate.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qb1r.
Import asm.
Definition ltp:=strlit "ltp".
Definition Yd0u:prog 64:=Seq(panLang.Call(Some(Some(Local,r_key),None)) (strlit "u256_sub")Yc2A)
(Assign Local c_key(Op Sub[Var Local c_key;Var Local ltp])).
Definition YfbU:=DecCall ltp One(strlit "u256_lt")Yc2A Yd0u.
Lemma Yhd1 {F} (s t:state 64 F)a b c d w :
code s=Yi -> YhX s r_key[a;b;c;d] -> Ya s c_key w -> 0<w2n w ->
evaluate(YfbU,s)=(None,t) ->
exists i j k l w',YhX t r_key[i;j;k;l] /\ Ya t c_key w' /\
2*w2n w'+Ya0B Yaoi(limbs_value[i;j;k;l]) <
2*w2n w+Ya0B Yaoi(limbs_value[a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
assert(D:FLOOKUP Yi(strlit "u256_lt")=Some(YcwW,(Yh guestFn_u256_lt,One)))by(vm_compute;reflexivity).
destruct(YeTc _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L)as(-> & X & Y).
rewrite(Yhlk _ _ _ _ _ _ _ _ _ X Y)in Run;injection Run as <- <-.
set(flag:=YOY(limbs_value[a;b;c;d]<?Yaoi)).
change(evaluate(Yd0u,set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))) )=(None,v))in Tail.
set(entry:=set_var ltp(ValWord flag) (set_locals(locals s) (empty_locals(set_locals ls(dec_clock s)))))in *.
unfold Yd0u in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
destruct(Yauf _ _ _ _ _ Sub)as(args' & p' & ls' & sh' & res & last & A' & L' & Body & Loc).
assert(R':YhX entry r_key[a;b;c;d])by(unfold entry,YhX;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Ds:FLOOKUP Yi(strlit "u256_sub")=Some(YcwW,(Yh guestFn_u256_sub,YgM)))by(vm_compute;reflexivity).
destruct(YeTc entry _ _ _ _ _ _ _ _ _ _ _ Code R' Ds A' L')as(-> & X' & Y').
destruct(Yj0s _ _ _ _ _ _ _ _ X' Y' Body NZ)as(rs & Out & Lower).
destruct(Yd0t _ _ _ Body)as(i & j & k & l & ->).
assert(rs=[i;j;k;l])as -> by(apply YfgI;symmetry;exact Out).
assert(W:Ya mid c_key w)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact C).
assert(B:Ya mid ltp flag)by(unfold Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail;unfold Ya in B,W;rewrite W,B in Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as <-;exists i,j,k,l,(w-flag)%w;split.
- unfold YhX;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Bnd:w2n flag<=w2n w)by(unfold flag,YOY;destruct(_ <? _);change(1<=w2n w) || change(0<=w2n w);lia).
rewrite word_sub_w2n by(apply WORD_LS;exact Bnd).
unfold flag,YOY;destruct(limbs_value[a;b;c;d]<?Yaoi)eqn:Test;cbn zeta in Lower;rewrite Test in Lower;exact Lower.
Qed.
End Qb71.

Module Qcfx.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QaI4 QazA.
Local Opaque evaluate.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qb1r.
Import asm.
Import Qb71.
Lemma YiNF {F} (s t:state 64 F)w :
evaluate(Yh guestFn_u256_add_carry,s)=(Some(panSem.Return w),t) ->
exists a b c d k,w=packed[a;b;c;d;k].
Proof.
intro E;pose proof(Yc7n(Yh guestFn_u256_add_carry)eq_refl s t w E)as Q.
cbn[Yh guestFn_u256_add_carry body]in Q;fold YaE5 in Q.
do 4(let lo:=fresh "lo" in let hi:=fresh "hi" in apply Ye1F in Q;destruct Q as(lo & hi & Q)).
cbn[row_result eval extra.OPT_MMAP Yayb set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;do 5 eexists;reflexivity.
Qed.
Definition ready {F} (s:state 64 F):=exists a b c d w,YhX s r_key[a;b;c;d] /\ Ya s c_key w.
Lemma Yhxm {F} (s t:state 64 F)w : code s=Yi -> Ya s c_key w ->
evaluate(Yd8H,s)=(None,t) -> ready t.
Proof.
intros Code C E;destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
unfold lookup_code in L;rewrite Code,Yd8G in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(YiNF _ _ _ Run)as(i & j & k & l & carry & ->).
set(entry:=set_var sa(packed[i;j;k;l;carry]) (set_locals(locals s)u))in *.
assert(V:YhX entry sa[i;j;k;l;carry])by(unfold entry,YhX;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:Ya entry c_key w)by(unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct(YfnB entry v w _ _ _ _ _ V W Tail)as[R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold YhX|unfold Ya];rewrite End,FLOOKUP_pan_res_var_thm;assumption.
Qed.
Lemma Ylqb {F} (s t:state 64 F)w : code s=Yi -> Ya s c_key w ->
evaluate(YfbU,s)=(None,t) -> ready t.
Proof.
intros Code C E;destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
set(entry:=set_var ltp ret(set_locals(locals s)u))in *.
unfold Yd0u in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(panLang.Call _ _ _,entry))as[[z|]mid]eqn:Sub;[discriminate Tail|].
assert(Cm:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code).
destruct(YeUQ _ _ _ _ _ Yhd2 Cm Sub)as(i & j & k & l & R).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval extra.OPT_MMAP]in Tail.
destruct(FLOOKUP(locals mid)c_key)as[[[cw]| | ]|];try discriminate Tail;
destruct(FLOOKUP(locals mid)ltp)as[[[fw]| | ]|];try discriminate Tail.
cbn in Tail;match type of Tail with context[if ?valid then _ else _]=>destruct valid end;[|discriminate Tail].
injection Tail as <-;exists i,j,k,l,(cw-fw)%w;split.
- unfold YhX;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R.
- unfold Ya;rewrite End,FLOOKUP_pan_res_var_thm;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qcfx.

Module Qcfy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QaI4 QazA.
Local Opaque evaluate.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Local Opaque Yi.
Import Qb1r.
Import asm.
Import Qb71.
Import Qcfx Qb3 Qay QaH QQ Qiz Qib.
Definition YVI(negative:bool) :exp 64 :=
let z:=panLang.Const(n2w 0)in let c:=Var Local c_key in if negative then Cmp Less c z else Cmp Less z c.
Lemma Yf4D {F} neg(s:state 64 F)v : eval s(YVI neg)=Some(ValWord v) -> v<>n2w 0 ->
exists w,Ya s c_key w /\ 0<w2n w.
Proof.
destruct neg;cbn[YVI eval];destruct(FLOOKUP(locals s)c_key)as[[[w]| | ]|]eqn:W;try discriminate;
intros[= <-]NZ;exists w;split;try exact W;destruct(N.eq_dec(w2n w)0)as[Z|];try lia.
all:assert(w=n2w 0)as -> by(apply word_eq_w2n;exact Z);contradiction NZ;reflexivity.
Qed.
Definition YFc(negative:bool):=if negative then Yd8H else YfbU.
Definition Y2Z(negative:bool) (w:word 64)r:=if negative then
2*debt w+YaS6 YSn Yaoi r else 2*w2n w+Ya0B Yaoi r.
Definition Ycjx:=2*radix+3.
Lemma Ykqh neg w r:1+Y2Z neg w r<Ycjx.
Proof.
unfold Ycjx,Y2Z,debt,YaS6,Ya0B;pose proof(w2n_lt w)as B;change(w2n w<radix)in B;
destruct neg,(w2n w=?0),(r<?YSn-Yaoi),(r<?Yaoi);lia.
Qed.
Definition YiaP {F} neg(s:state 64 F)n:=mapped s /\ (n=Ycjx \/ exists a b c d w,
YhX s r_key[a;b;c;d] /\ Ya s c_key w /\ n=1+Y2Z neg w(limbs_value[a;b;c;d])).
Theorem YiaN {F} neg price : @Ycm F YI(YFc neg)price ->
let loop:=While(YVI neg) (YFc neg)in
@Ycm F YI loop(YI loop+(YI loop+price)*Ycjx).
Proof.
intros Paid loop s r t k Map Run Ok Work.
eapply(YnI YI _ _(YiaP neg)price);[|exact(conj Map(or_introl eq_refl))|exact Run|exact Ok|exact Work].
intros st n v out u[M I]G NZ Clock E good;split;[intro h;exact(Paid(dec_clock st)out u h M E good)|].
destruct(Yf4D _ _ _ G NZ)as(w & W & Pos).
assert(Npos:0<n)by(destruct I as[->|(a & b & c & d & cw & R & C & ->)];[unfold Ycjx|];lia).
destruct out as[out|];[destruct out|];try exact Npos.
- exfalso;apply(YFQ(YFc neg)ltac:(destruct neg;reflexivity)_ _ E).
- assert(M':mapped u)by exact(YP _ _ _ _ E(M:mapped(dec_clock st))).
destruct I as[->|(a & b & c & d & cw & R & C & ->)].
+ assert(V:ready u)by(destruct neg;[exact(Yhxm(dec_clock st)u _(proj1 M)W E)|exact(Ylqb(dec_clock st)u _(proj1 M)W E)]).
destruct V as(i & j & k' & l & w' & Rt & Wt).
exists(1+Y2Z neg w' (limbs_value[i;j;k';l]));split;[apply Ykqh|split;[exact M'|right;do 5 eexists;eauto]].
+ assert(cw=w)as -> by(unfold Ya in C,W;rewrite C in W;now injection W).
assert(D:exists i j k' l w',YhX u r_key[i;j;k';l] /\ Ya u c_key w' /\
Y2Z neg w' (limbs_value[i;j;k';l])<Y2Z neg w(limbs_value[a;b;c;d])).
{ destruct neg;[exact(Yfnx(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)|exact(Yhd1(dec_clock st)u _ _ _ _ _(proj1 M)R W Pos E)]. }
destruct D as(i & j & k' & l & w' & Rt & Wt & Lt).
exists(1+Y2Z neg w' (limbs_value[i;j;k';l]));split;[lia|split;[exact M'|right;do 5 eexists;eauto]].
Qed.
End Qcfy.

Module Qb1s.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy QaI5.
Import QaK2 Qay Qb3 Qdx QOO QaER.
Local Opaque evaluate Yi.
Import Qhw Qalo QpK QbP.
Import QED QqD Qb6.
Import Qcfq.
Import Qb7U Qcfy QQ Qdn Qb3 Qay QaH.
Definition YbjA:=YtH YcgL(strlit "p256_fp_reduce").
Definition YejQ c(g:exp 64)b:=option_map(fun cost=>(YI(While g b)+cost)*Ycjx) (YdL c b).
Definition reduction_tail d:=let p:=Yh d in suffix_at(prefix_length p)p.
Definition Yc4R c d:=let p:=Yh d in Yto(prefix_price c(prefix_length p)p)
(normal_quote_using(YejQ c)c(reduction_tail d)).
Lemma YdgI {F} c neg n : @Ydk F c ->
YejQ c(YVI neg) (YFc neg)=Some n ->
@Ycm F YI(While(YVI neg) (YFc neg))
(YI(While(YVI neg) (YFc neg))+n).
Proof.
intros env;unfold YejQ;destruct(YdL c(YFc neg))as[price|]eqn:Q;[|discriminate].
intros[= <-];exact(YiaN neg price(@Ye7 F _ env _ _ Q)).
Qed.
Lemma YgP1 {F} c d n : @Ydk F c -> (d=guestFn_p256_fp_mul \/ d=guestFn_p256_fp_sqr) ->
Yc4R c d=Some n -> @Ycm F YI(Yh d)n.
Proof.
intros env choice;unfold Yc4R;destruct(prefix_price c _ _)as[a|]eqn:A,(normal_quote_using _ _ _)as[b|]eqn:B;try discriminate.
intros[= <-];apply(@prefix_price_sound F _ env _ _ _ A b).
refine(@YAk F _ _ env _ _ _ B).
destruct choice as[->| ->].
all: repeat split;first[exact(@YdgI F c true _ env)|exact(@YdgI F c false _ env)|intro q;first[exact(@YdgI F c true q env)|exact(@YdgI F c false q env)]].
Qed.
Definition Ygx9:=9112691572412518501134.
Definition Ygyc:=9112691572412518500836.
Example checked_reduction_prices :
(Yc4R(YaZ YbjA)guestFn_p256_fp_mul,Yc4R(YaZ YbjA)guestFn_p256_fp_sqr)=
(Some Ygx9,Some Ygyc).
Proof. vm_compute;reflexivity. Qed.
Import QeT Qaiy.
Definition YgP2:=YbjA |+ (strlit "p256_fp_mul",Ygx9) |+ (strlit "p256_fp_sqr",Ygyc).
Local Opaque YcgL Yc4R YaZ.
Lemma YkBa {F} : @Ydk F(YaZ YgP2).
Proof.
assert(env:@Ydk F(YaZ YbjA))by(apply YIh,YcJq).
assert(M:FLOOKUP Yi(strlit "p256_fp_mul")=Some(YcwW,(Yh guestFn_p256_fp_mul,YgM)))by(vm_compute;reflexivity).
assert(S:FLOOKUP Yi(strlit "p256_fp_sqr")=Some([(strlit "a",YgM)],(Yh guestFn_p256_fp_sqr,YgM)))by(vm_compute;reflexivity).
pose proof(@YmI F YbjA _ _ _ _ _ env M(@YgP1 F _ _ _ env(or_introl eq_refl) (f_equal fst checked_reduction_prices)))as mid.
exact(@YmI F _ _ _ _ _ _ mid S(@YgP1 F _ _ _ env(or_intror eq_refl) (f_equal snd checked_reduction_prices))).
Qed.
End Qb1s.

Module Qcpn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy QaI5.
Import QaK2 Qay Qb3 Qdx QOO QaER.
Local Opaque evaluate Yi.
Import Qhw Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Import Qb1s.
Definition Yj0q := List.fold_left YtH
(List.map strlit["p256_fp_add";"p256_fp_sub";"p256_on_curve";"p256_set_infinity";"p256_set_affine";"p256_ec_double";"p256_ec_add_affine"])YgP2.
Definition YaCQ := List.fold_left YtH(List.map strlit["p256_verify";"pre_p256verify"])
(Ybnc Yj0q(strlit "p256_ec_mul2")).
Lemma Ybvy {F} : @Ydk F(YaZ YaCQ).
Proof.
apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)).
apply YdgL,(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)),YkBa.
Qed.
End Qcpn.

Module Qcpo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QQ QbRl Qb3 Qb6 QaH Qay Qdx QpK Qcpn QaJ6 QaDe QaI5.
Definition YaFS key aux:=While(Yaf7 key) (YbUO key aux).
Definition Yfk1:list(word 64):=[n2w 0;n2w 0;n2w 0;n2w 0;n2w 0;n2w 0].
Lemma YlUq a b c d e f:limbs_value[a;b;c;d;e;f]=0 -> [a;b;c;d;e;f]=Yfk1.
Proof. cbn[limbs_value];intro Z;unfold Yfk1;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change(w2n w=0);lia end. Qed.
Lemma YhMR {F} key aux(s:state 64 F) : key<>aux -> code s=Yi ->
YhX s key Yfk1 -> Y7Q s aux -> fst(evaluate(YaFS key aux,s))=Some TimeOut.
Proof.
intros D;remember(clock s)as n eqn:Eq;revert s Eq;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros st Eq Code A X.
assert(G:eval st(Yaf7 key)=Some(ValWord(n2w 1)))by(unfold YhX in A;cbn[Yaf7 YO3 eval extra.OPT_MMAP];rewrite A;reflexivity).
unfold YaFS;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
destruct(clock st=?0)eqn:T;[reflexivity|];apply N.eqb_neq in T;rewrite fix_clock_evaluate.
destruct(evaluate(YbUO key aux,dec_clock st))as[r u]eqn:Run.
destruct(classical_dec(r=Some TimeOut))as[->|Ok];[reflexivity|].
destruct(YedU(dec_clock st)u _ _ _ _ _ _ _ _ _ D Code A X Run Ok)as(-> & Z & Y & _).
pose proof(evaluate_clock _ _ _ _ Run)as Bound;cbn[dec_clock set_clock clock]in Bound.
exact(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)Z Y).
Qed.
Lemma Yg7J {F} (s:state 64 F)key a b c d e f :
YhX s key[a;b;c;d;e;f] ->
eval s(Yaf7 key)=Some(ValWord(YOY(N.even(limbs_value[a;b;c;d;e;f])))).
Proof.
intro H;unfold YhX in H;cbn[Yaf7 YO3 eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(if bool_decide(word_and a(n2w 1)=n2w 0)then n2w 1 else n2w 0))=
Some(ValWord(YOY(N.even(limbs_value[a;b;c;d;e;f]))))).
change(limbs_value[a;b;c;d;e;f])with(w2n a+18446744073709551616*limbs_value[b;c;d;e;f]).
rewrite N.even_add,N.even_mul;change(N.even 18446744073709551616)with true;rewrite Bool.orb_true_l.
assert(Mask:word_and a(n2w 1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64).
{ unfold word_and;change(n2w(N.land(w2n a)1)=(if N.even(w2n a)then n2w 0 else n2w 1):>word 64);destruct(w2n a)as[|[p|p|]];reflexivity. }
rewrite Mask;destruct(N.even(w2n a));reflexivity.
Qed.
Definition YedZ {F} key aux(s:state 64 F)n:=mapped s /\ Y7Q s aux /\ exists a b c d e f,
YhX s key[a;b;c;d;e;f] /\ 0<limbs_value[a;b;c;d;e;f] /\ n=N.log2(limbs_value[a;b;c;d;e;f]).
Lemma YhMM {F} key aux price : key<>aux -> @Ycm F YI(YbUO key aux)price ->
forall(s:state 64 F)r t k n,YedZ key aux s n -> evaluate(YaFS key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(YaFS key aux)s=Some k ->
k<=YI(YaFS key aux)+(YI(YaFS key aux)+price)*n.
Proof.
intros D Paid s r t k n I E nt W;eapply(YnI YI _ _(YedZ key aux)price);[|exact I|exact E|exact nt|exact W].
intros st z v o u(M & X & a & b & c & d & e & f & A & P & ->)G NZ Clock B ok.
split;[intro h;exact(Paid(dec_clock st)_ _ h M B ok)|].
destruct(YedU(dec_clock st)u key aux _ _ _ _ _ _ _ D(proj1 M)A X B ok)as(-> & Post & Y & Keep).
rewrite(Yg7J _ _ _ _ _ _ _ _ A)in G.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:Ev;[|change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as <-;contradiction].
assert(1<limbs_value[a;b;c;d;e;f])by(destruct(limbs_value[a;b;c;d;e;f])as[|[p|p|]];try discriminate Ev;lia).
destruct(Yf5b _ H)as[Pos Less].
exists(N.log2(N.div2(limbs_value[a;b;c;d;e;f])));split;[exact Less|].
split;[exact(YP _ _ _ _ B M)|split;[exact Y|]].
exists(YQy a b),(YQy b c),(YQy c d),(YQy d e),(YQy e f),(word_lsr f 1).
split;[exact Post|];change(0<limbs_value(half_limbs[a;b;c;d;e;f]) /\ N.log2(N.div2(limbs_value[a;b;c;d;e;f]))=N.log2(limbs_value(half_limbs[a;b;c;d;e;f])));rewrite Yb0a;auto.
Qed.
Definition YbUP c key aux :=
option_map(fun cost=>let g:=YI(YaFS key aux)in g+(g+cost)*383) (YdL c(YbUO key aux)).
Theorem Yfv0 {F} c key aux price: @Ydk F c -> key<>aux -> YbUP c key aux=Some price ->
forall(s:state 64 F),mapped s -> Y7Q s key -> Y7Q s aux -> YbV s(YaFS key aux)price.
Proof.
intros env D Q s M(a & b & h & d & e & f & A)X.
destruct(N.eq_dec(limbs_value[a;b;h;d;e;f])0)as[Z|P].
- rewrite(YlUq _ _ _ _ _ _ Z)in A;pose proof(YhMR _ _ _ D(proj1 M)A X)as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- unfold YbUP in Q;destruct(YdL _ _)as[cost|]eqn:B;[|discriminate Q];injection Q as <-.
intros r t k E nt W;set(n:=N.log2(limbs_value[a;b;h;d;e;f])).
assert(I:YedZ key aux s n)by(split;[exact M|split;[exact X|exists a,b,h,d,e,f;split;[exact A|split;[lia|reflexivity]]]]).
pose proof(YhMM key aux cost D(@Ye7 F _ env _ _ B)s r t k n I E nt W)as Paid.
set(g:=YI(YaFS key aux));change(k<=g+(g+cost)*383);eapply N.le_trans;[exact Paid|change(g+(g+cost)*n<=g+(g+cost)*383);apply N.add_le_mono_l,N.mul_le_mono_l].
pose proof(Yaj6[a;b;h;d;e;f])as R;change(limbs_value[a;b;h;d;e;f]<2^384)in R.
assert(Pos:0<limbs_value[a;b;h;d;e;f])by lia;apply(proj1(N.log2_lt_pow2 _ _ Pos))in R;unfold n;lia.
Qed.
Import Qdn.
End Qcpo.

Module QcBy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QQ QbRl Qb3 Qb6 QaH Qay Qdx QpK Qcpn QaJ6 QaDe QaI5.
Import Qcpo.
Theorem YfvZ {F} key aux(s t:state 64 F)a b c d e f :
key<>aux -> code s=Yi -> YhX s key[a;b;c;d;e;f] -> Y7Q s aux ->
evaluate(YaFS key aux,s)=(None,t) ->
exists i j k l m o,YhX t key[i;j;k;l;m;o] /\ halves_to(limbs_value[a;b;c;d;e;f]) (limbs_value[i;j;k;l;m;o]) /\
Y7Q t aux /\ other_locals key aux s t.
Proof.
intro D;remember(clock s)as n eqn:Eq;revert s t a b c d e f Eq.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s t a b c d e f Eq Code H A E.
unfold YaFS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yg7J _ _ _ _ _ _ _ _ H)in E.
destruct(N.even(limbs_value[a;b;c;d;e;f]))eqn:G;cbn[YOY ValWord bool_decide negb]in E.
2:{ injection E as <-;exists a,b,c,d,e,f;split;[exact H|];split;[constructor;exact G|];split;[exact A|red;reflexivity]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(YbUO key aux,dec_clock s))as[r u]eqn:B.
assert(nt:r<>Some TimeOut)by(intros ->;discriminate E).
destruct(YedU(dec_clock s)u _ _ _ _ _ _ _ _ _ D Code H A B nt)as[-> [W[Au Keep]]].
pose proof(evaluate_clock _ _ _ _ B)as bound;cbn[dec_clock set_clock clock]in bound.
destruct(IH(clock u)ltac:(lia)u t(YQy a b) (YQy b c) (YQy c d) (YQy d e) (YQy e f) (word_lsr f 1)
eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ B)Code)W Au E)
as(i & j & k & l & m & o & Ht & Step & At & Tail).
exists i,j,k,l,m,o;split;[exact Ht|];split.
- apply strip_even;[exact G|];change(halves_to(limbs_value(half_limbs[a;b;c;d;e;f])) (limbs_value[i;j;k;l;m;o]))in Step.
rewrite Yb0a in Step;exact Step.
- split;[exact At|];intros name NK NA;rewrite Tail,Keep by assumption;reflexivity.
Qed.
End QcBy.

Module Qcpp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN.
Import QeT Qdx.
Import QaI5 QaJ6 Qb3 QQ QpK Qdn Qb6 QbP Qay Qu6 Qkn.
Import QaMB QbRl Qcpo QcBy Qcpn.
Definition YbC6:=outer_step guestFn_bls_fp_inv_raw.
Definition YcJh:=seq_head YbC6.
Definition YcJl:=seq_head(seq_tail 1 YbC6).
Definition YcJm:=seq_tail 4 YbC6.
Lemma YedT:YbC6=Seq YcJh(Seq YcJl
(Seq(YaFS u_key x1_key) (Seq(YaFS v_key x2_key)YcJm))).
Proof. reflexivity. Qed.
Definition Yfv6 := (YdL(YaZ YaCQ)YcJh,
YdL(YaZ YaCQ)YcJl,YbUP(YaZ YaCQ)u_key x1_key,YbUP(YaZ YaCQ)v_key x2_key,
YdL(YaZ YaCQ)YcJm).
Definition YcgI :=
match Yfv6 with(Some a,Some b,Some c,Some d,Some e)=>Some(1+(a+(1+(b+(1+(c+(1+(d+e))))))))
| _=>None end.

Lemma Yjmq {F} key aux(s t:state 64 F)name : other_locals key aux s t ->
name<>key -> name<>aux -> Y7Q s name -> Y7Q t name.
Proof. intros K D E(a & b & c & d & e & f & V);exists a,b,c,d,e,f;unfold YhX;rewrite K by assumption;exact V. Qed.
Local Opaque YaCQ YaZ YdL YbUP.
Theorem YhMI {F} price : YcgI=Some price ->
forall(s:state 64 F),mapped s -> Y7Q s u_key -> Y7Q s v_key -> Y7Q s x1_key ->
Y7Q s x2_key -> Qdx.YbV s YbC6 price.
Proof.
intros Q s M U V X Y;unfold YcgI,Yfv6 in Q.
destruct(YdL _ YcJh)as[a|]eqn:A;[|discriminate Q].
destruct(YdL _ YcJl)as[b|]eqn:B;[|discriminate Q].
destruct(YbUP(YaZ YaCQ)u_key x1_key)as[c|]eqn:C;[|discriminate Q].
destruct(YbUP(YaZ YaCQ)v_key x2_key)as[d|]eqn:D;[|discriminate Q].
destruct(YdL _ YcJm)as[e|]eqn:E;[|discriminate Q].
injection Q as <-;rewrite YedT;apply Ys3.
- intros r t k;exact(@Ye7 F _ Ybvy _ _ A s r t k M).
- intros t T;rewrite(Ybfk YcJh eq_refl s t T);apply Ys3.
+ intros r u k;exact(@Ye7 F _ Ybvy _ _ B s r u k M).
+ intros u T2;rewrite(Ybfk YcJl eq_refl s u T2);apply Ys3.
* exact(@Yfv0 F _ u_key x1_key _ Ybvy ltac:(discriminate)C s M U X).
* intros mid Run;destruct U as(i & j & k & l & m & n & Us).
destruct(YfvZ u_key x1_key s mid i j k l m n ltac:(discriminate)
(proj1 M)Us X Run)as(i' & j' & k' & l' & m' & n' & Ui & Half & X' & Keep).
pose proof(YP _ _ _ _ Run M)as Mmid.
apply Ys3.
-- apply(@Yfv0 F _ v_key x2_key _ Ybvy ltac:(discriminate)D mid Mmid).
all:eapply Yjmq;[exact Keep|discriminate|discriminate|assumption].
-- intros last R r t' k0;exact(@Ye7 F _ Ybvy _ _ E last r t' k0(YP _ _ _ _ R Mmid)).
Qed.
End Qcpp.

Module QcBz.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QbRl QhI.
Import Qb7T QaDe Qbhp QaI5.
Import Qcpm Qcpp QaMB.
Definition Ydka key other aux aux2 tmp:= DecCall tmp Ya9x(strlit "bls_fp_sub_raw") (limb_args key other)
(Seq(Assign Local key(YcXk tmp)) (panLang.Call(Some(Some(Local,aux),None)) (strlit "bls_fp_sub") (limb_args aux aux2))).
Lemma Yfv5 {F} (s t:state 64 F)key other aux aux2 tmp a b :
key<>tmp -> aux<>tmp -> key<>aux -> code s=Yi -> YaK2 s key a -> YaK2 s other b -> b<=a ->
evaluate(Ydka key other aux aux2 tmp,s)=(None,t) ->
YaK2 t key(a-b) /\ Y7Q t aux /\ other_locals key aux s t.
Proof.
intros KT AT KA Code X Y Le E;unfold Ydka in E.
destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & ret & u & last & A & L & Sub & Tail & End).
destruct(@YhMA F s key other a b _ _ _ _ _ _ Code X Y A L Sub Le)as(i & j & k & l & m & n & carry & -> & Eq).
set(entry:=set_var tmp(packed[i;j;k;l;m;n;carry]) (set_locals(locals s)u))in *.
assert(V:YhX entry tmp[i;j;k;l;m;n;carry])by(unfold YhX,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite(YeHY _ _ _ _ _ _ _ _ _ V)in Tail.
destruct(is_valid_value _ _ _ _);[|discriminate Tail].
set(mid:=set_var key(six i j k l m n)entry)in *.
destruct(Yauf mid last _ _ _ Tail)as(vs & pc & ls2 & shape & value & z & Args & Lookup & Diff & Loc).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sub)Code).
rewrite Cm in Lookup;assert(D:FLOOKUP Yi(strlit "bls_fp_sub")=Some([(strlit "a",YRc);(strlit "b",YRc)],(Yh guestFn_bls_fp_sub,YRc)))by(vm_compute;reflexivity).
rewrite(YeHh _ _ _ _ _ _ _ _ _ D Lookup)in Diff.
destruct(YhMO(set_locals ls2(dec_clock mid))z value Cm Diff)as(p0 & p1 & p2 & p3 & p4 & p5 & ->).
split.
- exists i,j,k,l,m,n;split;[|exact Eq];unfold YhX;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;reflexivity.
- split;[exists p0,p1,p2,p3,p4,p5;unfold YhX;rewrite End,FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;repeat destruct(decide _);congruence || reflexivity|].
intros z0 K A0;rewrite End,FLOOKUP_pan_res_var_thm,Loc;unfold mid,entry;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QcBz.

Module QcSO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QbRl QhI.
Import Qb7T QaDe Qbhp QaI5.
Import Qcpm Qcpp QaMB.
Import QcBz.
Import asm.
Definition YaMz {F} (s:state 64 F)a b:=YaK2 s u_key a /\ YaK2 s v_key b /\ Y7Q s x1_key /\ Y7Q s x2_key.
Lemma Yddb {F} (s t:state 64 F)k n : FLOOKUP(locals t)k=FLOOKUP(locals s)k -> YaK2 s k n -> YaK2 t k n.
Proof. intros Eq(a & b & c & d & e & f & H & V);exists a,b,c,d,e,f;split;[unfold YhX;rewrite Eq;exact H|exact V]. Qed.
Lemma Ydda {F} (s t:state 64 F)k : FLOOKUP(locals t)k=FLOOKUP(locals s)k -> Y7Q s k -> Y7Q t k.
Proof. intros Eq(a & b & c & d & e & f & H);exists a,b,c,d,e,f;unfold YhX;rewrite Eq;exact H. Qed.
Lemma Yhjm {F} (s t:state 64 F)a b :
(forall k,k<>strlit "ult" -> FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
YaMz s a b -> YaMz t a b.
Proof.
intros Loc(U & V & X & Y);repeat split;
first[eapply Yddb;[apply Loc;discriminate|eassumption]|eapply Ydda;[apply Loc;discriminate|eassumption]].
Qed.
Definition Yfv4 : prog 64 :=If(Cmp asm.Equal(Var Local(strlit "ult"))(panLang.Const(n2w 0)))
(Ydka u_key v_key x1_key x2_key(strlit "d")) (Ydka v_key u_key x2_key x1_key(strlit "e")).
Lemma YhMQ : YcJm=DecCall(strlit "ult")One(strlit "bls_fp_lt_raw") [Var Local u_key;Var Local v_key]Yfv4.
Proof. reflexivity. Qed.
Local Opaque Yi evaluate.
Theorem YhMP {F} (s t:state 64 F)a b : code s=Yi ->
YaMz s a b -> N.odd a=true -> N.odd b=true -> evaluate(YcJm,s)=(None,t) ->
exists i j,YaMz t i j /\ Y5J i j<Y5J a b.
Proof.
intros Code I Oa Ob E;rewrite YhMQ in E.
destruct(YOC _ _ _ _ _ _ _ _(or_introl eq_refl)E)as(args & p & ls & sh & w & u & last & A & L & C & Branch & End).
destruct I as(U & V & X & Y).
pose proof(@YhMz F s u_key v_key a b args p ls sh w u Code U V A L C)as ->.
set(entry:=set_var(strlit "ult") (ValWord(YOY(a<?b))) (set_locals(locals s)u))in *.
assert(Mid:YaMz entry a b).
{ eapply(Yhjm s);[|repeat split;assumption].
intros k D;unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Out:forall n m,YaMz last n m -> YaMz t n m).
{ intros n m;apply Yhjm;intros k D;rewrite End,FLOOKUP_pan_res_var_thm;destruct(decide _);congruence. }
assert(Code':code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ C)Code).
destruct Mid as(U' & V' & X' & Y').
unfold Yfv4 in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body eval]in Branch.
assert(G:FLOOKUP(locals entry)(strlit "ult")=Some(ValWord(YOY(a<?b))))by
(unfold entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite G in Branch;destruct(a<?b)eqn:Ord;cbn[YOY ValWord asm.word_cmp bool_decide negb]in Branch.
- apply N.ltb_lt in Ord.
destruct(Yfv5 entry last v_key u_key x2_key x1_key(strlit "e")b a ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' V' U' ltac:(lia)Branch)as[New[Coeff Keep]].
exists a,(b-a);split;[apply Out;repeat split|].
+ eapply Yddb;[apply Keep;discriminate|exact U'].
+ exact New.
+ eapply Ydda;[apply Keep;discriminate|exact X'].
+ exact Coeff.
+ unfold Y5J;apply N.add_lt_mono_l,YdIk;assumption || lia.
- apply N.ltb_ge in Ord.
destruct(Yfv5 entry last u_key v_key x1_key x2_key(strlit "d")a b ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Code' U' V' Ord Branch)as[New[Coeff Keep]].
exists(a-b),b;split;[apply Out;repeat split|].
+ exact New.
+ eapply Yddb;[apply Keep;discriminate|exact V'].
+ exact Coeff.
+ eapply Ydda;[apply Keep;discriminate|exact Y'].
+ unfold Y5J;apply N.add_lt_mono_r,YdIk;assumption.
Qed.
End QcSO.

Module QdhX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QbRl QhI.
Import Qb7T QaDe Qbhp QaI5.
Import Qcpm Qcpp QaMB.
Import QcBz.
Import asm.
Import QOO QcSO Qcpo QcBy Qio Qib Qb3 Qay QQ Qdx Qb6.
Lemma Yfv2 {F} key aux(s t:state 64 F)a : key<>aux -> code s=Yi ->
YaK2 s key a -> Y7Q s aux -> evaluate(YaFS key aux,s)=(None,t) ->
exists n,YaK2 t key n /\ N.odd n=true /\ YarE n<=YarE a /\ Y7Q t aux /\ other_locals key aux s t.
Proof.
intros D Code(i & j & k & l & m & n & A & <-)X E.
destruct(YfvZ key aux s t i j k l m n D Code A X E)as(a & b & c & d & e & f & V & Step & Xt & Keep).
destruct(Yf5m _ _ Step)as[P[Odd Bound]];exists(limbs_value[a;b;c;d;e;f]);split;[|auto].
exists a,b,c,d,e,f;auto.
Qed.
Theorem YhMy {F} (s t:state 64 F)a b :
code s=Yi -> YaMz s a b -> evaluate(YbC6,s)=(None,t) ->
exists i j,YaMz t i j /\ Y5J i j<Y5J a b.
Proof.
intros Code(U & V & X & Y)E;rewrite YedT in E.
destruct(Ypm _ _ _ _ E)as(st & Fst & E1);rewrite(Ybfk YcJh eq_refl s st Fst)in E1.
destruct(Ypm _ _ _ _ E1)as(st2 & Snd & E2);rewrite(Ybfk YcJl eq_refl s st2 Snd)in E2.
destruct(Ypm _ _ _ _ E2)as(mid & Uloop & E3).
destruct(Ypm _ _ _ _ E3)as(last & Vloop & Tail).
destruct(Yfv2 u_key x1_key s mid a ltac:(discriminate)
Code U X Uloop)as(i & Ui & Oi & Li & Xm & Keep).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Uloop)Code).
assert(Vm:YaK2 mid v_key b)by(eapply Yddb;[apply Keep;discriminate|exact V]).
assert(Ym:Y7Q mid x2_key)by(eapply Ydda;[apply Keep;discriminate|exact Y]).
destruct(Yfv2 v_key x2_key mid last b ltac:(discriminate)
Cm Vm Ym Vloop)as(j & Vj & Oj & Lj & Yt & Keep2).
assert(I:YaMz last i j).
{ repeat split;try assumption;first[eapply Yddb;[apply Keep2;discriminate|eassumption]|
eapply Ydda;[apply Keep2;discriminate|eassumption]]. }
destruct(YhMP last t i j(eq_trans(evaluate_code_invariant _ _ _ _ Vloop)Cm)I Oi Oj Tail)
as(n & m & Out & Less);exists n,m;split;[exact Out|unfold Y5J in *;lia].
Qed.

Definition YbUR :=While(panLang.Const(n2w 1))YbC6.
Definition YedX {F} (s:state 64 F)n :=mapped s /\ exists a b,YaMz s a b /\ n=1+Y5J a b.
Lemma Ygtb {F} (s:state 64 F)key n : YaK2 s key n -> Y7Q s key.
Proof. intros(a & b & c & d & e & f & H & V);exists a,b,c,d,e,f;exact H. Qed.
Lemma Yg7K {F} (s:state 64 F)key n : YaK2 s key n -> n<2^384.
Proof. intros(a & b & c & d & e & f & H & <-);exact(Yaj6[a;b;c;d;e;f]). Qed.
Lemma YhMJ {F} : forall s t:state 64 F,evaluate(YbC6,s)<>(Some panSem.Continue,t).
Proof.
rewrite YedT;repeat apply Ye6p;
first[apply Yf4T;reflexivity|apply YaSI|apply YFQ;reflexivity].
Qed.
Local Opaque YcgI.
Lemma YhML {F} price : YcgI=Some price -> forall(s:state 64 F)n,
YedX s n -> YbV s YbUR(YI YbUR+(YI YbUR+price)*n).
Proof.
intros Q s n I r t k E nt W;eapply(YnI YI _ _(@YedX F)price);
[|exact I|exact E|exact nt|exact W].
intros st m g z u(M & a & b & Inv & ->)G NZ Clock Run ok.
split.
- destruct Inv as(U & V & X & Y).
intro j;exact(@YhMI F price Q(dec_clock st)M(Ygtb _ _ _ U) (Ygtb _ _ _ V)X Y z u _ Run ok).
- destruct z as[z|].
+ destruct z;try lia;exfalso;exact(YhMJ _ _ Run).
+ destruct(YhMy(dec_clock st)u _ _(proj1 M)Inv Run)as(i & j & Next & Less).
exists(1+Y5J i j);split;[lia|];split;[exact(YP _ _ _ _ Run M)|exists i,j;auto].
Qed.
Definition YcJi :=option_map(fun p=>let g:=YI YbUR in g+(g+p)*1535)YcgI.
Theorem YhMK {F} n : YcJi=Some n -> forall(s:state 64 F)a b,
mapped s -> YaMz s a b -> YbV s YbUR n.
Proof.
intros Q s a b M I r t k E nt W;unfold YcJi in Q.
destruct YcgI as[p|]eqn:P;[|discriminate Q];injection Q as <-.
assert(Inv:YedX s(1+Y5J a b))by(split;[exact M|exists a,b;auto]).
pose proof(@YhML F p P s _ Inv r t k E nt W)as Bound.
destruct I as[U[V _]];pose proof(YgcX 384 a b ltac:(lia) (Yg7K _ _ _ U) (Yg7K _ _ _ V))as Cap.
set(g:=YI YbUR)in *;change(Y5J a b<=1534)in Cap.
change(k<=g+(g+p)*1535);eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QdhX.

Module QcSP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Import QazA.
Local Opaque evaluate.
Import QeT QN QbMA.
Import QbMB.
Local Opaque Yi evaluate.
Import QbRl QhI.
Import Qb7T QaDe Qbhp QaI5.
Import Qcpm Qcpp QaMB.
Import QcBz.
Import asm.
Import QOO QcSO Qcpo QcBy Qio Qib Qb3 Qay QQ Qdx Qb6.
Import Qcpn QdhX Qhw Qaix Qu6 QdG Qdn QpK.
Definition YcgJ :=Yh guestFn_bls_fp_inv_raw.
Definition Ydj8:=match YcgJ with DecCall _ _ _ _ tl=>tl|_=>panLang.Skip end.
Definition Ydkb :=seq_head Ydj8.
Definition YbUQ :=seq_tail 1 Ydj8.
Definition YedS :=seq_tail 1(drop_declarations YbUQ).
Definition Yed0:=Yh guestFn_bls_fp_is_zero.
Definition YedY :=match YdL(YaZ YaCQ)Yed0,
YdL(YaZ YaCQ)Ydkb,YcJi,
YdL(YaZ YaCQ)YedS with
| Some a,Some b,Some c,Some d=>Some(YI YcgJ+(a+(1+(b+declaration_work YbUQ(1+(c+d))))))|_,_,_,_=>None end.

Lemma Yg6l(v0:v 64):shape_of v0=YRc -> YdXD v0.
Proof.
destruct v0 as[|vs|];try discriminate;intro H.
do 6(let x:=fresh "x" in destruct vs as[|x vs];[discriminate H|];destruct x as[[x]| | ];try discriminate H).
destruct vs;[do 6 eexists;reflexivity|discriminate H].
Qed.
Lemma YhMG {F} (s:state 64 F) (P:state 64 F->Prop) : mapped s ->
(forall u a b,mapped u -> YaMz u a b -> P u) -> checked_declarations s YbUQ P.
Proof.
intros M use;cbn[YbUQ seq_tail Ydj8 YcgJ Yh guestFn_bls_fp_inv_raw body checked_declarations].
intros v Av Sv w Bw Sw i Iv Si j Jv Sj.
destruct(Yg6l v Sv)as(a & b & c & d & e & f & ->).
destruct(Yg6l w Sw)as(h & k & l & m & n & o & ->).
injection Iv as <-;injection Jv as <-.
apply(use _(limbs_value[a;b;c;d;e;f]) (limbs_value[h;k;l;m;n;o]));[exact M|].
repeat split.
- exists a,b,c,d,e,f;split;[unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists h,k,l,m,n,o;split;[unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity].
- exists(n2w 1),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0),(n2w 0);unfold YhX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Local Opaque YaCQ YaZ YdL YcJi.
Lemma Yfv3 {F} price : YedY=Some price ->
forall(s:state 64 F),mapped s ->
Qdx.YbV s YcgJ price.
Proof.
intros Q s M;unfold YedY in Q.
destruct(YdL _ Yed0)as[a|]eqn:Z;[|discriminate Q].
destruct(YdL _ Ydkb)as[b|]eqn:T;[|discriminate Q].
destruct YcJi as[c|]eqn:Loop;[|discriminate Q].
destruct(YdL _ YedS)as[d|]eqn:D;[|discriminate Q].
injection Q as <-;apply(YcAE s(strlit "az")One(strlit "bls_fp_is_zero") [Var Local(strlit "a")]Ydj8 a(1+(b+declaration_work YbUQ(1+(c+d)))));[exact M|].
intros args p ls sh Arg L entry.
assert(Decl:FLOOKUP Yi(strlit "bls_fp_is_zero")=Some([(strlit "a",YRc)],(Yed0,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split.
- intros r t k;exact(@Ye7 F _ Ybvy _ _ Z entry r t k M).
- intros ret u E;set(st:=set_var(strlit "az")ret(set_locals(locals s)u)).
assert(Mu:mapped u)by exact(YP _ entry u _ E M).
change(Qdx.YbV st(Seq Ydkb YbUQ) (1+(b+declaration_work YbUQ(1+(c+d))))).
apply Ys3;[intros r t k;exact(@Ye7 F _ Ybvy _ _ T st r t k Mu)|].
intros v Test;rewrite(Ybfk Ydkb eq_refl st v Test).
apply checked_prefix;apply YhMG;[exact Mu|].
intros mid n m Mm I;change(Qdx.YbV mid(Seq YbUR YedS) (1+(c+d))).
apply Ys3;[exact(@YhMK F _ Loop mid n m Mm I)|].
intros last R r t k;exact(@Ye7 F _ Ybvy _ _ D last r t k(YP _ _ _ _ R Mm)).
Qed.
Definition YedW:=325364813.
Example checked_bls_inverse : YedY=Some YedW.
Proof. vm_compute;reflexivity. Qed.
Import QqD.
Definition Yfv1:=YaCQ |+ (strlit "bls_fp_inv_raw",YedW).
Lemma YhMH {F} : @Ydk F(YaZ Yfv1).
Proof.
assert(D:FLOOKUP Yi(strlit "bls_fp_inv_raw")=Some([(strlit "a",YRc)],(YcgJ,YRc)))by(vm_compute;reflexivity).
apply(@YmI F YaCQ _ _ _ _ _ Ybvy D).
intros s r t k M;exact(@Yfv3 F _ checked_bls_inverse s M r t k).
Qed.
End QcSP.

Module QdhY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Import QhI QaDe QaMB Qbhp.
Import Qaiy QaI5.
Import QaK2 Qay Qb3 Qdx QOO QaER.
Local Opaque evaluate Yi.
Import Qhw Qalo QpK Qdn QbP.
Import QED QqD Qb6.
Import QcSP.
Definition YhMF:=List.map strlit["bls_fp_inv";"g1_normalize";"g1_encode";"bls_g1_add_exec";"pre_bls_g1_add";"fp2_inv";"g2_normalize";"g2_encode";"bls_g2_add_exec";"pre_bls_g2_add";"swu_sqrt_division_fp";"swu_g1";"map_fp_to_g1";"bls_map_fp_to_g1_exec";"pre_bls_map_fp_to_g1";"swu_sqrt_division_fp2";"swu_g2";"map_fp2_to_g2";"bls_map_fp2_to_g2_exec";"pre_bls_map_fp2_to_g2";"bls_g1_msm_exec";"pre_bls_g1_msm";"bls_g2_msm_exec";"pre_bls_g2_msm";"pair_accumulate";"fp6_inv";"fp12_inv";"fp12_final_exp";"bls_pairing_exec";"pre_bls_pairing";"kzg_decompress_g1";"kzg_load_g1";"kzg_verify";"kzg_point_evaluation_exec";"pre_kzg_point_evaluation"].
Definition YcJj:=List.fold_left YtH YhMF Yfv1.
Lemma YhMN {F}:@Ydk F(YaZ YcJj).
Proof. apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)),YhMH. Qed.
End QdhY.

Module QaVP.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qwi QpK Qdn QN QT.
Import Ast.
Open Scope N_scope.
Import QaP.
Import QdhW QED QqD QdhY Qalo.
Definition YdXl key:=Cmp Less(panLang.Const(n2w 0)) (Var Local key):exp 64.
Lemma Ylcg {F} key(s:state 64 F)v:
eval s(YdXl key)=Some(ValWord v) -> v<>n2w 0 -> exists w,Ya s key w /\ 0<w2n w.
Proof.
cbn[YdXl eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:H;try discriminate.
intros A nz;exists w;split;[exact H|];destruct(N.eq_dec(w2n w)0)as[Z|];[|lia].
assert(w=n2w 0)as -> by(apply word_eq_w2n;exact Z);injection A as <-;contradiction nz;reflexivity.
Qed.
Lemma Ylcd {F} key rest b : framed key rest=true ->
let body:=Seq(Ywp key)rest in @Ycm F YI body b ->
let p:=While(YdXl key)body in forall(s:state 64 F)r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work YI p s=Some k ->
k<=YI p+(YI p+b)*Yuf w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(YnI YI _ _(fun st j=>mapped st /\ j=Yuf w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(Ylcg _ _ _ G nz)as(w & local & pos).
rewrite(YvB _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(Ydq6 key rest(dec_clock st)u w _ local keep run I)as step;
exists(w2n w-1);split;[lia|split;[exact(YP _ _ _ _ run Map)|rewrite(YvB _ _ _ _ step);lia]].
Qed.

Definition YdG2 m:=YtH(YgQs m) (strlit "bn_mod").
Lemma YjI8 {F} m:@Ydk F(YaZ m) -> @Ydk F(YaZ(YdG2 m)).
Proof. intro E;apply YIh,YkCw,E. Qed.
Definition YerT c g b:=option_map(fun price=>(YI(While g b)+price)*(dimword 64-1)) (YdL c b).
Definition YerU c:=normal_quote_using(YerT c)c(Yh guestFn_modexp).
Lemma YiGh {F} c n : @Ydk F c -> YerU c=Some n -> @Ycm F YI(Yh guestFn_modexp)n.
Proof.
intro env;apply YAk;[exact env|].
cbn[Yh guestFn_modexp body loop_obligations];repeat split.
match goal with |- forall j,YerT c ?g(Seq ?head ?tail)=Some j -> _ =>
set(rest:=tail);change head with(Ywp(strlit "t"));change g with(YdXl(strlit "t"))end.
intros j;unfold YerT;destruct(YdL _ _)as[price|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E ok W.
pose proof(Ylcd(strlit "t")rest price ltac:(reflexivity) (@Ye7 F _ env _ _ Q)s r t k M E ok W)as H.
eapply N.le_trans;[exact H|apply N.add_le_mono_l,N.mul_le_mono_l];unfold Yuf.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as Lt;change(w2n w<18446744073709551616)in Lt;change(w2n w<=18446744073709551615);lia.
Qed.
Definition YfVL:=2109106183089924738311444891210203504175570656824480969523461.
Definition YfVM:=YdG2 YcJj |+ (strlit "modexp",YfVL).
Example checked_exp_cost:YerU(YaZ(YdG2 YcJj))=Some YfVL.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YcJj YerU YdG2 YaZ.
Lemma YiGi {F}:@Ydk F(YaZ YfVM).
Proof.
pose proof(@YjI8 F YcJj YhMN)as Env.
assert(D:FLOOKUP Yi(strlit "modexp")=Some(List.map(fun k=>(strlit k,One)) ["bp";"blen";"ep";"elen";"mp";"mlen";"out"],(Yh guestFn_modexp,One)))by(vm_compute;reflexivity).
exact(@YmI F _ _ _ _ _ _ Env D(@YiGh F _ _ Env checked_exp_cost)).
Qed.
Definition YLs:=YtH YfVM(strlit "pre_modexp").
Lemma Yar6 {F}:@Ydk F(YaZ YLs).
Proof. apply YIh,YiGi. Qed.
End QaVP.

Module QxP.
Import Base.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qalo QT QN Qay QaH QJ QQ Qdn Qb6 QU Qdx QUz.
Open Scope N_scope.
Import Qml QLl QG3 QaAJ QqD.
Definition YNJ m name:=match FLOOKUP Yi name with
|Some(_, (body,_))=>match Yl0(YaZ m)2 body with
| Some n=>m |+ (name,n)|None=>m end |None=>m end.
Lemma Ya1P {F} root(s:state 64 F)m name :
Ykr root s(YaZ m) -> Ykr root s(YaZ(YNJ m name)).
Proof.
intro Env;unfold YNJ;destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Yl0 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(Y8I root s m name ps b sh j Env D(YQU root s _ 2 Env b j Q)).
Qed.
Definition inverse_table pre:= YGL |+ (strlit "fq12_inv",pre).
Definition check_table pre:=YNJ(inverse_table pre)(strlit "bn254_pairing_check").
Definition YdK8 pre:=YNJ(check_table pre)(strlit "pre_alt_bn128_pairing_check").
Import QaVP.
Local Opaque YGL YLs YaZ Yi Yl0.
Lemma YjiL {F} root(s:state 64 F)inv :
Ycj root s(Yh guestFn_fq12_inv)inv -> Ykr root s(YaZ(inverse_table inv)).
Proof.
intro Inv;apply(Y8I root s YGL(strlit "fq12_inv") [(strlit "d",One);(strlit "a",One)] (Yh guestFn_fq12_inv)One inv).
- intros f ps p rt j D Q;apply Yfu;exact(@Yalc F f ps p rt j D Q).
- vm_compute;reflexivity.
- exact Inv.
Qed.
Lemma Yh58 {F} root(s:state 64 F)inv :
Ycj root s(Yh guestFn_fq12_inv)inv ->Ykr root s(YaZ(YdK8 inv)).
Proof. intro Inv;unfold YdK8,check_table;exact(Ya1P root s _(strlit "pre_alt_bn128_pairing_check") (Ya1P root s(inverse_table inv) (strlit "bn254_pairing_check") (YjiL root s inv Inv))). Qed.

Definition YdzR base imported name p:=match YaZ imported name with
|Some n=>YdL(YaZ(base |+ (name,n)))p|None=>None end.
Lemma Yi77 {F} root(s:state 64 F)base imported name args body rt p cap :
Ykr root s(YaZ base) ->Ykr root s(YaZ imported) ->
FLOOKUP Yi name=Some(args,(body,rt)) ->YdzR base imported name p=Some cap ->
Ycj root s p cap.
Proof.
intros Bas Prices D;unfold YdzR;destruct(YaZ imported name)as[j|]eqn:Q;[|discriminate].
intro Checked;pose proof(Y8I root s base name args body rt j Bas D(Prices name args body rt j D Q))as Env.
exact(YSo root s _ _ Env p cap(YVN p)Checked).
Qed.
Example pairing_declaration:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=
Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YjI7 {F} root(s:state 64 F):Ykr root s(YaZ YLs).
Proof. intros f args p rt j D Q;apply Yfu;exact(@Yar6 F _ _ _ _ _ D Q). Qed.
Definition YhAp {F} root(s:state 64 F)inv cap
(Inv:Ycj root s(Yh guestFn_fq12_inv)inv) :=
Yi77 root s YLs(YdK8 inv) (strlit "pre_alt_bn128_pairing_check")
[] (Yh guestFn_pre_alt_bn128_pairing_check)One YNp cap
(YjI7 root s) (Yh58 root s inv Inv)pairing_declaration.

Abbreviation inverse_dispatch_quote inv := (YdzR YLs(YdK8 inv) (strlit "pre_alt_bn128_pairing_check")YNp).
Definition YjiB:=24199884344845902238829632352856609983107506262228795842481192904.
Definition YfwR:=124199884344845902238829632352856609983107506262228795842481192904.
Example reflected_inverse_quotes:(inverse_dispatch_quote 0,inverse_dispatch_quote(10^65))=
(Some YjiB,Some YfwR).
Proof. vm_compute;reflexivity. Qed.


Definition YhOt {F} root(s:state 64 F)
(Inv:Ycj root s(Yh guestFn_fq12_inv) (10^65)):=
YhAp root s _ _ Inv(f_equal snd reflected_inverse_quotes).
End QxP.

Module QkE.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Definition Yerj:=List.map strlit["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition YbGm:=fold_left YNJ Yerj system_table.
Definition Ycme:=YaZ YbGm.
Definition YcPC:=counted_loop_extra Ycme 1.
Definition YlM8:=[strlit "incorporate_tx_into_block"].
Definition YhpO f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some(0,[f])
else option_map Y4v(Ycme f).
Definition Yhqi:=YdIB YcPC YhpO(Yh guestFn_process_withdrawals).
Definition YcdU:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:Yhqi=Some(YcdU,YlM8).
Proof. vm_compute;reflexivity. Qed.
Import QqD.
Local Opaque system_table.
Lemma Ydt2 {F}:@Ydk F Ycme.
Proof.
unfold Ycme,YbGm;refine(YaBb YNJ(fun m=>@Ydk F(YaZ m))Yerj _ Yerj system_table(fun b H=>H)YfcU).
intros m f Env _;unfold YNJ;destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|exact Env].
destruct(Yl0 _ _ _)as[j|]eqn:Q;[|exact Env].
exact(YmI m f ps b sh j Env D(Yacr _ 2 Env b j Q)).
Qed.
Local Opaque Ycme.
Definition YcFJ(inc:N)f:=if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else Ycme f.
Theorem YlOL {F} root(start:state 64 F)inc:
Ycj root start(Yh guestFn_incorporate_tx_into_block)inc ->
Ycj root start(Yh guestFn_process_withdrawals) (YcdU+inc).
Proof.
intro Merge.
assert(Env:Ykr root start(YcFJ inc)).
{ intros f ps p sh n D;unfold YcFJ;destruct(bool_decide _)eqn:F0.
- apply bool_decide_spec in F0;subst;intros[= <-];use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block(@nil(mlstring*shape))One Merge.
- intros Q;apply Yfu;exact(Ydt2 _ _ _ _ _ D Q). }
assert(Q:YU1(fun _:mlstring=>inc)Yhqi(normal_quote_using YcPC(YcFJ inc) (Yh guestFn_process_withdrawals))).
{ apply YeMx;intro f;unfold YhpO,YcFJ;destruct(bool_decide _);[|apply Yaew].
intros c[= <-];unfold open_value;cbn[fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change(normal_quote_using YcPC(YcFJ inc) (Yh guestFn_process_withdrawals)=Some(YcdU+(inc+0)))in Q;rewrite N.add_0_r in Q.
refine(YSo root start YcPC(YcFJ inc)Env _ _ _ Q).
unfold Yh;cbn[guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold YcPC in P;cbn[counted_loop_extra]in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p)eqn:Row;[|discriminate]end.
exact(Yd1Z _ _ _ _ P(Yacr _ 0 Ydt2 _ _ Row)).
Qed.
End QkE.

Module Qyp.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QFl QqD.
Definition access_leaf_table:=Ya1b |+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit["htab_item";"htab_has"].
Definition Yflm:=fold_left YtH access_helpers access_leaf_table.
Definition access_check:=Yh guestFn_validate_block_access_list_gas_limit.
Definition Yhtq:=Yl0(YaZ Yflm)2 access_check.
Definition YdfY:=1792744387588633399111040715717100026696692364388999.
Lemma Yhtr:Yhtq=Some YdfY.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ya1b.
Lemma Yhtn {F}:@Ydk F(YaZ Yflm).
Proof.
apply(YaBb YtH(fun m=>@Ydk F(YaZ m))access_helpers
(fun a b H _=>YIh a b H)access_helpers access_leaf_table(fun b H=>H)).
apply(YmI Ya1b(strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)]
(Yh guestFn_htab_find_leaf)One 167189148973);[apply YcEV|vm_compute;reflexivity|].
apply(@Ya4y F _(2+YAg));[vm_compute;reflexivity|exact YcXt].
Qed.
Theorem YhLf {F}:@Ycm F YI access_check YdfY.
Proof. exact(Yacr _ 2 Yhtn _ _ Yhtr). Qed.
End Qyp.
