From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0019 ProofBatch0016 ProofBatch0005 ProofBatch0009 ProofBatch0012 ProofBatch0007 ProofBatch0004 ProofBatch0003 ProofBatch0011 ProofBatch0006 ProofBatch0014 ProofBatch0017 ProofBatch0018 ProofBatch0020 ProofBatch0021 ProofBatch0010 ProofBatch0015 ProofBatch0008 ProofBatch0013 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qyd.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QbV QvX Qs4 Qek Qa1 Qca QaK Qac QU QY QcZ Qa7.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import QbN QdG QZ QaF Qdu Qdi Qay QaH Qrd Qak Qbp Qbj Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ydyc {F} (s:state 64 F):=eval s(Ya7(strlit "ev")104)=Some(ValWord(n2w 0)).



Lemma YiZA {F} (s t:state 64 F)k:
Ydyc s ->evaluate(Ygf,s)=(None,t) ->source_work YI Ygf s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1))s /\ (k=9 \/ k=16).
Proof.
intros Halt E W;destruct(Ych9 _ _ _ _ _ E W)as[(-> & ->)|(j & Next & J & ->)].
- split;[reflexivity|left;reflexivity].
- rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next.
rewrite Ybn in J;cbn[work_layer]in J.
lazymatch type of Next with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 1)))by
(change(eval s(Cmp asm.Equal(Ya7(strlit "ev")104)(Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold Ydyc in Halt;cbn[eval]in *;rewrite Halt;reflexivity);rewrite Off in Next,J end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Next,J.
destruct(YcU _ _ _ _ Next)as(v & [= <-] & ->).
split;[reflexivity|right;injection J as <-;reflexivity].
Qed.

Lemma YiZD {F} (s t:state 64 F)k:
Ydyc s ->evaluate(YU,s)=(None,t) -> source_work YI YU s=Some k ->
YbM s t k.
Proof.
intros Stop E W;destruct(YatD _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(YaaR _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
destruct(YiZA(Ya2 s)mid j Stop Sel J)as(-> & Cases).
exists(set_var(strlit "done")(ValWord(n2w 1))(Ya2 s)),u,h.
split;[exact Sel|split;[apply Qbd.YaS|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
Definition Ygre {F} (s:state 64 F):=Ydyc s \/Y5A s.



Fixpoint stop_work es:=match es with
| []=>0 | e::tl=>(match e with opcode_returned b _=>if bool_decide(b=n2w 0)then Ya3Z e else 0 | _=>0 end)+stop_work tl end.
End Qyd.

Module QiV.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import words.
Import Qbj Qa1 Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2.
Import Qyd.
Definition executing {F} (s:state 64 F):=if classical_dec(Ygre s)then false else true.
Definition YiPA {F} (s:state 64 F)gas depth:=exists root rec stack live,
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\pending_refunds s root rec stack /\
YgjS s live /\gas=live+YkBH stack /\depth=N.of_nat(List.length stack).
Definition Yoc {F} (s:state 64 F):=exists w,eval s Yap=Some(ValWord w) /\ w<>n2w 0.
Definition YkWe g d(exec:bool):=1+4*g+2*d+(if exec then 1 else 0).








Definition row_inv {F} root(start s:state 64 F)j:=
reached root start Ycc s /\ mapped s /\
((~Yoc s /\ j=0) \/ exists g d,YiPA s g d /\ j=YkWe g d(executing s)).




Import Qdx Qu6 QA7 Qrp.
End QiV.

Module QBa.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QbV QvX Qs4 Qek Qa1 Qca QaK Qac QU QY QcZ Qa7.
Open Scope N_scope.

Local Opaque evaluate Yi.
Definition YjYU(ev addr:word 64):=forall i,List.In i YdCa ->addr<>(ev+n2w i)%w.
End QBa.

Module QqQ.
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
Import Qoc QbIL QbU Qa2 Qaf ProtectedGlobal Qs4 QJ.




Lemma YMG {F} (s t:state 64 F):evaluate(YoH,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Ya3 _ _ _ _ E)as(x & A & More);destruct(Ya3 _ _ _ _ More)as(y & B & D).
assert(Assign:forall k n e(st u:state 64 F),evaluate(Assign k n e,st)=(None,u) ->memory u=memory st).
{ intros k n e st u;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate.
intros[= <-];destruct k;reflexivity. }
rewrite(Assign _ _ _ _ _ D),(Assign _ _ _ _ _ B);exact(Assign _ _ _ _ _ A).
Qed.
End QqQ.

Module Qcy.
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
Local Opaque Ydni YdL Yi.
Import QG3 Qbj Qa1 Qdi Qek.
Lemma YeF {F} (s:state 64 F):
Yal Yap s=true -> exists w,eval s Yap=Some(ValWord w) /\ w<>n2w 0 /\ clock s<>0.
Proof.
unfold Yal;destruct(eval s Yap)as[[[w]| | ]|]eqn:Guard;try discriminate.
intros Both;apply Bool.andb_true_iff in Both as(Test & Time);exists w;split;[reflexivity|].
apply Bool.negb_true_iff in Test,Time;apply N.eqb_neq in Time;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact Time].
Qed.
Definition YcY {F} (s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))s.
Lemma YasN {F} (s:state 64 F):
reached(Yh guestFn_run_frames)s Ycc(YcY s).
Proof.
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply dec_run;reflexivity].
Qed.
End Qcy.

Module QdhZ.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbp Qrd QgZ Qay QaH QdG QU QT QN Qav Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qar1 QbMD QahO QajO QaM Qbu QQ.
Import QbIL Qbtc QaFd Qek Qa1 Qdi QaK Qca Qak Qbj Qac Qcy QbvI Qbyu QbRt QaUY.



Definition YiDO {F} (s:state 64 F)e fee:Prop:=match e with
| opcode_returned b j=>if YcGj b then
exists pc z rv f paid next inner before after amount,
let at_call:=Ybj(Ya2 s)pc in
let entry:=YaY at_call(w2w b)in
eval s(Ya7(strlit "ev")0)=Some pc /\eval at_call Yan=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\source_work YI dispatcher entry=Some j /\
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\fee=w2n amount /\
Yflo(Yh f) (set_locals FEMPTY(dec_clock entry))paid next inner before after amount /\
(Yi3R(after_access(Yh f))next ->YkJD f next inner before after amount)
else fee=0
| _=>fee=0 end.




Inductive reservation_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| reservation_end s:reservation_trace s s[] []
| reservation_next s u t e es fee fees:
YiDO(dec_clock s)e fee ->evaluate(YU,dec_clock s)=(None,u) ->
reservation_trace u t es fees ->reservation_trace s t(e::es) (fee::fees).
End QdhZ.

Module Qdh0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import Qs4 QqQ QbIL QdhZ QcW Qdi Qa1 Qek Qbj QbRt Qcy Qa5 QJ Qaa Qa8 QY QU Qak QT QN QQ Qay QaH Qbyu QbvI.
Open Scope N_scope.

Definition root_credit {F} (s:state 64 F)root n:=exists r b,
Yj s root 64=panSem.Word r /\Yj s root 72=panSem.Word b /\n=w2n r+w2n b.
End Qdh0.

Module QpQ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU Qak QaX Qat Qap Qae Qaw Qs4 QgB QY Qa2 QcW Qmo QZ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.









Theorem Yi3v {F} (s t:state 64 F)parent prev msg len reg bank ret:
mapped s ->Y7 s ->w2n msg+176<=scratchStart ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word reg ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
Yj t rec 16=panSem.Word(n2w 0) /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
w2n rec+104<=w2n child /\w2n child+280<=dimword 64 /\
Yj t child 64=panSem.Word reg /\Yj t child 72=panSem.Word bank /\YgjS t(w2n reg+w2n bank).
Proof.
intros Map(hp & fp & sp & (Hp & Fp & Sp) & Lo & Cap & Floor & Order & _)Range Ev Cur K Msg Len Fit G B Run.
destruct(Y09 _ _ _ _ _ _ _(proj1 Map)Ev Cur K Msg Run)as(child & rec & Ret & Active & Current & P & V & Kind & Payload).
destruct(YRU s t parent(n2w 0)msg fp sp len reg bank ret Map Ev(ex_intro _ prev Cur)K Msg Fp Sp Order
ltac:(left;lia)ltac:(pose proof(w2n_lt fp);lia)Len Fit G B Run)
as(p & _ & Result & _ & Gap & _ & Reg & Bank & r & Rc & Pos).
rewrite Ret in Result;injection Result as <-;rewrite Current in Rc;injection Rc as <-.
exists child,rec;split;[exact Ret|split;[exact Current|split;[exact Kind|split;[exact Active|split;[exact Pos|split;[pose proof(w2n_lt sp);lia|split;[exact Reg|split;[exact Bank|]]]]]]]].
exists child,rec,reg,bank,0;repeat first[assumption|split|lia];apply saved_root;try lia;try exact Kind;pose proof(w2n_lt sp);lia.
Qed.
End QpQ.

Module Qci.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM Qbu QJ Qag.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem YfW {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\Yx t=Yx u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t & Tail & Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t & Tail & Mem);destruct H0 as(vs & Args & Look & Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End Qci.

Module QfD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QpQ QaM Qci Qbl Qbu Qag QJ Qaa Qa8 Qc2 Qam QaQ QN QT QU Qak QY Qs4 Qaw QQ.
Open Scope N_scope.

Definition open_mark:=Yfy "child".
Definition YnZ:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)]
(Seq Skip(Seq preparation prepared)).
Example YdID:prefix_target open_mark[strlit "msg"]Ycl=Some YnZ.
Proof. reflexivity. Qed.


Local Opaque Ycl preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:
FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->
lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->
pc=Yh guestFn_frame_open /\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
End QfD.

Module Qun.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import words.
Import Qbj Qa1 Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2.

Import QiV QBa QbV Qyd Qrd Qbp Qbw Qdi QaK Qca QU Qa7 Qek Qac QqQ Qdh0 QfD.
Local Opaque Yi evaluate dispatcher.
Definition YfaG:list N:=[0;104].
Definition YdaQ:=List.map strlit["pc_add"].
Definition Ygxo(ev addr:word 64):=forall i,List.In i YfaG ->addr<>(ev+n2w i)%w.
Lemma Yha8 {F} (s t:state 64 F)j ev:
panSem.code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Ysm(dec_clock s)t(opcode_returned(n2w 0)j) ->
globals t=globals s /\forall addr,Ygxo ev addr ->memory t addr=memory s addr.
Proof.
intros C Ev(pc & z & rv & _ & _ & Work & Run & End).
set(en:=YaY(Ybj(Ya2(dec_clock s))pc)(w2w(n2w 0:word 8)))in Work,Run.
assert(Op:Ya en(strlit "op")(n2w 0))by reflexivity.
pose proof(YfRd en z ev rv j C Op Ev Run Work)as(Globals & _).
pose proof(f_equal(@globals 64 F)End)as G;change(globals t=globals z)in G.
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
split;[exact(eq_trans G Globals)|].
destruct(YkK _ _ _ stop_route en Op)as(_ & Path & _).
rewrite Path in Run;destruct(Yakn _ _ en z rv C Yha9 Run)as(v & u & Body & Mem & _).
intros addr Sep;rewrite M,Mem.
set(entry:=set_locals FEMPTY(dec_clock en))in Body.
assert(Calls:List.forallb(YcBP(Ydv YdaQ)YfaG)YdaQ=true)by reflexivity.
assert(Check:frame_writes(Ydv YdaQ)YfaG(Yh guestFn_op_stop)=true)by reflexivity.
assert(Glob:List.forallb(Qa2.preserves_key(strlit "ev")2)YdaQ=true)by(vm_compute;reflexivity).
pose proof(@Yyb F YdaQ 2 Glob)as Env.
pose proof(YAI(Yh guestFn_op_stop)entry ev _ _ addr C Ev Env(YvH _ _ Calls)Check Sep)as Safe.
exact(YgH(Yh guestFn_op_stop)entry addr C Safe(_,_) (reached_root _ _)eq_refl _ _ Body).
Qed.
End Qun.

Module Qeq.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Definition Yasi(ev addr:word 64):=w2n addr<w2n ev \/ w2n ev+280<=w2n addr.
Lemma YvO(p:word 64)i:w2n p+i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia;apply N.mod_small;exact H. Qed.
Lemma YSA ev addr i:Yasi ev addr ->w2n ev+280<=dimword 64 ->i<280 ->
addr<>(ev+n2w i)%w.
Proof. intros Sep End I ->;unfold Yasi in Sep;rewrite YvO in Sep by lia;lia. Qed.
End Qeq.

Module QFP.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qa1 Qek Qac Qbp Qay QaC.
Import extra.
Import Qek Qbp Qay QaH.
Definition YaDl(op:word 8):=match YfR(w2w op)dispatcher with
|Some(_,Some(Raise _ _))=>true|_=>false end.


Lemma Yiux {F} (s t:state 64 F)op rv:
Ya s(strlit "op")(w2w op) ->YaDl op=true ->
evaluate(dispatcher,s)<>(Some(panSem.Return rv),t).
Proof.
intros Op;unfold YaDl;destruct(YfR(w2w op)dispatcher)as[[n[leaf|]]|]eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(YkK _ _ _ R s Op)as(_ & Route & _);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Theorem YgVK {F} (s t:state 64 F)op j:
Ysm s t(opcode_returned op j) ->YaDl op=false.
Proof.
intros(pc & z & rv & _ & _ & _ & Run & _);destruct(YaDl op)eqn:B;[|reflexivity].
exfalso;refine(Yiux(YaY(Ybj(Ya2 s)pc)(w2w op))z op rv _ B Run).
unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QFP.

Module QeO.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qa1 Qek Qac Qbp Qay QaC.
Import extra.
Import Qek Qbp Qay QaH.
Import QFP Qac Qbj Qdi Qdu Qnr QAI.
Import Qat QaJ Qdt.
Local Opaque Yi Yh evaluate.
Lemma YahN(nm:mlstring)(v:panSem.v 64):
list.LIST_REL(fun p e=>snd p=shape_of e) [(nm,One)] [v] ->exists w,v=ValWord w.
Proof.
intros Sh;inversion Sh as[|x y xs ys Eq Tail];subst x y xs ys.
destruct v as[[w]|fs|name fs];[exists w;reflexivity|discriminate Eq|discriminate Eq].
Qed.
Lemma Yg9 {F} (s t:state 64 F)exn:
code s=Yi ->FLOOKUP(locals s)(strlit "err")=Some exn ->
evaluate(Yve,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(Yh guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\Yl t=Yl u.
Proof.
intros C Err Call;destruct(QaH.YaQ YI Yve s)as(h & H).
destruct(YBG _ _ _ _ h Call H)as(vs & b & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn[Yve extra.OPT_MMAP eval]in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YahN _ _ Shape)as[err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End QeO.

Module QbL.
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
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Import Qdw.
Import QqB Qjm QVC.
Definition YcyA {F} f(s:state 64 F) :=
forall hp fp sp m,YaL s hp fp sp ->Ya s(strlit "m")m ->
(f=strlit "heap_release" ->YsP m) /\
(f=strlit "frame_mem_release" ->YU8 sp m) /\
(f=strlit "scratch_release" ->YdUf fp m).
Import QeO.
Lemma YdY f name(vs:list(panSem.v 64))pc ls sh expected rt:
FLOOKUP Yi f=Some([(name,One)],(expected,rt)) ->
lookup_code Yi f vs=Some(pc,(ls,sh)) ->
exists m,vs=[ValWord m] /\ FLOOKUP ls name=Some(ValWord m) /\ pc=expected.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|discriminate].
intros[= <- <- <-];apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct vs as[|v[|v' vs]];try discriminate A.
- inversion Shape.
- destruct(YahN _ _ Shape)as[m ->];exists m;repeat split.
change(FLOOKUP(FEMPTY |+ (name,ValWord m))name=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence.
- inversion Shape as[|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
Theorem YkgX {F} f vs pc ls sh(s t:state 64 F)value:
List.In f Yace ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->code s=Yi ->
base_addr s=n2w sourceBase ->Y7 s ->YcyA f(set_locals ls s) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->Y7 t.
Proof.
intros Listed L C Base Arenas Marks Run;cbn[Yace List.map List.In]in Listed.
destruct Listed as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- assert(D:FLOOKUP Yi(strlit "mem_init")=Some([],(Yh guestFn_mem_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(YeAe(set_locals ls s)t value Base Run).
- assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(n & _ & Arg & ->).
exact(Yi3s(set_locals ls s)t n value Arenas C Arg Run).
- destruct(YdY _ _ _ _ _ _ _ _ YbfC L)as(m & -> & Arg & Body).
destruct Arenas as(hp & fp & sp & P & O).
exact(YgRR _ _ _ s t m value L(proj1(Marks hp fp sp m P Arg)eq_refl) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj P O))))Run).
- assert(D:FLOOKUP Yi(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(n & _ & Arg & ->).
exact(YbyL(set_locals ls s)t n value Arenas C Arg Run).
- assert(D:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(m & _ & Arg & ->).
destruct Arenas as(hp & fp & sp & P & O);exists hp,fp,m.
exact(YkLG(set_locals ls s)t hp fp sp m value P O Arg(proj2(proj2(Marks hp fp sp m P Arg))eq_refl)Run).
- assert(D:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(n & _ & Arg & ->).
exact(YcQX(set_locals ls s)t value C Arenas Run).
- assert(D:FLOOKUP Yi(strlit "frame_mem_release")=Some([(strlit "m",One)],(Yh guestFn_frame_mem_release,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(m & _ & Arg & ->).
destruct Arenas as(hp & fp & sp & P & O);exists hp,m,sp.
exact(YkLF(set_locals ls s)t hp fp sp m value P O Arg(proj1(proj2(Marks hp fp sp m P Arg))eq_refl)Run).
Qed.
End QbL.

Module QaSf.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Definition Ycmg:exp 64:=panLang.Const(n2w 1).
Definition YLm:=While Ycmg YDj.


Definition Ybvq:=YI YLm+(YI YLm+pass_cost)*14.
Lemma YepF {F} (s:state 64 F):YUt s<=13.
Proof. unfold YUt;destruct(FLOOKUP(locals s)(strlit "r1"))as[[[b]|fields|name fields]|];try solve[cbn;lia].
apply YeRS;intros j k J K;lia.
Qed.


Local Opaque YDj YI source_work evaluate YUt.
End QaSf.

Module QaFO.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Fixpoint normal_tail(mark:prog 64->bool) (key:mlstring) (p:prog 64):option(prog 64):=
if mark p then Some p else match p with
| Dec k _ _ q|DecCall k _ _ _ q=>if bool_decide(key=k)then None else normal_tail mark key q
| Seq _ q=>normal_tail mark key q
| _=>None end.
Lemma YgsR {F} mark key p target:normal_tail mark key p=Some target ->
forall root(start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\
evaluate(target,u)=(None,last) /\ memory t=memory last /\
FLOOKUP(locals t)key=FLOOKUP(locals last)key.
Proof.
induction p;intros Q root start st t Reach E;cbn[normal_tail]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- destruct(bool_decide _)eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate E].
match type of E with context[bool_decide ?test]=>destruct(bool_decide test)eqn:Shape end;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
destruct(IHp Q _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail)
as(u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_dec;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change(FLOOKUP(res_var(locals z) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Same|];[subst;assert(B:bool_decide(m=m)=true)by(apply bool_decide_spec;reflexivity);congruence|exact Loc].
- destruct(QaY.Ya3 _ _ _ _ E)as(z & A & Tail).
destruct(IHp2 Q _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))Tail)
as(u & last & Path & R & Run & Mem & Loc);exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct(bool_decide _)eqn:Different;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
destruct(IHp Q _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail)
as(u & last & Path & R & Run & Mem & Loc).
exists u,last;split;[eapply after_bind;eassumption|]. split;[exact R|split;[exact Run|split;[exact Mem|]]].
change(FLOOKUP(res_var(locals endst) (m,FLOOKUP(locals st)m))key=FLOOKUP(locals last)key);rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Same|];[subst;assert(B:bool_decide(m=m)=true)by(apply bool_decide_spec;reflexivity);congruence|exact Loc].
Qed.
Definition Yad2(p:prog 64):=match YgP0 p with Some _=>true|None=>false end.
Example inverse_normal_tail:normal_tail Yad2(strlit "r1")YDj=Some YJr.
Proof. reflexivity. Qed.
Lemma YeQc {F} root(start s t:state 64 F):
reached root start YDj s ->evaluate(YDj,s)=(None,t) ->
exists u last,caller_path Yad2 YJr u YDj s /\
reached root start YJr u /\ evaluate(YJr,u)=(None,last) /\
YUt t=YUt last.
Proof.
intros R E;destruct(YgsR _ _ _ _ inverse_normal_tail _ _ _ _ R E)as(u & last & Path & Here & Run & Mem & Loc).
exists u,last;repeat split;try assumption;unfold YUt;rewrite Loc.
destruct(FLOOKUP(locals last)(strlit "r1"))as[[[b]|fields|name fields]|];try reflexivity;exact(YdON _ _ b Mem).
Qed.
End QaFO.

Module QaGr.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Definition Yf4y(p:prog 64):=match p with If _ panLang.Break panLang.Skip=>true|_=>false end.
Lemma Yf4O {F} p(s t:state 64 F):Yf4y p=true ->evaluate(p,s)=(None,t) ->t=s.
Proof.
destruct p;try discriminate;destruct p1;try discriminate;destruct p2;try discriminate;intros _ E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try discriminate E;congruence.
Qed.
Fixpoint incoming_slot(mark:prog 64->bool)key(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k)) && incoming_slot mark key b
|Seq a b=>(Yf4y a || framed key a) && incoming_slot mark key b
|_=>false end.
Lemma YbsG {F} mark key target(u:state 64 F)p s :
caller_path mark target u p s ->incoming_slot mark key p=true ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intros Check;[reflexivity|..];cbn[incoming_slot]in Check;rewrite H in Check;
apply Bool.andb_true_iff in Check as[Left Tail];rewrite(IHcaller_path Tail).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);congruence|reflexivity].
- apply Bool.orb_true_iff in Left as[G|Fr];[rewrite(Yf4O _ _ _ G H0);reflexivity|exact(Ybl _ _ Fr _ _ _ H0 Logic.I)].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;exfalso;apply Bool.negb_true_iff in Left;assert(B:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);congruence|reflexivity].
Qed.
Definition Yd9t:=match YDj with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example pass_initial_degree:YDj=DecCall(strlit "d1")One(strlit "fq_poly_deg")
[Var Local(strlit "r1");Const(n2w 13)]Yd9t.
Proof. reflexivity. Qed.
Example keeps_initial_degree:incoming_slot Yad2(strlit "d1")Yd9t=true.
Proof. reflexivity. Qed.
Local Opaque Yd9t YJr Yi evaluate.
Lemma Yk3a {F} (s u:state 64 F)base n:
code s=Yi ->Ya s(strlit "r1")base ->YxS s base ->
n<13 ->Ya u(strlit "d1")(n2w n) ->
caller_path Yad2 YJr u YDj s ->n<YUt s.
Proof.
intros C B Access Cap D Path;rewrite pass_initial_degree in Path;inversion Path;subst.
pose proof(YbsG _(strlit "d1")_ _ _ _ H10 keeps_initial_degree)as Same.
unfold Ya in D;rewrite Same in D;cbn[set_var set_locals locals]in D;rewrite FLOOKUP_UPDATE in D;injection D as ->.
destruct H5 as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(Yh guestFn_fq_poly_deg,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H7 with evaluate(_,?entry)=_=>set(ent:=entry)in H7 end.
destruct(Ydwa ent mid base _ C eq_refl eq_refl Access H7)as[[Z _]|(d & Small & V & NZ & _)].
- injection Z as Eq;change(n mod dimword 64=18446744073709551615)in Eq;rewrite N.mod_small in Eq by(change(n<18446744073709551616);lia);lia.
- injection V as Eq;change(n mod 18446744073709551616=d mod 18446744073709551616)in Eq;rewrite !N.mod_small in Eq by lia;subst d.
unfold YUt;rewrite B;exact(YkaW s base n Cap NZ).
Qed.
End QaGr.

Module QFD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi QmR.
Import Qzp.
Local Opaque evaluate.
Definition YfPR := match YfPT with If g _ _=>g|_=>Const(n2w 0)end.
Lemma YfPV {F} (s t:state 64 F)n exit :
Ya s(strlit "n")n -> evaluate(YafJ,s)=(Some exit,t) -> exit=panSem.Return(ValWord n) \/ exit=Error.
Proof.
intros Nw E;change YafJ with(Seq(If YfPR(panLang.Return(Var Local(strlit "n")))Skip) (Ywp(strlit "n")))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s YfPR)as[[[bit]| | ]|];try solve[injection E as <- <-;auto].
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Nw in E;destruct(_<=?_)in E;injection E as <- <-;auto.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[Ywp evaluate_body]in E;destruct(eval s _);[destruct(is_valid_value _ _ _ _)| ];try discriminate;injection E as <- <-;auto.
Qed.

Lemma Yiuj {F} (s t:state 64 F)n ret :
Ya s(strlit "n")n ->
evaluate(While(positive_guard(strlit "n"))YafJ,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
remember(clock s)as fuel;revert s n Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s n -> Slot E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s _)as[[[bit]| | ]|]eqn:G;try discriminate;destruct(negb _)eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:bit<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(Ybv8 _ _ _ G Nz)as(w & W & Pos);unfold Ya in W;rewrite Slot in W;injection W as <-.
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(YafJ,dec_clock s))as[r u]eqn:B.
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
pose proof(YeoA(dec_clock s)n Slot)as Delta;rewrite B in Delta.
destruct r as[res|].
- destruct(YfPV(dec_clock s)u n res Slot B)as[Good|Bad];subst res;[injection E as <- <-;exists n;split;[reflexivity|lia]|discriminate].
- destruct(IH(clock u)ltac:(lia)u _ eq_refl Delta E)as(v & -> & Bound);exists v;split;[reflexivity|].
all:rewrite word_sub_w2n in Bound;[change(w2n(n2w 1:word 64))with 1 in Bound;lia|apply WORD_LS;change(1<=w2n n);lia].
Qed.

Theorem Ydr7 {F} (s t:state 64 F)n ret :
Ya s(strlit "n")n -> evaluate(Yh guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists w,ret=ValWord w /\ w2n w<=w2n n.
Proof.
intros Slot E;change(Yh guestFn_digits_len)with(Seq(While(positive_guard(strlit "n"))YafJ) (panLang.Return(Const(n2w 0))))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While _ _,s))as[[res|]u]eqn:L;[destruct res;try discriminate;injection E as -> ->;eapply Yiuj;eassumption|].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as <- <-;exists(n2w 0);split;[reflexivity|apply N.le_0_l]|discriminate].
Qed.

Import Qay QaH QxH Qoy.
Example digits_work_coefficients :
loop_prices YI(Yh guestFn_digits_len)=Some(7,22).
Proof. reflexivity. Qed.

Theorem Yiui {F} (s t:state 64 F)n r k :
Ya s(strlit "n")n ->
evaluate(Yh guestFn_digits_len,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(Yh guestFn_digits_len)s=Some k ->
k<=7+22*w2n n.
Proof.
intros Slot Run NT Work;pose proof(Yas0 _ _ _ _ s k digits_work_coefficients Work)as Bound.
rewrite Run in Bound;cbn[snd]in Bound.
assert(Ticks:clock s<=w2n n+clock t).
{ change(Yh guestFn_digits_len)with(Seq(While(positive_guard(strlit "n"))YafJ) (panLang.Return(Const(n2w 0))))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While _ _,s))as[o u]eqn:L.
assert(Good:o<>Some TimeOut)by(intro Eq;subst o;injection Run as <- <-;contradiction).
pose proof(YfPU _ _ _ L Good)as B;rewrite(YvB w2n _ _ _ Slot)in B.
destruct o;[injection Run as <- <-;exact B|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;exact B. }
lia.
Qed.

Import QJ.
Local Opaque Yi Yh.
Lemma length_lookup(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))body ptr(n:word 64)prog ls rt :
FLOOKUP tab(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(body,One)) ->
lookup_code tab(strlit "digits_len") [ptr;ValWord n]=Some(prog,(ls,rt)) ->
prog=body /\ FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros Decl Look;unfold lookup_code in Look;rewrite Decl in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
split;[reflexivity|]. change(FLOOKUP((FEMPTY |+ (strlit "p",ptr)) |+ (strlit "n",ValWord n)) (strlit "n")=Some(ValWord n)).
rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Yiuh {F} (s:state 64 F)ptr len n prog ls rt :
code s=Yi -> eval s len=Some(ValWord n) ->
entry_call s(strlit "digits_len") [ptr;len]prog ls rt ->
prog=Yh guestFn_digits_len /\ Ya(set_locals ls(dec_clock s)) (strlit "n")n.
Proof.
intros Code Len(args & Read & Look & _);cbn[extra.OPT_MMAP]in Read;rewrite Len in Read.
destruct(eval s ptr);[injection Read as <-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite Code in Look;exact(length_lookup _ _ _ _ _ _ _ Decl Look).
Qed.
End QFD.

Module QAq.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QFD QaM QcN Qhj QU QJ QT QN Qa8 Qay QaH QdG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition scan_body:=Yh guestFn_digits_divmod.
Definition scan_suffix:=match find_binding(strlit "mm")scan_body with
|Some(DecCall _ _ _ _ p)=>p|_=>Skip end.
Definition local_arg k:exp 64:=Var Local(strlit k).
Definition YbgD k ptr len p:prog 64:=
DecCall(strlit k)One(strlit "digits_len") [local_arg ptr;len]p.
Definition YbkC:=YbgD "n" "v" (Const(n2w 8))
(YbgD "mm" "u" (local_arg "m")scan_suffix).
Definition YiNi(p:prog 64) := match p with DecCall key _ _ _ _=>bool_decide(key=strlit "n")|_=>false end.
Example YahF : prefix_target YiNi[strlit "m"]scan_body=Some YbkC.
Proof. reflexivity. Qed.







Definition scan_keys:=map strlit["mm";"n"].
Definition Ylhm(p:prog 64) := match p with Seq(If _ _ _)_=>true|_=>false end.
Definition below:=Cmp Lower(local_arg "mm") (local_arg "n").
Definition shorter:=If below(Call None(strlit "digits_to_u256") [local_arg "u"])Skip.
Definition division_tail:=match scan_suffix with Dec _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Example YewN : prefix_target Ylhm scan_keys scan_suffix=Some(Seq shorter division_tail).
Proof. reflexivity. Qed.
Definition division_args:=map local_arg["q";"r";"u";"mm";"v";"n"].


Definition YVP:=Call(Some(None,None)) (strlit "divmnu")division_args.
Definition YbGN:=Call None(strlit "digits_to_u256") [local_arg "r"].


Definition Yajt:=map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"].
Lemma division_lookup(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))body q r u(mm:word 64)v(n:word 64)pc ls rt :
FLOOKUP tab(strlit "divmnu")=Some(Yajt,(body,One)) ->
lookup_code tab(strlit "divmnu") [q;r;u;ValWord mm;v;ValWord n]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls(strlit "m")=Some(ValWord mm) /\ FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
set(slots:=((((((FEMPTY |+ (strlit "q",q)) |+ (strlit "r",r)) |+ (strlit "u",u)) |+ (strlit "m",ValWord mm)) |+ (strlit "v",v)) |+ (strlit "n",ValWord n))).
split;[reflexivity|];change(FLOOKUP slots(strlit "m")=Some(ValWord mm) /\ FLOOKUP slots(strlit "n")=Some(ValWord n));unfold slots;rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.

Lemma Yixl {F} (s:state 64 F)n m args :
Ya s(strlit "n")n -> Ya s(strlit "mm")m ->
extra.OPT_MMAP(eval s)division_args=Some args ->
exists q r u v,args=[q;r;u;ValWord m;v;ValWord n].
Proof.
intros N M A;change(eval s(local_arg "n")=Some(ValWord n))in N;change(eval s(local_arg "mm")=Some(ValWord m))in M.
cbn[division_args map extra.OPT_MMAP]in A;rewrite M,N in A.
destruct(eval s(local_arg "q")), (eval s(local_arg "r")), (eval s(local_arg "u")), (eval s(local_arg "v"));try discriminate.
injection A as <-;eauto 8.
Qed.



Definition YbPp:=[(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])].
Lemma Yk1G(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))body u(m:word 64)d pc ls rt :
FLOOKUP tab(strlit "digits_divmod")=Some(YbPp,(body,Comb[One;One;One;One])) ->
lookup_code tab(strlit "digits_divmod") [u;ValWord m;d]=Some(pc,(ls,rt)) ->
pc=body /\ FLOOKUP ls(strlit "m")=Some(ValWord m).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
split;[reflexivity|];change(FLOOKUP(((FEMPTY |+ (strlit "u",u)) |+ (strlit "m",ValWord m)) |+ (strlit "d",d)) (strlit "m")=Some(ValWord m)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Definition YbLA:=[local_arg "u";Const(n2w 8);local_arg "b"].


Lemma Yj0R {F} (s:state 64 F)args :
extra.OPT_MMAP(eval s)YbLA=Some args ->
exists u d,args=[u;ValWord(n2w 8);d].
Proof.
intro A;cbn[YbLA extra.OPT_MMAP]in A.
change(eval s(Const(n2w 8)))with(Some(ValWord(n2w 8:word 64)))in A.
destruct(eval s(local_arg "u")), (eval s(local_arg "b"));try discriminate.
injection A as <-;eauto.
Qed.
End QAq.

Module Qab.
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
Import QaY QbvG QAq Qdx Qu6 QdG Qaix QbN QaC.
Local Opaque evaluate.
Definition Ye7T:exp 64:=Cmp Equal(local_arg "n") (panLang.Const(n2w 1)).
Definition Ye7N:prog 64:=Assign Local(strlit "j") (local_arg "m").
Definition short_finish:prog 64:=Seq(panLang.Store(local_arg "r") (local_arg "k")) (panLang.Return(panLang.Const(n2w 0))).
Definition YdXe:prog 64:=Dec(strlit "d")One(panLang.Load One(local_arg "v"))
(Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq Ye7N(Seq YcaT short_finish))).
Definition Yjx7:=match Yh guestFn_divmnu with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition Yepy:=Seq(If Ye7T YdXe panLang.Skip)Yjx7.
Example div_dispatch_shape : Yh guestFn_divmnu=
Dec(strlit "i")One(panLang.Const(n2w 0)) (Dec(strlit "j")One(panLang.Const(n2w 0))Yepy).
Proof. reflexivity. Qed.

Fixpoint ends_with_return(p:prog 64) := match p with
|panLang.Return _=>true |Dec _ _ _ b|Seq _ b=>ends_with_return b| _=>false end.
Lemma YdtH {F} p : ends_with_return p=true -> forall s t:state 64 F,
evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Check st fin E.
- destruct(YdH _ _ _ _ _ _ E)as(val & u & _ & Body & _);exact(IHp Check _ _ Body).
- destruct(Ya3 _ _ _ _ E)as(u & _ & Body);exact(IHp2 Check _ _ Body).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate.
Qed.

















Import QJ.
Lemma path_mapped {F} root(s:state 64 F)p t :
mapped s -> reached root s p t -> mapped t.
Proof.
intros M R;induction R;[exact M|];destruct H;try exact IHR;
match goal with E:evaluate(_,?src)=(_,?dst) |- _=>exact(YP _ src dst _ E IHR)end.
Qed.
End Qab.

Module QaET.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaSf Qb6.
Definition inverse_body:=Yh guestFn_fq12_inv.
Definition YgcS(post:N)(p:prog 64):option N:=match p with
| While(panLang.Const _)_=>Some Ybvq | While _ _=>Some post|_=>None end.
Definition YgEG:=match marked_regions(YgcS 0)inverse_body with _::(p,_)::_=>p|_=>panLang.Skip end.


Abbreviation final_loop_quote := (Yl0(YaZ YGL)2 YgEG).
Definition Ykcb:=37876.


Abbreviation inverse_quote := (region_quote(YgcS Ykcb) (fun _ _=>None) (YaZ YGL)inverse_body).
Definition Yb1L:=177627395532729877925206767894319362694054.


Local Opaque YgEG YLm Ybvq region_quote YaZ YGL inverse_body.
End QaET.

Module QayZ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Definition YdTG {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,
n<13 /\lead<YgS /\YamW lead inv /\Yzn a b /\Yzn qb a /\Yzn qb b /\
YcOQ s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\YXm s a 13 v /\
Ya s(strlit "s0")x /\Ya s(strlit "s1")y /\Ya s(strlit "tmp")tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\YJy tmp a.




Definition YaAn(p:prog 64):Prop:=forall F(s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Lemma YfuW key sh f args p:YaAn p ->YaAn(DecCall key sh f args p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z];[destruct r|];try discriminate E.
destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma YdqN key sh e p:YaAn p ->YaAn(Dec key sh e p).
Proof. intros Free F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:Run;injection E as -> _;exact(Free _ _ _ Run).
Qed.
Lemma YdWq a b:YaAn a ->YaAn b ->YaAn(Seq a b).
Proof. intros A B F;exact(@Ye6p F a b(A F)(B F)). Qed.
Lemma Yc1k:YaAn YDj.
Proof.
repeat first[apply YfuW|apply YdqN|apply YdWq|
solve[intros F;apply YaSI]|solve[intros F;apply YFQ;reflexivity]|
solve[intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]|vs|nm vs]|];try discriminate E;destruct(negb _)in E;rewrite evaluate_eqn in E;discriminate E]].
Qed.

Import Qaa Qab QaET.
End QayZ.

Module QaAZ.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Definition YcrY(i:nat)(p:prog 64):=List.nth i(outer_loops p) (Const(n2w 0),panLang.Skip).
Definition YuA:=YcrY 0(Yh guestFn_sort_elems).
Definition YMj:=YcrY 0(snd YuA).
Definition YZO:=YcrY 0(snd YMj).
Definition YbpE:=YcrY 1(snd YMj).
Definition YbpF:=YcrY 2(snd YMj).
Definition cursor:=strlit "k".


Definition YdeK:=match snd YuA with Dec _ _ _(Seq p _) =>p|_=>panLang.Skip end.
Definition Yix7:=Assign Local(strlit "width") (Panop Mul[loc "width";Const(n2w 2)]).
Definition Yccn:=Dec(strlit "swap")One(loc "src")
(Seq(Assign Local(strlit "src")(loc "dst"))(Seq(Assign Local(strlit "dst")(loc "swap"))Yix7)).
Lemma YdeL:snd YuA=Dec(strlit "left")One(Const(n2w 0)) (Seq YdeK Yccn).
Proof. reflexivity. Qed.
Lemma kept_word {F} key p(s t:state 64 F)w:
QaP.framed key p=true ->evaluate(p,s)=(None,t) ->Ya s key w ->Ya t key w.
Proof. intros Safe E W;unfold Ya;rewrite(Ybl _ _ Safe _ _ _ E I);exact W. Qed.
Lemma assigned_value {F} key e(s t:state 64 F)w:
eval s e=Some(ValWord w) ->evaluate(Assign Local key e,s)=(None,t) ->Ya t key w.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
Lemma Yg8U {F} (s t:state 64 F)width:
Ya s(strlit "width")width ->evaluate(snd YuA,s)=(None,t) ->
Ya t(strlit "width") (width*n2w 2)%w.
Proof.
intros W Run;rewrite YdeL in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & out & V & SeqRun & ->);apply YcI;[discriminate|].
destruct(Ya3 _ _ _ _ SeqRun)as(mid & Pre & Tail).
assert(Wm:Ya mid(strlit "width")width).
{ eapply kept_word;[|exact Pre|];[vm_compute;reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W. }
destruct(YdH _ _ _ _ _ _ Tail)as(tmp & end_ & Tmp & Swaps & ->);apply YcI;[discriminate|].
destruct(Ya3 _ _ _ _ Swaps)as(a & A & Next).
destruct(Ya3 _ _ _ _ Next)as(b & B & Double).
assert(Wb:Ya b(strlit "width")width).
{ eapply kept_word;[|exact B|];[reflexivity|];eapply kept_word;[|exact A|];[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Wm. }
eapply assigned_value;[|exact Double];cbn[loc eval extra.OPT_MMAP];rewrite Wb;reflexivity.
Qed.
Definition Ycia key:=If(Cmp Lower(loc "n") (Var Local key))
(Assign Local key(loc "n"))panLang.Skip.
Definition YceU key x y tail:=Dec key One(Op Add[Var Local x;Var Local y])
(Seq(Ycia key)tail).
Lemma YfDt {F} key(s t:state 64 F)limit value:key<>strlit "n" ->
Ya s(strlit "n")limit ->Ya s key value ->
evaluate(Ycia key,s)=(None,t) ->
Ya t key(if w2n limit <? w2n value then limit else value) /\
(forall k,k<>key ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros Diff N V E;unfold Ycia in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite N,V in E;
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(w2n limit<?w2n value).
- change(evaluate(Assign Local key(loc "n"),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite N in E.
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate].
unfold Ya;cbn[set_kvar set_var set_locals locals];split;rewrite FLOOKUP_UPDATE || idtac.
+ destruct(decide(key=key));congruence.
+ intros k K;rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Lemma YfDv {F} key x y body(s t:state 64 F)a b n:
key<>strlit "n" ->Ya s x a ->Ya s y b ->Ya s(strlit "n")n ->
evaluate(YceU key x y body,s)=(None,t) ->exists mid out,
evaluate(body,mid)=(None,out) /\ t=YcP s out key /\
Ya mid key(if w2n n<?w2n(a+b)%w then n else(a+b)%w) /\
(forall k,k<>key ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k).
Proof.
intros Diff A B N E;destruct(YdH _ _ _ _ _ _ E)as(v & z & V & SQ & End).
cbn[eval extra.OPT_MMAP]in V;rewrite A,B in V.
change(Some(ValWord(a+(b+n2w 0))%w)=Some v)in V;rewrite(proj1 WORD_ADD_0)in V;injection V as <-.
destruct(Ya3 _ _ _ _ SQ)as(mid & C & Tail).
set(entry:=set_var key(ValWord(a+b)%w)s)in *.
assert(Kept:forall k,k<>key ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k)
by(intros k K;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k));congruence).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Kept by congruence;exact N).
assert(Ve:Ya entry key(a+b)%w)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(YfDt key entry mid n _ Diff Ne Ve C)as(Vm & Rest).
exists mid,z;split;[exact Tail|split;[exact End|split;[exact Vm|intros k K;rewrite Rest,Kept by exact K;reflexivity]]].
Qed.
Definition YdDu:=match snd YMj with
Dec _ _ _(Seq _(Dec _ _ _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Lemma YdDs:snd YMj=YceU(strlit "mid")(strlit "left")(strlit "width")
(YceU(strlit "right")(strlit "mid")(strlit "width")YdDu).
Proof. reflexivity. Qed.

Definition Yz5(parts:exp 64*prog 64):=While(fst parts)(snd parts).
Definition YetE:=Assign Local(strlit "left")(loc "right").
Lemma Yjr7 {F} (s t:state 64 F)right:
Ya s(strlit "right")right ->evaluate(YdDu,s)=(None,t) ->
Ya t(strlit "left")right.
Proof.
intros R Run;change YdDu with(Dec(strlit "i")One(loc "left")
(Dec(strlit "j")One(loc "mid") (Dec(strlit "k")One(loc "left")
(Seq(Yz5 YZO)(Seq(Yz5 YbpE)(Seq(Yz5 YbpF)YetE))))))in Run.
do 3(lazymatch type of Run with evaluate(Dec ?key _ _ _,?st)=_ =>
let v:=fresh "v" in let out:=fresh "out" in let V:=fresh "V" in let Next:=fresh "Next" in
destruct(YdH _ _ _ _ _ _ Run)as(v & out & V & Next & ->);
apply YcI;[discriminate|];
assert(Rn:Ya(set_var key v st)(strlit "right")right)
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R);
clear R;rename Rn into R;clear Run;rename Next into Run end).
do 3(let mid:=fresh "middle" in destruct(Ya3 _ _ _ _ Run)as(mid & Pre & Tail);
assert(Rn:Ya mid(strlit "right")right)by
(eapply kept_word;[|exact Pre|exact R];vm_compute;reflexivity);
clear R Pre;rename Rn into R;clear Run;rename Tail into Run).
eapply assigned_value;[|exact Run];exact R.
Qed.

Definition clipped n a b : word 64:=if w2n n<?w2n(a+b)%w then n else(a+b)%w.
Lemma Ye9q {F} (s t:state 64 F)left width n:
Ya s(strlit "left")left ->Ya s(strlit "width")width ->Ya s(strlit "n")n ->
evaluate(snd YMj,s)=(None,t) ->
Ya t(strlit "left")(clipped n(clipped n left width)width).
Proof.
intros L W N Run;rewrite YdDs in Run.
destruct(YfDv(strlit "mid")_ _ _ _ _ _ _ _ ltac:(discriminate)L W N Run)as(a & b & Next & -> & Mid & Frame).
assert(Wa:Ya a(strlit "width")width)by(unfold Ya;rewrite Frame by discriminate;exact W).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite Frame by discriminate;exact N).
destruct(YfDv(strlit "right")_ _ _ _ _ _ _ _ ltac:(discriminate)Mid Wa Na Next)as(c & d & End & -> & Right & _).
apply YcI;[discriminate|];apply YcI;[discriminate|];exact(Yjr7 _ _ _ Right End).
Qed.

Lemma Ycio n a b:w2n a+w2n b<18446744073709551616 ->
w2n(clipped n a b)=N.min(w2n n)(w2n a+w2n b).
Proof.
intro Fit;assert(V:w2n(a+b)%w=w2n a+w2n b)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact Fit).
unfold clipped;rewrite V;destruct(N.ltb_spec(w2n n)(w2n a+w2n b));rewrite ?V;lia.
Qed.
Theorem YlfR {F} (s t:state 64 F)left width n:
Ya s(strlit "left")left ->Ya s(strlit "width")width ->Ya s(strlit "n")n ->
w2n left<w2n n ->0<w2n width<=4294967296 ->w2n n<=4294967296 ->
evaluate(snd YMj,s)=(None,t) ->exists next,Ya t(strlit "left")next /\
w2n next=N.min(w2n n)(w2n left+2*w2n width) /\ w2n left<w2n next.
Proof.
intros L W N Less Width Size Run;eexists;split;[exact(Ye9q _ _ _ _ _ L W N Run)|].
assert(M:w2n(clipped n left width)=N.min(w2n n)(w2n left+w2n width))by(apply Ycio;lia).
rewrite Ycio by lia;rewrite M;lia.
Qed.
End QaAZ.

Module Qlp.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Q4G Q7i QUz QxP.
Import Qkn Qjs Qib QhB QeI Qb6 Qdn Qay Qdt.
Import words.
Import Qdz QU QayZ QaAZ Qb3 QQ Qa5.
Import Parameters.
Definition YapC {F} (g:exp 64)(s:state 64 F):=exists w,eval s g=Some(ValWord w) /\ w<>n2w 0.
Definition YlCZ {F} root(start:state 64 F)g p(next:state 64 F ->state 64 F->Prop):=
forall s t,reached root start(While g p)s ->mapped s ->YapC g s ->clock s<>0 ->
evaluate(p,dec_clock s)=(None,t) ->YapC g t -> next s t.
Definition YffE:=2^64.


Definition YMk {F} (s:state 64 F)key:=Yuf w2n s(strlit key).


Definition address_rank {F} key(s:state 64 F):=YffE-YMk s key.
Definition scratch_index n:=N.min(scratchEnd-scratchStart)(n-scratchStart).
End Qlp.

Module QkC.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qb3 Qdn Qb6 Q4G QxP Qkn QhB Qjs Qib QeI Qay Qdt.
Open Scope N_scope.
Definition YlC5:=List.map strlit["key_to_nibbles";"mpt_nibble_key";"mpt_fail";"scratch_mark";"scratch_release";"node_hash_cached"].
Definition Y9t:=fold_left YNJ YlC5 Yajo.








Definition YgwC tab extra f:=normal_quote_using(fun _ _=>Some extra) (YaZ tab)(Yh f).






Import Qlp QaAZ Qdz QayZ Qb3 QQ Qjs.
Definition YeBd:=4621034552769848181339238339137038637334541.
Definition Yem5:=9242069085572688670675209568354012160327698.
Definition Yetg:=207414727900823564752229649694701785248421386722984913.




Definition YbAr:=List.map strlit["_mpt_delete_node";"node_rlp";"node_hash";"mpt_set";"mpt_root"].


Import Qml QLl QbP QG3 QmR.
Local Opaque Yi YeBd Yem5 Yetg.
Lemma YcEf {F} root(start:state 64 F):Ykr root start(YaZ Y9t).
Proof.
apply(YoB YNJ(fun m=>Ykr root start(YaZ m)) (Ya1P root start)).
intros f ps p sh n D Q;apply Yfu;exact(YcN6 _ _ _ _ _ D Q).
Qed.
Definition Yeq:=outer_step guestFn__mpt_insert_node.
Lemma YeBh {F}:@Ycm F YI Yeq(YlO Yeq Ya5m).
Proof. apply YbAa;[vm_compute;reflexivity|exact(proj1(@Yd2K F))]. Qed.
Lemma YiC1 {F}:@Ycm F YI YiH(YlO YiH Ycmc).
Proof. apply YbAa;[vm_compute;reflexivity|exact(proj1(proj2(@Yd2K F)))]. Qed.
Lemma YlGt {F}:@Ycm F YI Ypq(YlO Ypq Ycdn).
Proof. apply YbAa;[vm_compute;reflexivity|exact(proj1(proj2(proj2(@Yd2K F))))]. Qed.
Lemma YiJ6 {F}:@Ycm F YI Yj0(YlO Yj0 YbGG).
Proof. apply YbAa;[vm_compute;reflexivity|exact(proj2(proj2(proj2(@Yd2K F))))]. Qed.
End QkC.

Module QSh.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QbV QvX Qs4 Qek Qa1 Qca QaK Qac QU QY QcZ Qa7.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import QbN QdG QZ QaF Qdu Qdi Qay QaH Qrd Qak Qbp Qbj Qa5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qnr Qyd QaC QAI Qf2.
Lemma YhTm {F} (s t:state 64 F)k:
code s=Yi ->evaluate(Yz,s)=(None,t) ->source_work YI Yz s=Some k ->
FLOOKUP(locals t)(strlit "go")=FLOOKUP(locals s)(strlit "go").
Proof.
intros C E W;destruct(YQv s t E)as(b & B).
destruct(YgY _ _ _ _ C B E W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct(YBG _ _ _ _ _ Handler H)as(vs & p & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YanL {F} (s t:state 64 F)key name:key<>name ->
FLOOKUP(locals(YcP s t key))name=FLOOKUP(locals t)name.
Proof.
intro D;unfold YcP;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.

Lemma YiYu {F} (s t:state 64 F)k:
code s=Yi ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YbM s t k \/eval t Yap=eval s Yap.
Proof.
intros C E W.
destruct(YatD _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(YaaR _ _ _ _ _ Body B)as(mid & j & h & Select & J & Finish & H & ->).
destruct(YaBe _ _ _ Select J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- right;assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N).
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last;apply YcI;[discriminate|apply YcI;[discriminate|exact D]]. }
destruct(YbY6 last fin h Dl Finish H)as(-> & _).
unfold Yap;cbn[eval];rewrite YanL by discriminate;unfold last;rewrite !YanL by discriminate.
rewrite(YhTm(Ybj(Ya2 s)pc)u n C Call N);unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QSh.

Module QaTx.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaM QaP QaC QJ Qio QSh.
Open Scope N_scope.
Definition YbaJ(keys:list mlstring)name:=negb(existsb(fun x=>bool_decide(x=name))keys).
Fixpoint check_local_post(marks:prog 64->bool)keys(p:prog 64):bool:=
if marks p then true else match p with
|Seq a b|If _ a b=>check_local_post marks keys a && check_local_post marks keys b
|Dec k _ _ b|DecCall k _ _ _ b=>YbaJ keys k && check_local_post marks keys b
|_=>forallb(fun k=>framed k p)keys end.
Section LocalPost.
Context {F:Type} (root:prog 64) (start:state 64 F) (keys:list mlstring)
(P:state 64 F->Prop) (keep:forall s t,YAr keys s t->P s->P t)
(marks:prog 64->bool)
(marked:forall p s t,marks p=true->reached root start p s->evaluate(p,s)=(None,t)->P s->P t).
Lemma YgUM k(s t:state 64 F):YbaJ keys k=true -> P t -> P(YcP s t k).
Proof.
intros K;apply keep;intros key In;apply YanL;intro Eq;subst key.
unfold YbaJ in K;apply Bool.negb_true_iff in K.
assert(existsb(fun x=>bool_decide(x=k))keys=true)by(apply existsb_exists;exists k;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Local Opaque evaluate.
Theorem YhZc p:check_local_post marks keys p=true ->
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;intro C;cbn[check_local_post]in C;
match type of C with context[if ?test then true else _]=>destruct test eqn:Mark end;
try solve[intros;eapply marked;eassumption].
all:try solve[intros st t R E;apply keep;intros k In;apply forallb_forall with(x:=k)in C;[exact(Ybl k _ C st t None E I)|exact In]].
all:apply Bool.andb_true_iff in C as[A B];intros st t R E Old.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:Val;[|discriminate].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_))as[r z]eqn:T;injection E as -> <-.
apply(YgUM m st z A);eapply(IHp B);[eapply reached_child;[exact R|eapply dec_run;[exact Val|exact Sh]]|exact T|].
apply(keep st);[exact(unshadowed keys m st st v(proj1(Bool.negb_true_iff _)A))|exact Old].
- destruct(Ypm _ _ _ _ E)as(u & L & T);eapply(IHp2 B);[eapply reached_child;[exact R|eapply seq_right_run;exact L]|exact T|].
apply(IHp1 A st u);[eapply reached_child;[exact R|constructor]|exact L|exact Old].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| | ]|]eqn:Val;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run e p1 p2 st w Val))as Here.
destruct(negb _)eqn:Which;[exact(IHp1 A st t Here E Old)|exact(IHp2 B st t Here E Old)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate];destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,set_locals ls(dec_clock st)))as[[exit|]u]eqn:Call;[destruct exit|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Run;injection E as -> <-.
apply(YgUM m st z A);eapply(IHp B);[eapply reached_child;[exact R|exact(continuation_run m s m0 l p st pc ls rt v u(ex_intro _ vs(conj Args(conj L Clock)))Call S T)]|exact Run|].
eapply(keep st);[eapply unshadowed;exact(proj1(Bool.negb_true_iff _)A)|exact Old].
Qed.
End LocalPost.
End QaTx.

Module QadM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Definition YcG7(delta:exp 64):prog 64:=
Seq(Assign Local(strlit "next_level")(Op Add[Var Local(strlit "level");delta]))
(Assign Local(strlit "go")(panLang.Const(n2w 1))).


Definition advance_arg(p:prog 64):option(exp 64):=match p with
|Seq(Assign Local k(Op Add[Var Local l;d])) (Assign Local g(panLang.Const w))=>
if bool_decide(k=strlit "next_level" /\l=strlit "level" /\g=strlit "go" /\w=n2w 1)then Some d else None
|_=>None end.




Definition Yb6o {F} (s:state 64 F):=inactive(strlit "go")s \/ YMk s "level"<YMk s "next_level".
Definition YdA7:=map strlit["go";"level";"next_level"].
Lemma Yge4 {F} (s t:state 64 F):YAr YdA7 s t ->Yb6o s ->Yb6o t.
Proof.
intros Keep;unfold Yb6o,inactive,YMk,Yuf,Ya;
rewrite(Keep(strlit "go")ltac:(left;reflexivity)),(Keep(strlit "level")ltac:(right;left;reflexivity)),
(Keep(strlit "next_level")ltac:(right;right;left;reflexivity));tauto.
Qed.
Local Opaque evaluate.


Definition Ysp:=match Yeq with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq p _)))))=>p
|_=>panLang.Skip end.
End QadM.

Module QafX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import QadM QaY Qkn Qa5.


Local Opaque evaluate.


Definition YXN:=match Yeq with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))))=>p
|_=>panLang.Skip end.
Definition YbY1:=Assign Local(strlit "level")(Var Local(strlit "next_level")):prog 64.
End QafX.

Module QaaZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Definition YaJq:=Cmp Lower(Var Local(strlit "i"))(Var Local(strlit "n")):exp 64.
Definition Yabe:=match Yh guestFn_common_prefix_length with DecCall _ _ _ _(Dec _ _ _(Seq(While _ p)_))=>p|_=>panLang.Skip end.
Local Opaque evaluate Yi.
Lemma Ykd1 {F} (s t:state 64 F)i v:Ya s(strlit "i")i ->
evaluate(Yabe,s)=(Some(panSem.Return v),t) ->v=ValWord i.
Proof.
intros I0 E;
unfold Yabe in E;cbn[Yh guestFn_common_prefix_length body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|];try discriminate;destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;rewrite I0 in E;destruct(_<=?_)in E;[injection E as -> _;reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate.
Qed.
Lemma Ykd3 {F} (s t:state 64 F)n v:Ya s(strlit "n")n ->
evaluate(While YaJq Yabe,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<w2n n.
Proof.
remember(clock s)as k eqn:K;revert s K;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s -> N0 E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s _)as[[[w]| | ]|]eqn:G;try discriminate;destruct(bool_decide(w=n2w 0))eqn:Z;[discriminate|].
destruct(clock s=?0)eqn:K;[discriminate|apply N.eqb_neq in K].
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz)as(i & bound & I0 & Upper & Less).
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord bound))in Upper;rewrite N0 in Upper;injection Upper as <-.
destruct(evaluate(Yabe,dec_clock s))as[[exit|]u]eqn:R;[destruct exit|];try discriminate E.
all:try solve[injection E as <- _;exists i;split;[exact(Ykd1(dec_clock s)u i _ I0 R)|exact Less]].
all:pose proof(evaluate_clock _ _ _ _ R)as Clock;cbn[clock dec_clock set_clock]in Clock;
apply(IH(clock u)ltac:(lia)u eq_refl);[unfold Ya;rewrite(Ybl(strlit "n")Yabe eq_refl(dec_clock s)u _ R I);exact N0|exact E].
Qed.

Lemma Ykd2 {F} (s t:state 64 F)n v:Ya s(strlit "n")n ->
evaluate(Seq(While YaJq Yabe) (panLang.Return(Var Local(strlit "n"))),s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=w2n n.
Proof.
intros N0 E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While YaJq Yabe,s))as[[r|]u]eqn:R.
- injection E as -> _;destruct(Ykd3 _ _ _ _ N0 R)as(w & V & B);exists w;split;[exact V|lia].
- apply Yuw in E;cbn[eval]in E;rewrite(Ybl(strlit "n") (While YaJq Yabe)eq_refl s u None R I),N0 in E.
exists n;injection E as <-;split;reflexivity.
Qed.
Lemma YdMU:FLOOKUP Yi(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_min,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YbcL {F} (s t:state 64 F)al bl out:
code s=Yi ->Ya s(strlit "al")al ->Ya s(strlit "bl")bl ->
evaluate(Yh guestFn_common_prefix_length,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\w2n w<=w2n al /\w2n w<=w2n bl.
Proof.
intros Code Al Bl E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & end_ & Args & Look & Call & Tail & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "al");Var Local(strlit "bl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Al,Bl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Code,YdMU in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(A:Ya en(strlit "a")al /\Ya en(strlit "b")bl)by(unfold en,Ya;split;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
change(evaluate(Yh guestFn_min,en)=(Some(panSem.Return val),z))in Call.
rewrite(YdGW en al bl(proj1 A)(proj2 A))in Call;injection Call as <- _.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & u & [= <-] & Scan & _).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in Scan end.
assert(N0:Ya entry(strlit "n")(YVb true al bl))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ykd2 entry u _ _ N0 Scan)as(w & Val & B);exists w;split;[exact Val|].
unfold YVb in B;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
Qed.
End QaaZ.

Module Q89.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Definition YaBV:list(exp 64):=[Var Local(strlit "seg");Var Local(strlit "sl");
Op Add[Var Local(strlit "key");Var Local(strlit "level")];Op Sub[Var Local(strlit "klen");Var Local(strlit "level")]].
Example prefix_decl:FLOOKUP Yi(strlit "common_prefix_length")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YbIx {F} (s u:state 64 F)pc ls rt val seg sl key level klen:
code s=Yi ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->
Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")klen ->
QJ.entry_call s(strlit "common_prefix_length")YaBV pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists w,val=ValWord w /\w2n w<=w2n sl /\w2n w<=w2n(klen-level)%w.
Proof.
intros Code Seg Sl Key Level Len(vs & Args & L & Clock)Run.
unfold YaBV in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some[ValWord seg;ValWord sl;ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,prefix_decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
apply(YbcL en u sl(klen-level)%w val Code);[| |exact Run].
all:unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Q89.
