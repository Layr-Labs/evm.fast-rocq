From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0021 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0006 ProofBatch0014 ProofBatch0002 ProofBatch0010 ProofBatch0017 ProofBatch0019 ProofBatch0020 ProofBatch0013 ProofBatch0001 ProofBatch0011.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit.words Require lemmas.
Module Qcd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qam QN QT QJ Qaf ProtectedGlobal Qco Qgv Qye Qa2 Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition frame_offset(e:exp 64):option(word 64):=match e with|Op Add[Var Global k;Const n]=>if bool_decide(k=strlit "ev")then Some n else None|_=>None end.
Definition scalar_store(e:exp 64):bool:=match e with Const _|Op _ _=>true|_=>false end.
Definition Ywc offsets a e:=match frame_offset a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets&&scalar_store e|None=>false end.
Fixpoint frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with|Store a e=>Ywc offsets a e|Seq a b|If _ a b=>frame_writes allow offsets a&&frame_writes allow offsets b|Dec _ _ _ b=>frame_writes allow offsets b|Call(Some(None,None))f _=>allow f|Assign Global k _=>bool_decide(k<>strlit "ev") |Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma Yax2 allow offsets p:frame_writes allow offsets p=true ->globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
Qed.
Lemma YBr {F} offsets a e(s:state 64 F)ev dst v:Ywc offsets a e=true ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s a=Some(ValWord dst) ->eval s e=Some v ->exists i w,List.In i offsets/\dst=(ev+n2w i)%w/\v=ValWord w.
Proof.
unfold Ywc;destruct(frame_offset a)as[off|]eqn:Addr;[|discriminate].
intros Q G A V;apply Bool.andb_true_iff in Q as[Offset Sc];apply existsb_exists in Offset as(i&In&Same).
apply bool_decide_spec in Same;subst off;exists i.
assert(Shape:a=YfK(strlit "ev")i).
{ unfold frame_offset in Addr.
repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;reflexivity. }
rewrite Shape,(YdJ _ _ _ _ G)in A;injection A as<-.
destruct e;cbn[scalar_store]in Sc;try discriminate Sc.
- cbn[eval]in V;injection V as<-;eauto.
- destruct(Yx1 _ _ _ _ V)as(w& ->);eauto.
Qed.
Definition Yax3 allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,allow f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->frame_writes allow offsets b=true.
Lemma Yax4 {F} root(start:state 64 F)ev allow offsets:code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) -> @global_env(strlit "ev")F allow ->Yax3 allow offsets ->frame_writes allow offsets root=true ->forall p s,reached root start p s ->frame_writes allow offsets p=true/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YJ _ _ Code _ _ Path)as C.
destruct H;cbn[frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(Yax2 _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- destruct dst;discriminate P.
Qed.
Theorem YCR {F} root(start:state 64 F)ev allow offsets addr:code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) -> @global_env(strlit "ev")F allow ->Yax3 allow offsets ->frame_writes allow offsets root=true -> (forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->Yfs root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(Yax4 _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(YBr _ _ _ _ _ _ _ Ok Es A V)as(i&w&H& -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(Yax4 _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.
Definition Yax5:=List.map strlit["scratch_release";"frame_mem_release";"pc_add"].
Definition Ydx(names:list mlstring) (key:mlstring):=existsb(fun x=>bool_decide(x=key))names.
Definition Yax6 allow offsets key:=match FLOOKUP Yi key with|Some(_,(body,_))=>frame_writes allow offsets body|None=>false end.
Example Yax7:forallb(Yax6(Ydx Yax5) [0])Yax5=true/\ forallb(preserves_key(strlit "ev")4)Yax5=true/\ frame_writes(Ydx Yax5) [0]Yjx=true.
Proof. vm_compute;auto. Qed.
Lemma YmZ names f:Ydx names f=true ->List.In f names.
Proof. intro Q;apply existsb_exists in Q as(x&H&Eq);apply bool_decide_spec in Eq;subst;exact H. Qed.
Lemma Yw9 names offsets:forallb(Yax6(Ydx names)offsets)names=true ->Yax3(Ydx names)offsets.
Proof.
intros Q f vs b ls rt H L;apply YmZ in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold Yax6 in Q;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact Q|discriminate L].
Qed.
Lemma YzP {F} names depth:forallb(preserves_key(strlit "ev")depth)names=true ->@global_env(strlit "ev")F(Ydx names).
Proof.
intros Q f H;apply YmZ in H;apply forallb_forall with(x:=f)in Q;[|exact H].
exact(YbL _ _ _ Q).
Qed.
Import Qwc Qbd QU QyQ QZ Qap QaA.
Definition Yax8:list N:=[0;64;184].
Definition Yax9:=List.map strlit["charge_gas";"pc_add"].
Example jump_slot_certificate:forallb(Yax6(Ydx Yax9)Yax8)Yax9=true/\ forallb(preserves_key(strlit "ev")4)Yax9=true/\ frame_writes(Ydx Yax9)Yax8(Yh guestFn_op_jumpdest)=true/\ forallb(preserves_key(strlit "cur_cont")4)Yax9=true/\ globals_check(strlit "cur_cont") (Ydx Yax9) (Yh guestFn_op_jumpdest)=true.
Proof. vm_compute;auto. Qed.
Theorem YaxA {F} (s t:state 64 F)ev before rv k:code s=Yi ->Ya s(strlit "op") (n2w 91) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybb(strlit "ev")64)=Some(ValWord before) ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YF dispatcher s=Some k ->exists after,Yj t ev 64=panSem.Word after/\w2n after+1=w2n before/\k<=217/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\ (forall addr,(forall i,List.In i Yax8 ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
Proof.
intros C Op Ev Balance Run Work.
destruct(YaT7 _ _ _ _ _ _ C Op Ev Balance Run Work)as(after&New&Used&Cap).
destruct(Yly _ _ _ YaT4 s Op)as(_&Path&_).
rewrite Path in Run;destruct(YaT6 _ _ _ _ _ C YaT5 Run)as(out&z&Body&Mem&Gl).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct jump_slot_certificate as(Calls&G&Check&Keys&Cont).
pose proof(@YzP F _ _ G)as Env.
assert(Gc:@global_env(strlit "cur_cont")F(Ydx Yax9)).
{ intros f H;apply YmZ in H;apply forallb_forall with(x:=f)in Keys;[|exact H].
exact(YbL _ _ _ Keys). }
exists after;split;[exact New|split;[exact Used|split;[lia|]]];rewrite Gl;split.
- rewrite(globals_check_sound _ _ Env _(Yax2 _ _ _ Check)en z _ C Body);exact Ev.
- split;[exact(globals_check_sound _ _ Gc _ Cont en z _ C Body)|intros addr Sep;rewrite Mem].
assert(L:=YCR(Yh guestFn_op_jumpdest)en ev _ _ addr C Ev Env(Yw9 _ _ Calls)Check Sep).
exact(YhB(Yh guestFn_op_jumpdest)en addr C L(_,_) (reached_root _ _)eq_refl _ _ Body).
Qed.
End Qcd.
Module QAX.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QyQ Qvv Qer FrameIterationWork QbU Qab Qa6.
Open Scope N_scope.
Import extra.
Import panLang.
Import panProps.
Import QbB QbY QcX Qcn Qap QaA Qam Qa5 QaR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaxB {F} (s:state 64 F):=eval s(Ybb(strlit "ev")104)=Some(ValWord(n2w 0)).
Lemma YaxC {F} (s t:state 64 F)k:YaxB s ->evaluate(Ye2,s)=(None,t) ->source_work YF Ye2 s=Some k ->t=set_var(strlit "done")(ValWord(n2w 1))s/\ (k=9 \/k=16).
Proof.
intros Halt E W;destruct(YahP _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)].
- split;[reflexivity|left;reflexivity].
- rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next.
rewrite YaW in J;cbn[work_layer]in J.
lazymatch type of Next with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 1)))by(change(eval s(Cmp asm.Equal(Ybb(strlit "ev")104)(Const(n2w 0)))=Some(ValWord(n2w 1)));unfold YaxB in Halt;cbn[eval]in*;rewrite Halt;reflexivity);rewrite Off in Next,J end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Next,J.
destruct(YcZ _ _ _ _ Next)as(v& [= <-] & ->).
split;[reflexivity|right;injection J as<-;reflexivity].
Qed.
Lemma YaxD {F} (s t:state 64 F)k:YaxB s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YbE s t k.
Proof.
intros Stop E W;destruct(YahQ _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YQv _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
destruct(YaxC(YaX s)mid j Stop Sel J)as(-> &Cases).
exists(set_var(strlit "done")(ValWord(n2w 1))(YaX s)),u,h.
split;[exact Sel|split;[apply Qbc.YaT|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
Definition YaxE {F} (s:state 64 F):=YaxB s \/YTX s.
Fixpoint stop_work es:=match es with| []=>0|e::tl=>(match e with opcode_returned b _=>if bool_decide(b=n2w 0)then YaoU e else 0|_=>0 end)+stop_work tl end.
End QAX.
Module Qh7.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QQ QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7 QSX.
Import words.
Import Qa5 FrameIterationWork Qvv QyQ QJ QaR QfC.
Import QAX.
Definition executing {F} (s:state 64 F):=if classical_dec(YaxE s)then false else true.
Definition YaxF {F} (s:state 64 F)gas depth:=exists root rec stack live,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\pending_refunds s root rec stack/\ Yawj s live/\gas=live+Yawx stack/\depth=N.of_nat(List.length stack).
Definition Ymw {F} (s:state 64 F):=exists w,eval s Yaq=Some(ValWord w) /\ w<>n2w 0.
Definition YaxG g d(exec:bool):=1+4*g+2*d+(if exec then 1 else 0).
Definition row_inv {F} root(start s:state 64 F)j:=reached root start Yb7 s/\ mapped s/\ ((~Ymw s/\ j=0) \/exists g d,YaxF s g d/\ j=YaxG g d(executing s)).
End Qh7.
Module QEC.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT Qcd QyQ Qvv Qer FrameIterationWork Qab Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaxH(ev addr:word 64):=forall i,List.In i Yax8 ->addr<>(ev+n2w i)%w.
End QEC.
Module Qn6.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuP QbY.
Import Qab QaZ.
Import FrameIterationWork QfC QaR.
Import Qa5.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Import Ql3 ProtectedGlobal Qvv QJ.
Lemma YNJ {F} (s t:state 64 F):evaluate(YoN,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Ya1 _ _ _ _ E)as(x&A&More);destruct(Ya1 _ _ _ _ More)as(y&B&D).
assert(Assign:forall k n e(st u:state 64 F),evaluate(Assign k n e,st)=(None,u) ->memory u=memory st).
{ intros k n e st u;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate.
intros[= <-];destruct k;reflexivity. }
rewrite(Assign _ _ _ _ _ D),(Assign _ _ _ _ _ B);exact(Assign _ _ _ _ _ A).
Qed.
End Qn6.
Module Qb8.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa6 QuP QbY.
Import Qab.
Import FrameIterationWork QfC QaR.
Import Qa5.
Import Qbe.
Import ProtectedGlobal.
Import Qa5D QJ Qer.
Local Opaque Yapd Ydr Yi.
Import Qa5 FrameIterationWork Qer.
Lemma Ye8 {F} (s:state 64 F):Yan Yaq s=true ->exists w,eval s Yaq=Some(ValWord w) /\ w<>n2w 0/\ clock s<>0.
Proof.
unfold Yan;destruct(eval s Yaq)as[[[w]| | ]|]eqn:Guard;try discriminate.
intros Both;apply Bool.andb_true_iff in Both as(Test&Time);exists w;split;[reflexivity|].
apply Bool.negb_true_iff in Test,Time;apply N.eqb_neq in Time;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact Time].
Qed.
Definition Yc8 {F} (s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))s.
Lemma YaxI {F} (s:state 64 F):reached(Yh guestFn_run_frames)s Yb7(Yc8 s).
Proof.
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply dec_run;reflexivity].
Qed.
End Qb8.
Module Qa5x.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbd Qap QaA QbY QT Qao.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qa53 QaN.
Import Qa5w Qa5u Qer FrameIterationWork QaF QbU Qam Qa5 Qab Qa5n Qa5o Qa58 Qa5B.
Definition YaxJ {F} (s:state 64 F)e fee:Prop:=match e with|opcode_returned b j=>if YaoW b then exists pc z rv f paid next inner before after amount,let at_call:=Ybg(YaX s)pc in let entry:=YaY at_call(w2w b)in eval s(Ybb(strlit "ev")0)=Some pc/\eval at_call Yar=Some(ValWord(w2w b)) /\ evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\source_work YF dispatcher entry=Some j/\ (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\fee=w2n amount/\ YaoB(Yh f) (set_locals FEMPTY(dec_clock entry))paid next inner before after amount/\ (Yax1(after_access(Yh f))next ->Yawl f next inner before after amount)else fee=0|_=>fee=0 end.
Inductive reservation_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:= |reservation_end s:reservation_trace s s[] [] |reservation_next s u t e es fee fees:YaxJ(dec_clock s)e fee ->evaluate(YR,dec_clock s)=(None,u) ->reservation_trace u t es fees ->reservation_trace s t(e::es) (fee::fees).
End Qa5x.
Module Qa5y.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import Qvv Qa5x FrameIterationWork Qer Qa5 Qa58 QaR QJ QZ QT Qa5o Qa5n.
Open Scope N_scope.
Definition root_credit {F} (s:state 64 F)root n:=exists r b,Yj s root 64=panSem.Word r/\Yj s root 72=panSem.Word b/\n=w2n r+w2n b.
End Qa5y.
Module Qre.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU Qao Qas Qvv QgE QZ Qa2 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YaxK {F} (s t:state 64 F)parent prev msg len reg bank ret:mapped s ->Y7 s ->w2n msg+176<=scratchStart ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yj s msg 40=panSem.Word reg ->Yj s msg 48=panSem.Word bank ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yj t rec 16=panSem.Word(n2w 0) /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ w2n rec+104<=w2n child/\w2n child+280<=dimword 64/\ Yj t child 64=panSem.Word reg/\Yj t child 72=panSem.Word bank/\Yawj t(w2n reg+w2n bank).
Proof.
intros Map(hp&fp&sp& (Hp&Fp&Sp) &Lo&Cap&Floor&Order&_)Range Ev Cur K Msg Len Fit G B Run.
destruct(Y5h _ _ _ _ _ _ _(proj1 Map)Ev Cur K Msg Run)as(child&rec&Ret&Active&Current&P&V&Kind&Payload).
destruct(YVa s t parent(n2w 0)msg fp sp len reg bank ret Map Ev(ex_intro _ prev Cur)K Msg Fp Sp Order ltac:(left;lia)ltac:(pose proof(w2n_lt fp);lia)Len Fit G B Run)as(p&_&Result&_&Gap&_&Reg&Bank&r&Rc&Pos).
rewrite Ret in Result;injection Result as<-;rewrite Current in Rc;injection Rc as<-.
exists child,rec;split;[exact Ret|split;[exact Current|split;[exact Kind|split;[exact Active|split;[exact Pos|split;[pose proof(w2n_lt sp);lia|split;[exact Reg|split;[exact Bank|]]]]]]]].
exists child,rec,reg,bank,0;repeat first[assumption|split|lia];apply saved_root;try lia;try exact Kind;pose proof(w2n_lt sp);lia.
Qed.
End Qre.
Module Qcz.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN Qbp QJ Qaj.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem YfM {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\Yx t=Yx u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End Qcz.
Module QfQ.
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
Import QaN QJ Qdc Qak QaI QN QT Qvv.
Open Scope N_scope.
Definition open_mark:=Yfu "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)] (Seq Skip(Seq preparation prepared)).
Example YaxL:prefix_target open_mark[strlit "msg"]Ycl=Some root_open.
Proof. reflexivity. Qed.
Local Opaque Ycl preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->pc=Yh guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
End QfQ.
Module Qx9.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX QN Qe7 QSX.
Import words.
Import Qa5 FrameIterationWork Qvv QyQ QJ QaR QfC.
Import Qcd Qwc Qbd Qbz QaF QbU QU Qa6 Qer Qab.
Local Opaque Yi evaluate dispatcher.
Definition YaxM:list N:=[0;104].
Definition YaxN:=List.map strlit["pc_add"].
Definition YaxO(ev addr:word 64):=forall i,List.In i YaxM ->addr<>(ev+n2w i)%w.
Lemma YaxP {F} (s t:state 64 F)j ev:panSem.code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YsQ(dec_clock s)t(opcode_returned(n2w 0)j) ->globals t=globals s/\forall addr,YaxO ev addr ->memory t addr=memory s addr.
Proof.
intros C Ev(pc&z&rv&_&_&Work&Run&End).
set(en:=YaY(Ybg(YaX(dec_clock s))pc)(w2w(n2w 0:word 8)))in Work,Run.
assert(Op:Ya en(strlit "op")(n2w 0))by reflexivity.
pose proof(YaTA en z ev rv j C Op Ev Run Work)as(Globals&_).
pose proof(f_equal(@globals 64 F)End)as G;change(globals t=globals z)in G.
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
split;[exact(eq_trans G Globals)|].
destruct(Yly _ _ _ stop_route en Op)as(_&Path&_).
rewrite Path in Run;destruct(YaT6 _ _ en z rv C YaT9 Run)as(v&u&Body&Mem&_).
intros addr Sep;rewrite M,Mem.
set(entry:=set_locals FEMPTY(dec_clock en))in Body.
assert(Calls:List.forallb(Yax6(Ydx YaxN)YaxM)YaxN=true)by reflexivity.
assert(Check:frame_writes(Ydx YaxN)YaxM(Yh guestFn_op_stop)=true)by reflexivity.
assert(Glob:List.forallb(Qa2.preserves_key(strlit "ev")2)YaxN=true)by(vm_compute;reflexivity).
pose proof(@YzP F YaxN 2 Glob)as Env.
pose proof(YCR(Yh guestFn_op_stop)entry ev _ _ addr C Ev Env(Yw9 _ _ Calls)Check Sep)as Safe.
exact(YhB(Yh guestFn_op_stop)entry addr C Safe(_,_) (reached_root _ _)eq_refl _ _ Body).
Qed.
End Qx9.
Module Qea.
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
Import QyQ.
Open Scope N_scope.
Definition YaxQ(ev addr:word 64):=w2n addr<w2n ev \/w2n ev+280<=w2n addr.
Lemma YwE(p:word 64)i:w2n p+i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia;apply N.mod_small;exact H. Qed.
Lemma YUD ev addr i:YaxQ ev addr ->w2n ev+280<=dimword 64 ->i<280 ->addr<>(ev+n2w i)%w.
Proof. intros Sep End I ->;unfold YaxQ in Sep;rewrite YwE in Sep by lia;lia. Qed.
End Qea.
Module QKc.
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
Import QyQ.
Open Scope N_scope.
Import Qwc QBk Qam QN QT QU QbU QaF FrameIterationWork Qer Qab Qbd.
Local Opaque Yi evaluate.
Lemma YaxR {F} (s t:state 64 F)ev ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Ev E;destruct(classical_dec(memaddrs s(ev+n2w 64)%w))as[Dom|Bad];[exact Dom|].
assert(G:eval s(Ybb(strlit "ev")64)=None).
{ unfold Ybb;cbn[eval];rewrite(YdJ s _ _ _ Ev);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn_charge_gas body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;match type of E with context[eval s ?x]=>change x with(Ybb(strlit "ev")64)in E end;rewrite G in E;discriminate.
Qed.
Theorem YaxS {F} (s t:state 64 F)ev j:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YsQ(dec_clock s)t(opcode_returned(n2w 91)j) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Code Ev(pc&z&rv&_&_&Work&Run&End).
set(en:=YaY(Ybg(YaX(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yly _ _ _ YaT4 en Op)as(_&Route&_);rewrite Route in Run.
destruct(YaT6 _ _ en z rv Code YaT5 Run)as(r&u&Body&_).
unfold Yh in Body;cbn[guestFn_op_jumpdest body]in Body.
destruct(YaSx _ _ _ _ _ _(set_locals FEMPTY(dec_clock en))_ _ Code(proj1 YaSz)Body)as(v&mid&Debit&_).
exact(YaxR _ mid ev v(Ev:FLOOKUP(globals(set_locals(YaSy "amount") (dec_clock(set_locals FEMPTY(dec_clock en)))))(strlit "ev")=Some(ValWord ev))Debit).
Qed.
End QKc.
Module Qa3.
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
Import QyQ.
Open Scope N_scope.
Import QZ Qc1.
Definition Ybk {F} (s:state 64 F) (p:word 64)off:=match Yj s p off with panSem.Word w=>w2n w end.
Definition Ygn {F} (s:state 64 F)ev rec:=if((Ybk s rec 32=? 0) &&negb(Ybk s ev 104=? 0))%bool then 1 else 0.
Definition YHP {F} (s:state 64 F) (f:word 64*word 64):=Ybk s(fst f)64+Ybk s(fst f)192+1+Ygn s(fst f) (snd f).
Definition YgY {F} (s:state 64 F)fs:=fold_right(fun f n=>YHP s f+n)0 fs.
Inductive spill_chain {F} (s:state 64 F):word 64->word 64->list(word 64*word 64)->Prop:= |spill_root ev rec:Yj s rec 16=panSem.Word(n2w 0) ->spill_chain s ev rec[(ev,rec)] |spill_child ev rec parent prev kind msg tail:kind<>n2w 0 ->Yjd s rec parent prev kind msg ->spill_chain s parent prev tail ->spill_chain s ev rec((ev,rec)::tail).
Definition YeY {F} (s:state 64 F)n:=exists ev rec chain,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ spill_chain s ev rec chain/\ n=YgY s chain.
Lemma Ymq {F} (s:state 64 F)ev rec xs:spill_chain s ev rec xs ->forall ys,spill_chain s ev rec ys ->xs=ys.
Proof.
intro A;induction A;intros ys B;inversion B;subst;unfold Yjd in*;try congruence.
all:repeat match goal with H:_/\ _|- _=>destruct H end;try congruence.
f_equal;eapply IHA;repeat match goal with H:memory s _=_,K:memory s _=_|- _=>rewrite H in K;injection K as<- end.
match goal with H:spill_chain s ?p ?v ?tail|- spill_chain s ?p2 ?v2 ?tail=>replace p2 with p by congruence;replace v2 with v by congruence;exact H end.
Qed.
Lemma YEp {F} (s:state 64 F)x y:YeY s x ->YeY s y ->x=y.
Proof.
intros(a&b&fs&A&B&C& ->) (p&q&gs&P&Q&D& ->).
rewrite A in P;injection P as<-;rewrite B in Q;injection Q as<-;rewrite(Ymq s _ _ fs C gs D);reflexivity.
Qed.
Lemma YaxT {F} (s:state 64 F)n:YeY s n ->0<n.
Proof.
intros(ev&rec&fs&_&_&H& ->);inversion H;subst;cbn[YgY List.fold_right];unfold YHP;lia.
Qed.
End Qa3.
Module Qjb.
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
Import QyQ.
Open Scope N_scope.
Import Qa3 Qc1 QZ.
Definition YaxU:list N:=[0;8;16;32;40].
Definition YaxV:list N:=[64;104;192].
Definition YaxW(p:word 64) (offsets:list N) (P:word 64->Prop):=forall i,List.In i offsets ->P(p+n2w i)%w.
Definition YaxX(f:word 64*word 64) (P:word 64->Prop):=YaxW(fst f)YaxV P/\ YaxW(snd f)YaxU P.
Definition YWv fs P:=forall f,List.In f fs ->YaxX f P.
Lemma YaxY {F} (s t:state 64 F)f P:YaxX f P -> (forall a,P a ->memory t a=memory s a) ->YHP t f=YHP s f.
Proof.
intros[E C]Safe;unfold YHP,Ygn,Ybk,Yj.
repeat rewrite Safe by(first[apply E|apply C];cbv[YaxV YaxU List.In];tauto);reflexivity.
Qed.
Lemma Y6z {F} (s t:state 64 F)fs P:YWv fs P -> (forall a,P a ->memory t a=memory s a) ->YgY t fs=YgY s fs.
Proof.
induction fs as[|f fs IH];intros Cells Safe;[reflexivity|].
change(YHP t f+YgY t fs=YHP s f+YgY s fs).
rewrite(YaxY s t f P(Cells f(or_introl eq_refl))Safe);f_equal.
apply IH;[intros p I;exact(Cells p(or_intror I))|exact Safe].
Qed.
Lemma YaxZ {F} (s t:state 64 F)ev rec fs P:spill_chain s ev rec fs -> (forall f,List.In f fs ->YaxW(snd f)YaxU P) -> (forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold Yj in*;rewrite Safe;[assumption|exact(Fields(ev,rec)(or_introl eq_refl)16 ltac:(cbv[YaxU List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f(or_intror I))|exact Safe]].
unfold Yjd,Yj in*;specialize(Fields(ev,rec) (or_introl eq_refl));cbn[snd]in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite(proj1 WORD_ADD_0)in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv[YaxU List.In];tauto);assumption.
Qed.
End Qjb.
Module QEV.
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
Import Qx9 Qcd QyQ.
Open Scope N_scope.
Import Qea QZ QN QT QU QbU QaF Qab.
Import QKc Qx9 FrameIterationWork Qer QJ.
Import Qvv Qc2.
Definition Yaxa {F} (s t:state 64 F) (ev:word 64):=FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\ FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\ (forall addr,YaxQ ev addr ->memory t addr=memory s addr).
Theorem Yaxb {F} (s t:state 64 F)ev k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->YsQ(dec_clock s)t(opcode_returned(n2w 0)k) ->Yaxa s t ev.
Proof.
intros C Ev Room E;destruct(YaxP s t k ev C Ev E)as(G&Safe).
split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|]].
intros addr Out;apply Safe;intros i[<-|[<-|[]]];apply YUD;try assumption;reflexivity.
Qed.
Theorem Yaxc {F} (s t:state 64 F)ev k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->YsQ(dec_clock s)t(opcode_returned(n2w 91)k) ->Yaxa s t ev.
Proof.
intros C Ev Room E;pose proof(YaxS s t ev k C Ev E)as Dom.
destruct E as(pc&z&rv&_&_&Work&Run&End).
set(en:=YaY(Ybg(YaX(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yj s ev 64)as[reg]eqn:R.
destruct(YaxA en z ev reg rv k C Op Ev(Ye1 en ev 64 reg Ev Dom R)Run Work)as(after&New&Debit&Cap&Active&Pointer&Writes).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
pose proof(f_equal(@globals 64 F)End)as G;change(globals t=globals z)in G.
split;[rewrite G,Active,Ev;reflexivity|split;[rewrite G;exact Pointer|]].
intros addr Out;rewrite M;apply Writes;intros i[<-|[<-|[<-|[]]]];apply YUD;try assumption;reflexivity.
Qed.
End QEV.
Module QEW.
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
Import QEC Qcd QyQ.
Open Scope N_scope.
Import Qea QZ QN QT QU QbU QaF Qab.
Import QKc FrameIterationWork Qer QJ.
Import Qvv Qc2 Qa6 Qa3 Qjb QEV.
Definition Yaxd(ev rec:word 64)tail:=YaxW rec YaxU(YaxQ ev) /\ YWv tail(YaxQ ev).
Lemma Yaxe {F} (s t:state 64 F)ev rec tail:spill_chain s ev rec((ev,rec)::tail) ->Yaxd ev rec tail ->Yaxa s t ev ->spill_chain t ev rec((ev,rec)::tail) /\YgY t tail=YgY s tail.
Proof.
intros Chain[Head Rest] (_&_&Safe);split.
- apply(YaxZ s t ev rec _(YaxQ ev)Chain);[|exact Safe].
intros f[<-|I];[exact Head|exact(proj2(Rest f I))].
- exact(Y6z s t tail _ Rest Safe).
Qed.
Lemma Yaxf ev i:(i=104 \/i=192) ->YaxH ev(ev+n2w i)%w.
Proof.
intros D;destruct D as[->| ->];intros j[<-|[<-|[<-|[]]]]Eq;lazymatch type of Eq with(ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(Ydy ev a b ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate end.
Qed.
Theorem Yaxg {F} (s t:state 64 F)ev rec tail k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->spill_chain s ev rec((ev,rec)::tail) ->Yaxd ev rec tail ->YsQ(dec_clock s)t(opcode_returned(n2w 91)k) ->exists n,YeY t n/\ n+1=YgY s((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Step;pose proof(YaxS s t ev k C Ev Step)as Dom.
pose proof(Yaxc s t ev k C Ev Room Step)as Eff.
destruct(Yaxe s t ev rec tail Chain Sep Eff)as(Next&Equal).
destruct Eff as(G&K&Safe).
destruct Step as(pc&z&rv&_&_&Work&Run&End).
set(en:=YaY(Ybg(YaX(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yj s ev 64)as[reg]eqn:R.
destruct(YaxA en z ev reg rv k C Op Ev(Ye1 en ev 64 reg Ev Dom R)Run Work)as(after&New&Debit&Cap&Active&Pointer&Writes).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
exists(YgY t((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite G,K;auto.
- change(YHP t(ev,rec)+YgY t tail+1=YHP s(ev,rec)+YgY s tail).
rewrite Equal;unfold YHP,Ygn,Ybk;cbn[fst snd];unfold Yj in*.
rewrite(Safe _(proj1 Sep 32 ltac:(cbv[YaxU List.In];tauto))).
rewrite M,New,R.
rewrite(Writes _(Yaxf ev 192(or_intror eq_refl))),(Writes _(Yaxf ev 104(or_introl eq_refl))).
change(memory en)with(memory s);lia.
Qed.
End QEW.
Module QIr.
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
Import QyQ.
Open Scope N_scope.
Import QT QU QbU QaF FrameIterationWork Qer Qab Qbd.
Import extra.
Import Qer Qbd.
Definition Yaxh(op:word 8):=match Yf6(w2w op)dispatcher with|Some(_,Some(Raise _ _))=>true|_=>false end.
Lemma Yaxi {F} (s t:state 64 F)op rv:Ya s(strlit "op")(w2w op) ->Yaxh op=true ->evaluate(dispatcher,s)<>(Some(panSem.Return rv),t).
Proof.
intros Op;unfold Yaxh;destruct(Yf6(w2w op)dispatcher)as[[n[leaf|]]|]eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(Yly _ _ _ R s Op)as(_&Route&_);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_&&_)%bool;discriminate.
Qed.
Theorem Yaxj {F} (s t:state 64 F)op j:YsQ s t(opcode_returned op j) ->Yaxh op=false.
Proof.
intros(pc&z&rv&_&_&_&Run&_);destruct(Yaxh op)eqn:B;[|reflexivity].
exfalso;refine(Yaxi(YaY(Ybg(YaX s)pc)(w2w op))z op rv _ B Run).
unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QIr.
Module QJA.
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
Import Qx9 QyQ.
Open Scope N_scope.
Import Qwc QZ QN QT QU QbU QaF Qab.
Import Qx9 FrameIterationWork Qer QJ.
Import Qvv Qa6 Qa3 QEV QEW.
Lemma Yaxk {F} (s t:state 64 F)ev j:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YsQ(dec_clock s)t(opcode_returned(n2w 0)j) ->Ybk t ev 104=0.
Proof.
intros C Ev(pc&z&rv&_&_&Work&Run&End).
set(en:=YaY(Ybg(YaX(dec_clock s))pc)(w2w(n2w 0:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 0))by reflexivity.
destruct(YaTA en z ev rv j C Op Ev Run Work)as(_&Zero&_).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
unfold Ybk,Yj;rewrite M,Zero;reflexivity.
Qed.
Lemma Yaxl ev i:(i=64 \/i=192) ->YaxO ev(ev+n2w i)%w.
Proof.
intros D;destruct D as[->| ->];intros j[<-|[<-|[]]]Eq;lazymatch type of Eq with(ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(Ydy ev a b ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate end.
Qed.
Theorem Yaxm {F} (s t:state 64 F)ev rec tail k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->spill_chain s ev rec((ev,rec)::tail) ->Yaxd ev rec tail ->Ygn s ev rec=1 ->YsQ(dec_clock s)t(opcode_returned(n2w 0)k) ->exists n,YeY t n/\ n+1=YgY s((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Ready Step;pose proof(Yaxb s t ev k C Ev Room Step)as Eff.
destruct(Yaxe s t ev rec tail Chain Sep Eff)as(Next&Equal).
destruct(YaxP s t k ev C Ev Step)as(Glob&Keep).
pose proof(Yaxk s t ev k C Ev Step)as Halt.
assert(Off:Ygn t ev rec=0)by(unfold Ygn;rewrite Halt;destruct(_=?_);reflexivity).
exists(YgY t((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite Glob;auto.
- change(YHP t(ev,rec)+YgY t tail+1=YHP s(ev,rec)+YgY s tail).
rewrite Equal;unfold YHP;cbn[fst snd];rewrite Ready,Off;unfold Ybk,Yj.
rewrite(Keep _(Yaxl ev 64(or_introl eq_refl))),(Keep _(Yaxl ev 192(or_intror eq_refl)));lia.
Qed.
End QJA.
Module Qhh.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qmo QT QQ QJ QuM.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qjf QbX Qe7 QSX.
Import words.
Import Qa5 FrameIterationWork Qvv QyQ QJ QaR QfC.
Import Qh7 Qa3.
Definition YUF {F} root(start:state 64 F):=forall s t n,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->exists m,YeY t m/\ m<n.
Definition Yaxn {F} root(start s:state 64 F)j:=reached root start Yb7 s/\ mapped s/\ ((~Ymw s/\ j=0) \/YeY s j).
End Qhh.
Module QfS.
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
Import QyQ.
Open Scope N_scope.
Import QZ Qa3 QpO Qam QT.
Definition spendable {F} (s:state 64 F)ev:=Ybk s ev 64+Ybk s ev 192.
Lemma Yaxo(a b:word 64):w2n(a+b)%w<=w2n a+w2n b.
Proof. unfold word_add;rewrite w2n_n2w;apply N.mod_le;discriminate. Qed.
Lemma Yaxp {F} (s t:state 64 F)ev reg spill ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybb(strlit "ev")64)=Some(ValWord reg) ->eval s(Ybb(strlit "ev")192)=Some(ValWord spill) ->evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->spendable t ev<=w2n reg+w2n spill.
Proof.
intros Ev G S E;destruct(YahC s t ev reg spill ret Ev G S E)as(Sum&Zero&_).
unfold spendable,Ybk,Yj;rewrite Sum,Zero;change(w2n(reg+spill)%w+0<=w2n reg+w2n spill).
rewrite N.add_0_r;apply Yaxo.
Qed.
End QfS.
Module QJt.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qam QaH QaM Qa6 QlW.
Local Opaque evaluate.
Import Qao Qc2 QZ QiN Qaa QdA QpO QfS.
Lemma Yaxq {F} (s t:state 64 F)ev spent left err ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->eval s(Ybb(strlit "ev")184)=Some(ValWord spent) ->eval s(Ybb(strlit "ev")64)=Some(ValWord left) ->evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->Yj t ev 192=Yj s ev 192.
Proof.
intros Ev Err Spent Left Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(YcY _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(YdJ s _ ev 184 Ev)as A.
destruct(YbS _ _ _ _ _ _ A(YaL5 s _ _ _ _ Spent Left)Burn)as(_&Charged&OtherBurn).
destruct(Ybl _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbS _ _ _ _ _ _(YdJ u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybl _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbS _ _ _ _ _ _(YdJ v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
destruct(Ybl _ _ _ _ Flag)as(_&Gz).
change(memory z(ev+n2w 192)%w=memory s(ev+n2w 192)%w);rewrite Rest,Other,OtherBurn by frame_offsets;reflexivity.
Qed.
Lemma Yaxr {F} (s t:state 64 F)ev addr value ptr w:eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) ->(ev+n2w 192)%w<>ptr ->evaluate(Store addr value,s)=(None,t) ->Yj t ev 192=Yj s ev 192.
Proof. intros A V D E;exact(proj2(proj2(YbS _ _ _ _ _ _ A V E))_ D). Qed.
Lemma Yaxs {F} (s t:state 64 F)ev rec ret:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->(ev+n2w 192)%w<>(rec+n2w 32)%w ->evaluate(YahG,s)=(Some(panSem.Return ret),t) ->Yj t ev 192=Yj s ev 192.
Proof.
intros C D E;destruct(YcY _ _ _ _ _ _ E)as(u&W&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as _<-|discriminate].
exact(Yaxr s u ev _(panLang.Const(n2w 1))_(n2w 1) (YdJ s _ rec 32 C)eq_refl D W).
Qed.
Theorem Yaxt {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(YgT 64)=Some(ValWord left) ->eval s(YgT 192)=Some(ValWord spill) ->Yj s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->Yj t ev 192=panSem.Word(n2w 0).
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct(Yre _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &Look&Refill&Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YahC(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit&Clear&G&Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yj v ev 184=Yj s ev 184)in Same.
assert(Reg:YahE v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/i=184 \/i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qao.Ync write eq_refl _ _ _ Store). }
destruct(YahF v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(YdJ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots&Gz).
rewrite(Yaxs z t ev rec ret ltac:(rewrite Gz,G;exact Rec) (Apart 192 ltac:(auto))Body).
rewrite(Yaxr v z ev _(Var Local(strlit "err"))_ err(YdJ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)Store);exact Clear.
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch YahG,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite YahI in Run.
destruct(Yre _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv' &z&A&L&Halt&Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as<-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(YahD entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero&Charged&_&Gz).
+apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+exact Halt.
+lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite YahI in Clean.
destruct(YcY _ _ _ _ _ _ Clean)as(x&Put&Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(YahF w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(YdJ _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx&Gx).
destruct(YcY _ _ _ _ _ _ Tail)as(y&Put2&End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(YahF x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (YdJ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy&Gy).
rewrite(Yaxs y t ev rec ret ltac:(rewrite Gy,Gx,Gz,G;exact Rec) (Apart 192 ltac:(auto))End).
rewrite(Yaxr x y ev _(panLang.Const(n2w 0))_(n2w 0) (YdJ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)Put2).
rewrite(Yaxr w x ev _(Var Global(strlit "evm_empty"))_ empty(YdJ _ _ _ 120 Ew)Em ltac:(frame_offsets)Put).
change(Yj z ev 192=panSem.Word(n2w 0)).
rewrite(Yaxq entry z ev spent(left+spill)%w err rv' Eu eq_refl).
*exact Clear.
*apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
*apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
*exact Halt.
Qed.
Theorem Yaxu {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(YgT 64)=Some(ValWord left) ->eval s(YgT 192)=Some(ValWord spill) ->Yj s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->spendable t ev<=w2n left+w2n spill.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run.
pose proof(YahK s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run)as Result.
pose proof(Yaxt s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run)as Clear.
unfold YahJ in Result;destruct(bool_decide _)in Result;destruct Result as[Reg _];unfold spendable,Qa3.Ybk;rewrite Reg,Clear.
- change(w2n(left+spill)%w+0<=w2n left+w2n spill);rewrite N.add_0_r;apply Yaxo.
- change(0<=w2n left+w2n spill);lia.
Qed.
End QJt.
Module Qa5z.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qam QaH QaM Qa6 QlW.
Local Opaque evaluate.
Import QiN.
Import QZ Qa3D Qab Qep.
Local Opaque Yi.
Definition Yaxv:=match Yh guestFn_charge_state_gas with|Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yaxw:=match Yaxv with|Seq _(DecCall _ _ _ _(Seq(If _(Dec _ _ _ q)_)_))=>q|_=>panLang.Skip end.
Definition Yaxx {F} (s:state 64 F)ev reg bank debt:=Yj s ev 64=panSem.Word reg/\ Yj s ev 72=panSem.Word bank/\ Yj s ev 192=panSem.Word debt.
Lemma Yaxy {F} (s t:state 64 F)ev gl rem debt ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "gl")gl ->Ya s(strlit "rem")rem ->eval s(YgT 192)=Some(ValWord debt) ->evaluate(Yaxw,s)=(Some(panSem.Return ret),t) ->Yaxx t ev(gl-rem)%w(n2w 0) (debt+rem)%w.
Proof.
intros G Gas Rem D Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Reset&More).
destruct(YcY _ _ _ _ _ _ More)as(v&Pay&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(z&Owe&End).
pose proof(YdJ s _ ev 72 G)as P.
assert(Z:eval s(Const(n2w 0))=Some(ValWord(n2w 0)))by reflexivity.
destruct(YbS _ _ _ _ _ _ P Z Reset)as(_&Zero&_).
destruct(Ybl _ _ _ _ Reset)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact G).
assert(Du:eval u(YgT 192)=Some(ValWord debt))by(eapply YaLD;[exact G|exact P|exact D|exact Reset|frame_offsets|eauto]).
assert(X:eval u(Op Sub[Var Local(strlit "gl");Var Local(strlit "rem")])=Some(ValWord(gl-rem)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lu,Gas,Rem;reflexivity).
pose proof(YdJ u _ ev 64 Eu)as Q.
destruct(YbS _ _ _ _ _ _ Q X Pay)as(_&Paid&Keep).
destruct(Ybl _ _ _ _ Pay)as(Lv&Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Dv:eval v(YgT 192)=Some(ValWord debt))by(eapply YaLD;[exact Eu|exact Q|exact Du|exact Pay|frame_offsets|eauto]).
assert(V:eval v(Var Local(strlit "rem"))=Some(ValWord rem))by(cbn[eval];rewrite Lv,Lu;exact Rem).
pose proof(YaL5 v _ _ _ _ Dv V)as Sum.
destruct(YbS _ _ _ _ _ _(YdJ v _ ev 192 Ev)Sum Owe)as(_&Added&Keep').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Yaxx,Yj;change(memory(empty_locals z))with(memory z).
split;[rewrite Keep' by frame_offsets;exact Paid|split;[rewrite Keep',Keep by frame_offsets;exact Zero|exact Added]].
Qed.
Lemma Yaxz {F} (s t:state 64 F)x y out:Ya s(strlit "a")x ->Ya s(strlit "b")y ->w2n x+w2n y<dimword 64 ->evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out=ValWord(x+y)%w.
Proof.
intros X Y Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&V&B&_).
cbn[eval extra.OPT_MMAP]in V;rewrite X,Y in V;injection V as<-;rewrite(proj1 WORD_ADD_0)in B.
set(st:=set_var(strlit "s") (ValWord(x+y)%w)s)in*.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+y)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w,N.mod_small by assumption;reflexivity).
assert(G:eval st(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite S,A;cbn[ValWord word_cmp];rewrite word_lo_w2n,Sum;destruct(N.ltb_spec(w2n x+w2n y) (w2n x));[lia|reflexivity]. }
pose proof(guard_return _ _ _ _ _ _ _ G B)as R.
change(evaluate(panLang.Return(Var Local(strlit "s")),st)=(Some(panSem.Return out),u))in R.
apply Yuw in R;change(FLOOKUP(locals st)(strlit "s")=Some out)in R;rewrite S in R;congruence.
Qed.
Fixpoint always_leaves(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Seq _ b|Dec _ _ _ b=>always_leaves b|_=>false end.
Lemma Yay0 {F} p:always_leaves p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Q st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e)as[v|];[|discriminate];destruct(bool_decide _);[|discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as ->_;eapply IHp;eauto.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st))as[[r|]u];[discriminate|eapply IHp2;eauto].
- repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
- repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
Qed.
Lemma Yay1 {F} yes tail k a(s t:state 64 F)x y ret:Ya s k x ->Ya s a y ->always_leaves yes=true ->evaluate(Seq(If(Cmp NotLower(Var Local k) (Var Local a))yes panLang.Skip)tail,s)=(Some(panSem.Return ret),t) ->if w2n x<? w2n y then evaluate(tail,s)=(Some(panSem.Return ret),t)else evaluate(yes,s)=(Some(panSem.Return ret),t).
Proof.
intros X Y Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n x<? w2n y);cbn iota in E.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(evaluate(yes,s))as[[r|]u]eqn:B;[exact E|exfalso;exact(Yay0 _ Q _ _ B)].
Qed.
End Qa5z.
Module Qa60.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qax Qam QaH QaM Qa6 QlW.
Local Opaque evaluate.
Import QiN.
Import QZ Qc2 Qa3D Qab.
Local Opaque Yi.
Definition Yay2:=match Yh guestFn_credit_state_gas_refund with|Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition local_word k:exp 64:=Var Local(strlit k).
Lemma Yay3 {F} (s t:state 64 F)ev reg bank spill amount part ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->Ya s(strlit "spilled")spill ->Ya s(strlit "from_gl")part ->eval s(YgT 64)=Some(ValWord reg) ->eval s(YgT 72)=Some(ValWord bank) ->evaluate(Yay2,s)=(Some(panSem.Return ret),t) ->Yj t ev 64=panSem.Word(reg+part)%w/\ Yj t ev 192=panSem.Word(spill-part)%w/\ Yj t ev 72=panSem.Word(bank+(amount-part))%w/\ (forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 192)%w ->a<>(ev+n2w 72)%w ->memory t a=memory s a).
Proof.
intros G A S P R B Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Pay&Rest).
destruct(YcY _ _ _ _ _ _ Rest)as(v&Clear&Later).
destruct(YcY _ _ _ _ _ _ Later)as(z&Save&End).
assert(X:eval s(Op Add[YgT 64;local_word "from_gl"])=Some(ValWord(reg+part)%w))by(apply YaL5;[exact R|exact P]).
pose proof(YdJ s _ ev 64 G)as Ptr.
destruct(YbS _ _ _ _ _ _ Ptr X Pay)as(_&Up&Keep).
destruct(Ybl _ _ _ _ Pay)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact G).
assert(Bu:eval u(YgT 72)=Some(ValWord bank))by(eapply YaLD;[exact G|exact Ptr|exact B|exact Pay|frame_offsets|eauto]).
assert(Y:eval u(Op Sub[local_word "spilled";local_word "from_gl"])=Some(ValWord(spill-part)%w))by(cbn[local_word eval extra.OPT_MMAP];rewrite Lu,S,P;reflexivity).
pose proof(YdJ u _ ev 192 Eu)as Pu.
destruct(YbS _ _ _ _ _ _ Pu Y Clear)as(_&Down&Keep').
destruct(Ybl _ _ _ _ Clear)as(Lv&Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Bv:eval v(YgT 72)=Some(ValWord bank))by(eapply YaLD;[exact Eu|exact Pu|exact Bu|exact Clear|frame_offsets|eauto]).
assert(Diff:eval v(Op Sub[local_word "amount";local_word "from_gl"])=Some(ValWord(amount-part)%w))by(cbn[local_word eval extra.OPT_MMAP];rewrite Lv,Lu,A,P;reflexivity).
pose proof(YaL5 v _ _ _ _ Bv Diff)as Z.
destruct(YbS _ _ _ _ _ _(YdJ v _ ev 72 Ev)Z Save)as(_&Added&Keep'').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Yj;change(memory(empty_locals z))with(memory z);split;[rewrite Keep'',Keep' by frame_offsets;exact Up|].
split;[rewrite Keep'' by frame_offsets;exact Down|split;[exact Added|]].
intros a D1 D2 D3;rewrite Keep'',Keep',Keep by assumption;reflexivity.
Qed.
Theorem Yay4 {F} (s t:state 64 F)ev reg bank spill amount ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->Yj s ev 64=panSem.Word reg ->Yj s ev 72=panSem.Word bank ->Yj s ev 192=panSem.Word spill ->evaluate(Yh guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->let part:=YTc true amount spill in Yj t ev 64=panSem.Word(reg+part)%w/\ Yj t ev 192=panSem.Word(spill-part)%w/\ Yj t ev 72=panSem.Word(bank+(amount-part))%w/\ (forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 192)%w ->a<>(ev+n2w 72)%w ->memory t a=memory s a).
Proof.
intros C Ev Amount Dom Reg Bank Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Bind& ->).
pose proof(Ye1 s ev 192 spill Ev(Dom _ ltac:(cbn;auto))Spill)as S.
change(eval s(YgT 192)=Some v)in Read;rewrite S in Read;injection Read as<-.
set(entry:=set_var(strlit "spilled") (ValWord spill)s)in*.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&b&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(A:Ya entry(strlit "amount")amount)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amount).
assert(Sp:Ya entry(strlit "spilled")spill)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,Sp in Args;injection Args as<-.
change(code entry)with(code s)in Look;rewrite C in Look.
pose proof(YadE true _ _ _ _ _(dec_clock entry)z _ Look Call)as ->.
change(strlit "min")with(YadC true)in Look;unfold lookup_code in Look;rewrite YadD in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YDy F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock entry))z _ C Call)as Fr.
lazymatch type of Body with evaluate(_,?st)=_=>set(st0:=st)in Body end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(D:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(G:FLOOKUP(globals st0)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
destruct(Yay3 st0 u ev reg bank spill amount(YTc true amount spill)ret G)as(R&Down&B&Other).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sp.
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- apply(Ye1 _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold Yj;rewrite Mem;exact Reg].
- apply(Ye1 _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold Yj;rewrite Mem;exact Bank].
- exact Body.
- split;[exact R|split;[exact Down|split;[exact B|]]].
intros addr X Y Z;change(memory u addr=memory s addr);rewrite(Other _ X Y Z),Mem;reflexivity.
Qed.
End Qa60.
Module QI7.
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
Import QyQ.
Open Scope N_scope.
Import QZ Qa3 QT QfS Qa5z Qa60 Qa3D QN QU.
Lemma Yay5 {F} (s:state 64 F)ev reg spill:Yj s ev 64=panSem.Word reg ->Yj s ev 192=panSem.Word spill ->spendable s ev=w2n reg+w2n spill.
Proof. intros A B;unfold spendable,Ybk;rewrite A,B;reflexivity. Qed.
Theorem Yay6 {F} (s t:state 64 F)ev reg bank spill amount ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->Yaxx s ev reg bank spill ->evaluate(Yh guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom(Reg&Bank&Spill)Run.
destruct(Yay4 s t ev reg bank spill amount ret C Ev A Dom Reg Bank Spill Run)as(Up&Down&_).
rewrite(Yay5 s ev _ _ Reg Spill),(Yay5 t ev _ _ Up Down).
set(part:=YTc true amount spill)in*.
assert(L:w2n part<=w2n spill)by(unfold part;rewrite YadF;apply N.le_min_r).
pose proof(Yaxo reg part);rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End QI7.
Module Qhj.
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
Import QyQ.
Open Scope N_scope.
Import Qam QZ QN QT Qab.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal QcX.
Definition Ynl:=Yh guestFn_frame_exception.
Lemma Yay7: (call_global_check(strlit "ev")(preserves_key(strlit "ev")2)Ynl,call_global_check(strlit "cur_cont")(preserves_key(strlit "cur_cont")2)Ynl)=(true,true).
Proof. vm_compute;reflexivity. Qed.
Lemma YMp {F} (s t:state 64 F)ev rec rv:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Ygn t ev rec=0.
Proof.
intros C E R Run.
pose proof(YbP _ _(YbL(strlit "ev")2)_(f_equal fst Yay7)s t _ C Run)as Et.
pose proof(YbP _ _(YbL(strlit "cur_cont")2)_(f_equal snd Yay7)s t _ C Run)as Rt.
rewrite E in Et;rewrite R in Rt;split;[exact Et|split;[exact Rt|]].
pose proof(YahL s t rv Run)as D;unfold YTX,Ybb in D;cbn[eval]in D.
rewrite(YdJ t _ _ 32 Rt)in D;cbn[ValWord mem_load mem_load_f is_wf_shape]in D.
destruct(classical_dec _)in D;[|discriminate D];destruct(memory t(rec+n2w 32)%w)as[w]eqn:W;injection D as ->.
unfold Ygn,Ybk,Yj;rewrite W;reflexivity.
Qed.
End Qhj.
Module Qd3.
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
Import QT QN QU QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qa1 Qam QaH QaM Qa6 QlW.
Local Opaque evaluate.
Import Qao QxK Qc2 QZ QiN Qaa QdA QpO.
Lemma Yay8 {F} (s t:state 64 F)ev left spill ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ybb(strlit "ev")64)=Some(ValWord left) ->eval s(Ybb(strlit "ev")192)=Some(ValWord spill) ->evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->forall addr,(forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Left Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(msg&last&_&Body& ->).
set(entry:=set_var(strlit "msg")msg s)in*.
destruct(YcY _ _ _ _ _ _ Body)as(u&Add&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Copy&Tail').
destruct(YcY _ _ _ _ _ _ Tail')as(z&Clear&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
assert(L:eval entry(Ybb(strlit "ev")64)=Some(ValWord left))by exact Left.
assert(S:eval entry(Ybb(strlit "ev")192)=Some(ValWord spill))by exact Spill.
destruct(YbS _ _ _ _ _ _(YdJ entry _ ev 64 Ev) (YaL5 entry _ _ _ _ L S)Add)as(_&Credit&OtherAdd).
destruct(Ybl _ _ _ _ Add)as(_&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(Ybl _ _ _ _ Copy)as(_&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbS _ _ _ _ _ _(YdJ v _ ev 192 Evv) (eq_refl:eval v(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybl _ _ _ _ Clear)as(_&Gz).
assert(G:globals z=globals s)by(rewrite Gz,Gv,Gu;reflexivity).
pose proof(YaXL _ _ _ _ _(YdJ u _ ev 72 Eu)Copy)as OtherCopy.
intros addr Sep;change(memory z addr=memory s addr).
rewrite Other by(apply Sep;cbn;auto).
rewrite(YaXL _ _ _ _ _(YdJ u _ ev 72 Eu)Copy)by(apply Sep;cbn;auto).
rewrite OtherAdd by(apply Sep;cbn;auto);reflexivity.
Qed.
Lemma Yay9 {F} (s t:state 64 F)ev spent left err ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->eval s(Ybb(strlit "ev")184)=Some(ValWord spent) ->eval s(Ybb(strlit "ev")64)=Some(ValWord left) ->evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->forall addr,(forall i,List.In i[64;160;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Err Spent Left Run.
destruct(YcY _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(YcY _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(YdJ s _ ev 184 Ev)as A.
destruct(YbS _ _ _ _ _ _ A(YaL5 s _ _ _ _ Spent Left)Burn)as(_&Charged&OtherBurn).
destruct(Ybl _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbS _ _ _ _ _ _(YdJ u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybl _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbS _ _ _ _ _ _(YdJ v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
destruct(Ybl _ _ _ _ Flag)as(_&Gz).
intros addr Sep;change(memory z addr=memory s addr);rewrite Rest,Other,OtherBurn by(apply Sep;cbn;auto);reflexivity.
Qed.
Definition Ye3(ev rec addr:word 64):= (forall i,List.In i[64;72;120;128;160;184;192] ->addr<>(ev+n2w i)%w) /\ addr<>(rec+n2w 32)%w.
Lemma YayA {F} (s t:state 64 F)rec ret addr:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->addr<>(rec+n2w 32)%w ->evaluate(YahG,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Cur D E;destruct(YcY _ _ _ _ _ _ E)as(u&W&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as _<-|discriminate].
exact(proj2(proj2(YbS _ _ _ _ _ _(YdJ s _ rec 32 Cur) (eq_refl:eval s(panLang.Const(n2w 1))=_)W))addr D).
Qed.
Theorem YayB {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(YgT 64)=Some(ValWord left) ->eval s(YgT 192)=Some(ValWord spill) ->Yj s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->forall addr,Ye3 ev rec addr ->memory t addr=memory s addr.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E addr(Outside&DoneAway).
destruct(Yre _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &Look&Refill&Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YahC(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit&Clear&G&Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yj v ev 184=Yj s ev 184)in Same.
assert(Initial:memory v addr=memory s addr).
{ exact(Yay8(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill addr ltac:(intros i H;apply Outside;cbn[List.In]in H|- *;tauto)). }
assert(Reg:YahE v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/i=184 \/i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qao.Ync write eq_refl _ _ _ Store). }
destruct(YahF v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(YdJ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots&Gz).
rewrite(YayA z t rec ret addr ltac:(rewrite Gz,G;exact Rec)DoneAway Body).
rewrite(proj2(proj2(YbS _ _ _ _ _ _(YdJ v _ ev 160 Eu) (Uerr:eval v(Var Local(strlit "err"))=Some(ValWord err))Store))addr ltac:(apply Outside;cbn;auto 10));exact Initial.
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch YahG,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite YahI in Run.
destruct(Yre _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv' &z&A&L&Halt&Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as<-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(YahD entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero&Charged&_&Gz).
+apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+exact Halt.
+lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite YahI in Clean.
destruct(YcY _ _ _ _ _ _ Clean)as(x&Put&Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(YahF w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(YdJ _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx&Gx).
destruct(YcY _ _ _ _ _ _ Tail)as(y&Put2&End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(YahF x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (YdJ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy&Gy).
rewrite(YayA y t rec ret addr ltac:(rewrite Gy,Gx,Gz,G;exact Rec)DoneAway End).
rewrite(proj2(proj2(YbS _ _ _ _ _ _(YdJ x _ ev 128 Ex) (eq_refl:eval x(panLang.Const(n2w 0))=_)Put2))addr ltac:(apply Outside;cbn;auto 10)).
rewrite(proj2(proj2(YbS _ _ _ _ _ _(YdJ w _ ev 120 Ew)Em Put))addr ltac:(apply Outside;cbn;auto 10)).
change(memory z addr=memory s addr).
rewrite(Yay9 entry z ev spent(left+spill)%w err rv' Eu eq_refl).
*exact Initial.
*apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
*apply(Ye1 _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
*exact Halt.
*intros i I;apply Outside;cbn[List.In]in I|- *;tauto.
Qed.
End Qd3.
Module QiA.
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
Import QyQ.
Open Scope N_scope.
Import Qa3 Qc1 QZ Qjb QfS.
Definition YayC:list N:=[0;8;16;40].
Lemma Yqp {F} (s t:state 64 F)ev rec fs P:spill_chain s ev rec fs -> (forall f,List.In f fs ->YaxW(snd f)YayC P) -> (forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold Yj in*;rewrite Safe;[assumption|exact(Fields(ev,rec)(or_introl eq_refl)16 ltac:(cbv[YayC List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f(or_intror I))|exact Safe]].
unfold Yjd,Yj in*;specialize(Fields(ev,rec) (or_introl eq_refl));cbn[snd]in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite(proj1 WORD_ADD_0)in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv[YayC List.In];tauto);assumption.
Qed.
Theorem YayD {F} (s t:state 64 F)ev rec tail:FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->spill_chain s ev rec((ev,rec)::tail) -> (forall i,List.In i YayC ->Yj t rec i=Yj s rec i) ->YWv tail(fun a=>memory t a=memory s a) ->spendable t ev<=spendable s ev ->Ygn s ev rec=1 ->Ygn t ev rec=0 ->exists m,YeY t m/\m<YgY s((ev,rec)::tail).
Proof.
intros E C Ch Head Tail Sum On Off.
assert(Keep:spill_chain t ev rec((ev,rec)::tail)).
{ apply(Yqp s t ev rec _(fun a=>memory t a=memory s a)Ch);[|auto].
intros f[<-|I]i J;[exact(Head i J)|].
apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[YaxU List.In];tauto. }
assert(T:YgY t tail=YgY s tail)by exact(Y6z s t tail _ Tail(fun a H=>H)).
exists(YgY t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|].
change(YHP t(ev,rec)+YgY t tail<YHP s(ev,rec)+YgY s tail).
unfold YHP;cbn[fst snd];rewrite T,On,Off;unfold spendable in Sum;lia.
Qed.
End QiA.
Module QRz.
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
Import QyQ.
Open Scope N_scope.
Import QN QT Qab.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 QEW Qa5 QJA QJ.
Definition YayE {F} (s:state 64 F):=forall ev rec tail,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->spill_chain s ev rec((ev,rec)::tail) ->w2n ev+280<=dimword 64/\ Yaxd ev rec tail/\Ygn s ev rec=1.
Lemma YayF {F} (s:state 64 F)n:YeY s n ->exists ev rec tail,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ spill_chain s ev rec((ev,rec)::tail) /\ n=YgY s((ev,rec)::tail).
Proof.
intros(ev&rec&fs&E&R&C& ->);inversion C;subst;eexists _,_,_;repeat split;eassumption.
Qed.
Lemma YayG {F} (s t:state 64 F)b k n:code s=Yi -> (b=n2w 0 \/b=n2w 91) ->YayE s ->YeY s n ->YsQ(dec_clock s)t(opcode_returned b k) ->exists m,YeY t m/\m<n.
Proof.
intros C Kind L P Step;destruct(YayF s n P)as(ev&rec&tail&Ev&Cur&Ch& ->).
destruct(L ev rec tail Ev Cur Ch)as(Room&Sep&Ready);destruct Kind as[->| ->].
- destruct(Yaxm s t ev rec tail k C Ev Cur Room Ch Sep Ready Step)as(m&Next&Paid);exists m;split;[exact Next|lia].
- destruct(Yaxg s t ev rec tail k C Ev Cur Room Ch Sep Step)as(m&Next&Paid);exists m;split;[exact Next|lia].
Qed.
End QRz.
Module Qa61.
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
Import QyQ.
Open Scope N_scope.
Import QN QT QU QbU QaF FrameIterationWork Qer Qab Qbd Qap.
Import extra.
Import Qer Qbd Qap QaA QIr Qab Qa5 Qcn QcX Qrh.
Lemma YayH {F} (s t:state 64 F)op tag exn:Ya s(strlit "op")(w2w op) ->Yaxh op=true ->evaluate(dispatcher,s)=(Some(Exception tag exn),t) ->Yl t=Yl s.
Proof.
intros Op;unfold Yaxh;destruct(Yf6(w2w op)dispatcher)as[[n[leaf|]]|]eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(Yly _ _ _ R s Op)as(_&Route&_);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_&&_)%bool;try discriminate;inversion Run;subst;reflexivity.
Qed.
Definition YayI {F} (s t:state 64 F) (byte:word 8):=exists pc u z exn,let at_call:=Ybg(YaX s)pc in let entry:=YaY at_call(w2w byte)in evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ evaluate(YwF,set_var(strlit "err")exn(set_locals(locals at_call)z))=(None,u) /\Yl t=Yl u.
Theorem YayJ {F} (s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YbE s t k \/ (exists b j,YsQ s t(opcode_returned b j)) \/ (exists b j h,YsQ s t(opcode_failed b j h) /\YayI s t b).
Proof.
intros C E W;destruct(YlL s t k C E W)as[Done|(pc&u&b&n&Pc&Byte&Call&N&End& ->)];[left;exact Done|right].
set(at_call:=Ybg(YaX s)pc)in*.
destruct(YgS at_call u _ n C Byte Call N)as(z&j&J& [(rv&Run& -> & ->)|(exn&h&Run&Handler&H& ->)]).
- left;exists b,j,pc,z,rv;auto.
- right;exists b,j,h;split.
+exists pc,z,exn;split;[exact Pc|split;[exact Byte|split;[exact J|split;[exact Run|]]]].
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
split;[apply(YaoR u t End);exact(YahM caught u Cz Handler)|].
exact(QAz.YDm YF 3 _ _ YI6 caught h Cz H).
+exists pc,u,z,exn;auto.
Qed.
End Qa61.
Module QJ2.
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
Import QyQ.
Open Scope N_scope.
Import Qea QZ QN QT QU Qab.
Import FrameIterationWork Qer.
Import Qvv Qc2 Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QJt QI7.
Import Qhj Qd3 QiA Qjb.
Definition YayK ev rec tail:=YWv tail(Ye3 ev rec).
Theorem YayL {F} (s t:state 64 F)ev rec empty err reg spill spent ret tail:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->Yj s ev 64=panSem.Word reg ->Yj s ev 192=panSem.Word spill ->Yj s ev 184=panSem.Word spent -> (forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) ->spill_chain s ev rec((ev,rec)::tail) ->YayK ev rec tail ->Ygn s ev rec=1 ->evaluate(Ynl,s)=(Some(panSem.Return ret),t) ->exists m,YeY t m/\m<YgY s((ev,rec)::tail).
Proof.
intros C Ev Rec Empty Sep Room Err R S P Dom Ch Layout On Run.
pose proof(Ye1 s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye1 s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(YayB s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YMp s t ev rec ret C Ev Rec Run)as(Et&Ct&Off).
apply(YayD s t ev rec tail Et Ct Ch).
- intros i In;unfold Yj;apply Safe;split.
+intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !YwE in Eq by lia;lia.
+intros Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !YwE in Eq by lia;lia.
- intros f I;destruct(Layout f I)as[A B];split;intros j J;apply Safe;[exact(A j J)|exact(B j J)].
- rewrite(Yay5 s ev _ _ R S);exact(Yaxu s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run).
- exact On.
- exact Off.
Qed.
End QJ2.
