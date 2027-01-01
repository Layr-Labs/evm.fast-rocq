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
Module Qcf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qam QN QT QJ Qaf ProtectedGlobal QcI QgI QzB Qa4 QbI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition frame_offset(e:exp 64):option(word 64):=match e with|Op Add[Var Global k;Const n]=>if bool_decide(k=strlit "ev")then Some n else None|_=>None end.
Definition scalar_store(e:exp 64):bool:=match e with Const _|Op _ _=>true|_=>false end.
Definition YwN offsets a e:=match frame_offset a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets&&scalar_store e|None=>false end.
Fixpoint frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with|Store a e=>YwN offsets a e|Seq a b|If _ a b=>frame_writes allow offsets a&&frame_writes allow offsets b|Dec _ _ _ b=>frame_writes allow offsets b|Call(Some(None,None))f _=>allow f|Assign Global k _=>bool_decide(k<>strlit "ev") |Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YaxW allow offsets p:frame_writes allow offsets p=true ->globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
Qed.
Lemma YB8 {F} offsets a e(s:state 64 F)ev dst v:YwN offsets a e=true ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s a=Some(ValWord dst) ->eval s e=Some v ->exists i w,List.In i offsets/\dst=(ev+n2w i)%w/\v=ValWord w.
Proof.
unfold YwN;destruct(frame_offset a)as[off|]eqn:Addr;[|discriminate].
intros Q G A V;apply Bool.andb_true_iff in Q as[Offset Sc];apply existsb_exists in Offset as(i&In&Same).
apply bool_decide_spec in Same;subst off;exists i.
assert(Shape:a=YfP(strlit "ev")i).
{ unfold frame_offset in Addr.
repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;reflexivity. }
rewrite Shape,(YdQ _ _ _ _ G)in A;injection A as<-.
destruct e;cbn[scalar_store]in Sc;try discriminate Sc.
- cbn[eval]in V;injection V as<-;eauto.
- destruct(Yyk _ _ _ _ V)as(w& ->);eauto.
Qed.
Definition YaxX allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,allow f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->frame_writes allow offsets b=true.
Lemma YaxY {F} root(start:state 64 F)ev allow offsets:code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) -> @global_env(strlit "ev")F allow ->YaxX allow offsets ->frame_writes allow offsets root=true ->forall p s,reached root start p s ->frame_writes allow offsets p=true/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YN _ _ Code _ _ Path)as C.
destruct H;cbn[frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(YaxW _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- destruct dst;discriminate P.
Qed.
Theorem YDT {F} root(start:state 64 F)ev allow offsets addr:code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) -> @global_env(strlit "ev")F allow ->YaxX allow offsets ->frame_writes allow offsets root=true -> (forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->YfJ root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(YaxY _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(YB8 _ _ _ _ _ _ _ Ok Es A V)as(i&w&H& -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(YaxY _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.
Definition YaxZ:=List.map strlit["scratch_release";"frame_mem_release";"pc_add"].
Definition Ydz(names:list mlstring) (key:mlstring):=existsb(fun x=>bool_decide(x=key))names.
Definition Yaxa allow offsets key:=match FLOOKUP Yi key with|Some(_,(body,_))=>frame_writes allow offsets body|None=>false end.
Example Yaxb:forallb(Yaxa(Ydz YaxZ) [0])YaxZ=true/\ forallb(preserves_key(strlit "ev")4)YaxZ=true/\ frame_writes(Ydz YaxZ) [0]Yj3=true.
Proof. vm_compute;auto. Qed.
Lemma Ync names f:Ydz names f=true ->List.In f names.
Proof. intro Q;apply existsb_exists in Q as(x&H&Eq);apply bool_decide_spec in Eq;subst;exact H. Qed.
Lemma Yx9 names offsets:forallb(Yaxa(Ydz names)offsets)names=true ->YaxX(Ydz names)offsets.
Proof.
intros Q f vs b ls rt H L;apply Ync in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold Yaxa in Q;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact Q|discriminate L].
Qed.
Lemma YA1 {F} names depth:forallb(preserves_key(strlit "ev")depth)names=true ->@global_env(strlit "ev")F(Ydz names).
Proof.
intros Q f H;apply Ync in H;apply forallb_forall with(x:=f)in Q;[|exact H].
exact(YbM _ _ _ Q).
Qed.
Import Qxi Qbc QU QAw QZ Qao Qay.
Definition Yaxc:list N:=[0;64;184].
Definition Yaxd:=List.map strlit["charge_gas";"pc_add"].
Example jump_slot_certificate:forallb(Yaxa(Ydz Yaxd)Yaxc)Yaxd=true/\ forallb(preserves_key(strlit "ev")4)Yaxd=true/\ frame_writes(Ydz Yaxd)Yaxc(Yh guestFn_op_jumpdest)=true/\ forallb(preserves_key(strlit "cur_cont")4)Yaxd=true/\ globals_check(strlit "cur_cont") (Ydz Yaxd) (Yh guestFn_op_jumpdest)=true.
Proof. vm_compute;auto. Qed.
Theorem Yaxe {F} (s t:state 64 F)ev before rv k:code s=Yi ->Ya s(strlit "op") (n2w 91) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")64)=Some(ValWord before) ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YA dispatcher s=Some k ->exists after,Yl t ev 64=panSem.Word after/\w2n after+1=w2n before/\k<=217/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\ (forall addr,(forall i,List.In i Yaxc ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
Proof.
intros C Op Ev Balance Run Work.
destruct(YaT0 _ _ _ _ _ _ C Op Ev Balance Run Work)as(after&New&Used&Cap).
destruct(Yl2 _ _ _ YaSx s Op)as(_&Path&_).
rewrite Path in Run;destruct(YaSz _ _ _ _ _ C YaSy Run)as(out&z&Body&Mem&Gl).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct jump_slot_certificate as(Calls&G&Check&Keys&Cont).
pose proof(@YA1 F _ _ G)as Env.
assert(Gc:@global_env(strlit "cur_cont")F(Ydz Yaxd)).
{ intros f H;apply Ync in H;apply forallb_forall with(x:=f)in Keys;[|exact H].
exact(YbM _ _ _ Keys). }
exists after;split;[exact New|split;[exact Used|split;[lia|]]];rewrite Gl;split.
- rewrite(globals_check_sound _ _ Env _(YaxW _ _ _ Check)en z _ C Body);exact Ev.
- split;[exact(globals_check_sound _ _ Gc _ Cont en z _ C Body)|intros addr Sep;rewrite Mem].
assert(L:=YDT(Yh guestFn_op_jumpdest)en ev _ _ addr C Ev Env(Yx9 _ _ Calls)Check Sep).
exact(Yh0(Yh guestFn_op_jumpdest)en addr C L(_,_) (reached_root _ _)eq_refl _ _ Body).
Qed.
End Qcf.
Module QB9.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT QAw Qww QeG FrameIterationWork QbS Qab Qa7.
Open Scope N_scope.
Import extra.
Import panLang.
Import panProps.
Import QbC QbM QcO Qcm Qao Qay Qam Qa3 QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yaxf {F} (s:state 64 F):=eval s(Ybc(strlit "ev")104)=Some(ValWord(n2w 0)).
Lemma Yaxg {F} (s t:state 64 F)k:Yaxf s ->evaluate(Yex,s)=(None,t) ->source_work YA Yex s=Some k ->t=set_var(strlit "done")(ValWord(n2w 1))s/\ (k=9 \/k=16).
Proof.
intros Halt E W;destruct(Yahr _ _ _ _ _ E W)as[(-> & ->)|(j&Next&J& ->)].
- split;[reflexivity|left;reflexivity].
- rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next.
rewrite YaO in J;cbn[work_layer]in J.
lazymatch type of Next with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 1)))by(change(eval s(Cmp asm.Equal(Ybc(strlit "ev")104)(Const(n2w 0)))=Some(ValWord(n2w 1)));unfold Yaxf in Halt;cbn[eval]in*;rewrite Halt;reflexivity);rewrite Off in Next,J end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Next,J.
destruct(Yc5 _ _ _ _ Next)as(v& [= <-] & ->).
split;[reflexivity|right;injection J as<-;reflexivity].
Qed.
Lemma Yaxh {F} (s t:state 64 F)k:Yaxf s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->YbS s t k.
Proof.
intros Stop E W;destruct(Yahs _ _ _ _ _ _ _ E W)as(v&u&n& [= <-] &Body&N& -> &K).
destruct(YMn _ _ _ _ _ Body N)as(mid&j&h&Sel&J&Fin&H& ->).
destruct(Yaxg(YaZ s)mid j Stop Sel J)as(-> &Cases).
exists(set_var(strlit "done")(ValWord(n2w 1))(YaZ s)),u,h.
split;[exact Sel|split;[apply Qbg.YaS|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
Definition Yaxi {F} (s:state 64 F):=Yaxf s \/YVK s.
Fixpoint Yaxj es:=match es with| []=>0|e::tl=>(match e with opcode_returned b _=>if bool_decide(b=n2w 0)then Yaow e else 0|_=>0 end)+Yaxj tl end.
End QB9.
Module Qiu.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QQ QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem QSF.
Import words.
Import Qa3 FrameIterationWork Qww QAw QJ QaP Qf0.
Import QB9.
Definition executing {F} (s:state 64 F):=if classical_dec(Yaxi s)then false else true.
Definition Yaxk {F} (s:state 64 F)gas depth:=exists root rec stack live,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\pending_refunds s root rec stack/\ YaxD s live/\gas=live+YaxR stack/\depth=N.of_nat(List.length stack).
Definition Ym1 {F} (s:state 64 F):=exists w,eval s Yap=Some(ValWord w) /\ w<>n2w 0.
Definition Yaxl g d(exec:bool):=1+4*g+2*d+(if exec then 1 else 0).
Definition row_inv {F} root(start s:state 64 F)j:=reached root start Yce s/\ mapped s/\ ((~Ym1 s/\ j=0) \/exists g d,Yaxk s g d/\ j=Yaxl g d(executing s)).
End Qiu.
Module QF3.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import QN QT Qcf QAw Qww QeG FrameIterationWork Qab Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yaxm(ev addr:word 64):=forall i,List.In i Yaxc ->addr<>(ev+n2w i)%w.
End QF3.
Module Qm2.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import Qab QaZ.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Definition epilogue_call:prog 64:=Call(Some(None,None))(strlit "frame_epilogue") [].
Import Qlx ProtectedGlobal Qww QJ.
Lemma YO6 {F} (s t:state 64 F):evaluate(YoO,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Ya5 _ _ _ _ E)as(x&A&More);destruct(Ya5 _ _ _ _ More)as(y&B&D).
assert(Assign:forall k n e(st u:state 64 F),evaluate(Assign k n e,st)=(None,u) ->memory u=memory st).
{ intros k n e st u;rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];try discriminate.
intros[= <-];destruct k;reflexivity. }
rewrite(Assign _ _ _ _ _ D),(Assign _ _ _ _ _ B);exact(Assign _ _ _ _ _ A).
Qed.
End Qm2.
Module Qb7.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7 Qum QbM.
Import Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qa8.
Import ProtectedGlobal.
Import Qa5C QJ QeG.
Local Opaque Yaq4 Yda Yi.
Import Qa3 FrameIterationWork QeG.
Lemma Yfo {F} (s:state 64 F):Yam Yap s=true ->exists w,eval s Yap=Some(ValWord w) /\ w<>n2w 0/\ clock s<>0.
Proof.
unfold Yam;destruct(eval s Yap)as[[[w]| | ]|]eqn:Guard;try discriminate.
intros Both;apply Bool.andb_true_iff in Both as(Test&Time);exists w;split;[reflexivity|].
apply Bool.negb_true_iff in Test,Time;apply N.eqb_neq in Time;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact Time].
Qed.
Definition Ydf {F} (s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))s.
Lemma Yaxn {F} (s:state 64 F):reached(Yh guestFn_run_frames)s Yce(Ydf s).
Proof.
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply dec_run;reflexivity].
Qed.
End Qb7.
Module Qa5w.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc Qao Qay QbM QT Qap.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qa52 QaM.
Import Qa5v Qa5t QeG FrameIterationWork QaF QbS Qam Qa3 Qab Qa5m Qa5n Qa57 Qa5A.
Definition Yaxo {F} (s:state 64 F)e fee:Prop:=match e with|opcode_returned b j=>if Yaoy b then exists pc z rv f paid next inner before after amount,let at_call:=Ybp(YaZ s)pc in let entry:=Ya2 at_call(w2w b)in eval s(Ybc(strlit "ev")0)=Some pc/\eval at_call Yar=Some(ValWord(w2w b)) /\ evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\source_work YA dispatcher entry=Some j/\ (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\fee=w2n amount/\ Yaod(Yh f) (set_locals FEMPTY(dec_clock entry))paid next inner before after amount/\ (YaxV(after_access(Yh f))next ->YaxF f next inner before after amount)else fee=0|_=>fee=0 end.
Inductive reservation_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:= |reservation_end s:reservation_trace s s[] [] |reservation_next s u t e es fee fees:Yaxo(dec_clock s)e fee ->evaluate(YR,dec_clock s)=(None,u) ->reservation_trace u t es fees ->reservation_trace s t(e::es) (fee::fees).
End Qa5w.
Module Qa5x.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import Qww Qa5w FrameIterationWork QeG Qa3 Qa57 QaP QJ QZ QT Qa5n Qa5m.
Open Scope N_scope.
Definition root_credit {F} (s:state 64 F)root n:=exists r b,Yl s root 64=panSem.Word r/\Yl s root 72=panSem.Word b/\n=w2n r+w2n b.
End Qa5x.
Module Qs3.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU Qap Qar Qww Qg5 QZ Qa4 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yaxp {F} (s t:state 64 F)parent prev msg len reg bank ret:mapped s ->YZ s ->w2n msg+176<=scratchStart ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word reg ->Yl s msg 48=panSem.Word bank ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yl t rec 16=panSem.Word(n2w 0) /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ w2n rec+104<=w2n child/\w2n child+280<=dimword 64/\ Yl t child 64=panSem.Word reg/\Yl t child 72=panSem.Word bank/\YaxD t(w2n reg+w2n bank).
Proof.
intros Map(hp&fp&sp& (Hp&Fp&Sp) &Lo&Cap&Floor&Order&_)Range Ev Cur K Msg Len Fit G B Run.
destruct(Y5o _ _ _ _ _ _ _(proj1 Map)Ev Cur K Msg Run)as(child&rec&Ret&Active&Current&P&V&Kind&Payload).
destruct(YVJ s t parent(n2w 0)msg fp sp len reg bank ret Map Ev(ex_intro _ prev Cur)K Msg Fp Sp Order ltac:(left;lia)ltac:(pose proof(w2n_lt fp);lia)Len Fit G B Run)as(p&_&Result&_&Gap&_&Reg&Bank&r&Rc&Pos).
rewrite Ret in Result;injection Result as<-;rewrite Current in Rc;injection Rc as<-.
exists child,rec;split;[exact Ret|split;[exact Current|split;[exact Kind|split;[exact Active|split;[exact Pos|split;[pose proof(w2n_lt sp);lia|split;[exact Reg|split;[exact Bank|]]]]]]]].
exists child,rec,reg,bank,0;repeat first[assumption|split|lia];apply saved_root;try lia;try exact Kind;pose proof(w2n_lt sp);lia.
Qed.
End Qs3.
Module QcA.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM Qbl QJ Qaj.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem YfS {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\Yx t=Yx u.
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
End QcA.
Module QgE.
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
Import QaM QJ Qda Qak QaH QN QT Qww.
Open Scope N_scope.
Definition open_mark:=YfK "child".
Definition root_open:=DecCall(strlit "child")One(strlit "frame_open") [loc "msg";Const(n2w 0)] (Seq Skip(Seq preparation prepared)).
Example Yaxq:prefix_target open_mark[strlit "msg"]Ycq=Some root_open.
Proof. reflexivity. Qed.
Local Opaque Ycq preparation prepared Yi evaluate.
Local Lemma root_lookup tab(msg:word 64)pc ls sh:FLOOKUP tab(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)) ->lookup_code tab(strlit "frame_open") [ValWord msg;ValWord(n2w 0)]=Some(pc,(ls,sh)) ->pc=Yh guestFn_frame_open/\FLOOKUP ls(strlit "msg")=Some(ValWord msg) /\FLOOKUP ls(strlit "kind")=Some(ValWord(n2w 0)).
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
End QgE.
Module QzO.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF.
Import words.
Import Qa3 FrameIterationWork Qww QAw QJ QaP Qf0.
Import Qcf Qxi Qbc QbI QaF QbS QU Qa7 QeG Qab.
Local Opaque Yi evaluate dispatcher.
Definition Yaxr:list N:=[0;104].
Definition Yaxs:=List.map strlit["pc_add"].
Definition Yaxt(ev addr:word 64):=forall i,List.In i Yaxr ->addr<>(ev+n2w i)%w.
Lemma Yaxu {F} (s t:state 64 F)j ev:panSem.code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ytx(dec_clock s)t(opcode_returned(n2w 0)j) ->globals t=globals s/\forall addr,Yaxt ev addr ->memory t addr=memory s addr.
Proof.
intros C Ev(pc&z&rv&_&_&Work&Run&End).
set(en:=Ya2(Ybp(YaZ(dec_clock s))pc)(w2w(n2w 0:word 8)))in Work,Run.
assert(Op:Ya en(strlit "op")(n2w 0))by reflexivity.
pose proof(YaT3 en z ev rv j C Op Ev Run Work)as(Globals&_).
pose proof(f_equal(@globals 64 F)End)as G;change(globals t=globals z)in G.
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
split;[exact(eq_trans G Globals)|].
destruct(Yl2 _ _ _ stop_route en Op)as(_&Path&_).
rewrite Path in Run;destruct(YaSz _ _ en z rv C YaT2 Run)as(v&u&Body&Mem&_).
intros addr Sep;rewrite M,Mem.
set(entry:=set_locals FEMPTY(dec_clock en))in Body.
assert(Calls:List.forallb(Yaxa(Ydz Yaxs)Yaxr)Yaxs=true)by reflexivity.
assert(Check:frame_writes(Ydz Yaxs)Yaxr(Yh guestFn_op_stop)=true)by reflexivity.
assert(Glob:List.forallb(Qa4.preserves_key(strlit "ev")2)Yaxs=true)by(vm_compute;reflexivity).
pose proof(@YA1 F Yaxs 2 Glob)as Env.
pose proof(YDT(Yh guestFn_op_stop)entry ev _ _ addr C Ev Env(Yx9 _ _ Calls)Check Sep)as Safe.
exact(Yh0(Yh guestFn_op_stop)entry addr C Safe(_,_) (reached_root _ _)eq_refl _ _ Body).
Qed.
End QzO.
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
Import QAw.
Open Scope N_scope.
Definition Yaxv(ev addr:word 64):=w2n addr<w2n ev \/w2n ev+280<=w2n addr.
Lemma YxH(p:word 64)i:w2n p+i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia;apply N.mod_small;exact H. Qed.
Lemma YWr ev addr i:Yaxv ev addr ->w2n ev+280<=dimword 64 ->i<280 ->addr<>(ev+n2w i)%w.
Proof. intros Sep End I ->;unfold Yaxv in Sep;rewrite YxH in Sep by lia;lia. Qed.
End Qea.
Module QLF.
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
Import QAw.
Open Scope N_scope.
Import Qxi QCv Qam QN QT QU QbS QaF FrameIterationWork QeG Qab Qbc.
Local Opaque Yi evaluate.
Lemma Yaxw {F} (s t:state 64 F)ev ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Ev E;destruct(classical_dec(memaddrs s(ev+n2w 64)%w))as[Dom|Bad];[exact Dom|].
assert(G:eval s(Ybc(strlit "ev")64)=None).
{ unfold Ybc;cbn[eval];rewrite(YdQ s _ _ _ Ev);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn_charge_gas body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;match type of E with context[eval s ?x]=>change x with(Ybc(strlit "ev")64)in E end;rewrite G in E;discriminate.
Qed.
Theorem Yaxx {F} (s t:state 64 F)ev j:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ytx(dec_clock s)t(opcode_returned(n2w 91)j) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros Code Ev(pc&z&rv&_&_&Work&Run&End).
set(en:=Ya2(Ybp(YaZ(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yl2 _ _ _ YaSx en Op)as(_&Route&_);rewrite Route in Run.
destruct(YaSz _ _ en z rv Code YaSy Run)as(r&u&Body&_).
unfold Yh in Body;cbn[guestFn_op_jumpdest body]in Body.
destruct(YaSq _ _ _ _ _ _(set_locals FEMPTY(dec_clock en))_ _ Code(proj1 YaSs)Body)as(v&mid&Debit&_).
exact(Yaxw _ mid ev v(Ev:FLOOKUP(globals(set_locals(YaSr "amount") (dec_clock(set_locals FEMPTY(dec_clock en)))))(strlit "ev")=Some(ValWord ev))Debit).
Qed.
End QLF.
Module Qa2.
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
Import QAw.
Open Scope N_scope.
Import QZ Qc8.
Definition Ybw {F} (s:state 64 F) (p:word 64)off:=match Yl s p off with panSem.Word w=>w2n w end.
Definition YgL {F} (s:state 64 F)ev rec:=if((Ybw s rec 32=? 0) &&negb(Ybw s ev 104=? 0))%bool then 1 else 0.
Definition YJa {F} (s:state 64 F) (f:word 64*word 64):=Ybw s(fst f)64+Ybw s(fst f)192+1+YgL s(fst f) (snd f).
Definition Yhk {F} (s:state 64 F)fs:=fold_right(fun f n=>YJa s f+n)0 fs.
Inductive spill_chain {F} (s:state 64 F):word 64->word 64->list(word 64*word 64)->Prop:= |spill_root ev rec:Yl s rec 16=panSem.Word(n2w 0) ->spill_chain s ev rec[(ev,rec)] |spill_child ev rec parent prev kind msg tail:kind<>n2w 0 ->Yju s rec parent prev kind msg ->spill_chain s parent prev tail ->spill_chain s ev rec((ev,rec)::tail).
Definition Yfx {F} (s:state 64 F)n:=exists ev rec chain,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ spill_chain s ev rec chain/\ n=Yhk s chain.
Lemma YmQ {F} (s:state 64 F)ev rec xs:spill_chain s ev rec xs ->forall ys,spill_chain s ev rec ys ->xs=ys.
Proof.
intro A;induction A;intros ys B;inversion B;subst;unfold Yju in*;try congruence.
all:repeat match goal with H:_/\ _|- _=>destruct H end;try congruence.
f_equal;eapply IHA;repeat match goal with H:memory s _=_,K:memory s _=_|- _=>rewrite H in K;injection K as<- end.
match goal with H:spill_chain s ?p ?v ?tail|- spill_chain s ?p2 ?v2 ?tail=>replace p2 with p by congruence;replace v2 with v by congruence;exact H end.
Qed.
Lemma YHY {F} (s:state 64 F)x y:Yfx s x ->Yfx s y ->x=y.
Proof.
intros(a&b&fs&A&B&C& ->) (p&q&gs&P&Q&D& ->).
rewrite A in P;injection P as<-;rewrite B in Q;injection Q as<-;rewrite(YmQ s _ _ fs C gs D);reflexivity.
Qed.
Lemma Yaxy {F} (s:state 64 F)n:Yfx s n ->0<n.
Proof.
intros(ev&rec&fs&_&_&H& ->);inversion H;subst;cbn[Yhk List.fold_right];unfold YJa;lia.
Qed.
End Qa2.
Module QjK.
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
Import QAw.
Open Scope N_scope.
Import Qa2 Qc8 QZ.
Definition Yaxz:list N:=[0;8;16;32;40].
Definition Yay0:list N:=[64;104;192].
Definition Yay1(p:word 64) (offsets:list N) (P:word 64->Prop):=forall i,List.In i offsets ->P(p+n2w i)%w.
Definition Yay2(f:word 64*word 64) (P:word 64->Prop):=Yay1(fst f)Yay0 P/\ Yay1(snd f)Yaxz P.
Definition YYy fs P:=forall f,List.In f fs ->Yay2 f P.
Lemma Yay3 {F} (s t:state 64 F)f P:Yay2 f P -> (forall a,P a ->memory t a=memory s a) ->YJa t f=YJa s f.
Proof.
intros[E C]Safe;unfold YJa,YgL,Ybw,Yl.
repeat rewrite Safe by(first[apply E|apply C];cbv[Yay0 Yaxz List.In];tauto);reflexivity.
Qed.
Lemma Y83 {F} (s t:state 64 F)fs P:YYy fs P -> (forall a,P a ->memory t a=memory s a) ->Yhk t fs=Yhk s fs.
Proof.
induction fs as[|f fs IH];intros Cells Safe;[reflexivity|].
change(YJa t f+Yhk t fs=YJa s f+Yhk s fs).
rewrite(Yay3 s t f P(Cells f(or_introl eq_refl))Safe);f_equal.
apply IH;[intros p I;exact(Cells p(or_intror I))|exact Safe].
Qed.
Lemma Yay4 {F} (s t:state 64 F)ev rec fs P:spill_chain s ev rec fs -> (forall f,List.In f fs ->Yay1(snd f)Yaxz P) -> (forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold Yl in*;rewrite Safe;[assumption|exact(Fields(ev,rec)(or_introl eq_refl)16 ltac:(cbv[Yaxz List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f(or_intror I))|exact Safe]].
unfold Yju,Yl in*;specialize(Fields(ev,rec) (or_introl eq_refl));cbn[snd]in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite(proj1 WORD_ADD_0)in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv[Yaxz List.In];tauto);assumption.
Qed.
End QjK.
Module QGB.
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
Import QzO Qcf QAw.
Open Scope N_scope.
Import Qea QZ QN QT QU QbS QaF Qab.
Import QLF QzO FrameIterationWork QeG QJ.
Import Qww Qc9.
Definition Yay5 {F} (s t:state 64 F) (ev:word 64):=FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\ FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\ (forall addr,Yaxv ev addr ->memory t addr=memory s addr).
Theorem Yay6 {F} (s t:state 64 F)ev k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->Ytx(dec_clock s)t(opcode_returned(n2w 0)k) ->Yay5 s t ev.
Proof.
intros C Ev Room E;destruct(Yaxu s t k ev C Ev E)as(G&Safe).
split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|]].
intros addr Out;apply Safe;intros i[<-|[<-|[]]];apply YWr;try assumption;reflexivity.
Qed.
Theorem Yay7 {F} (s t:state 64 F)ev k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n ev+280<=dimword 64 ->Ytx(dec_clock s)t(opcode_returned(n2w 91)k) ->Yay5 s t ev.
Proof.
intros C Ev Room E;pose proof(Yaxx s t ev k C Ev E)as Dom.
destruct E as(pc&z&rv&_&_&Work&Run&End).
set(en:=Ya2(Ybp(YaZ(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yl s ev 64)as[reg]eqn:R.
destruct(Yaxe en z ev reg rv k C Op Ev(Yfl en ev 64 reg Ev Dom R)Run Work)as(after&New&Debit&Cap&Active&Pointer&Writes).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
pose proof(f_equal(@globals 64 F)End)as G;change(globals t=globals z)in G.
split;[rewrite G,Active,Ev;reflexivity|split;[rewrite G;exact Pointer|]].
intros addr Out;rewrite M;apply Writes;intros i[<-|[<-|[<-|[]]]];apply YWr;try assumption;reflexivity.
Qed.
End QGB.
Module QGC.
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
Import QF3 Qcf QAw.
Open Scope N_scope.
Import Qea QZ QN QT QU QbS QaF Qab.
Import QLF FrameIterationWork QeG QJ.
Import Qww Qc9 Qa7 Qa2 QjK QGB.
Definition Yay8(ev rec:word 64)tail:=Yay1 rec Yaxz(Yaxv ev) /\ YYy tail(Yaxv ev).
Lemma Yay9 {F} (s t:state 64 F)ev rec tail:spill_chain s ev rec((ev,rec)::tail) ->Yay8 ev rec tail ->Yay5 s t ev ->spill_chain t ev rec((ev,rec)::tail) /\Yhk t tail=Yhk s tail.
Proof.
intros Chain[Head Rest] (_&_&Safe);split.
- apply(Yay4 s t ev rec _(Yaxv ev)Chain);[|exact Safe].
intros f[<-|I];[exact Head|exact(proj2(Rest f I))].
- exact(Y83 s t tail _ Rest Safe).
Qed.
Lemma YayA ev i:(i=104 \/i=192) ->Yaxm ev(ev+n2w i)%w.
Proof.
intros D;destruct D as[->| ->];intros j[<-|[<-|[<-|[]]]]Eq;lazymatch type of Eq with(ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(YdI ev a b ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate end.
Qed.
Theorem YayB {F} (s t:state 64 F)ev rec tail k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->spill_chain s ev rec((ev,rec)::tail) ->Yay8 ev rec tail ->Ytx(dec_clock s)t(opcode_returned(n2w 91)k) ->exists n,Yfx t n/\ n+1=Yhk s((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Step;pose proof(Yaxx s t ev k C Ev Step)as Dom.
pose proof(Yay7 s t ev k C Ev Room Step)as Eff.
destruct(Yay9 s t ev rec tail Chain Sep Eff)as(Next&Equal).
destruct Eff as(G&K&Safe).
destruct Step as(pc&z&rv&_&_&Work&Run&End).
set(en:=Ya2(Ybp(YaZ(dec_clock s))pc) (w2w(n2w 91:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 91))by reflexivity.
destruct(Yl s ev 64)as[reg]eqn:R.
destruct(Yaxe en z ev reg rv k C Op Ev(Yfl en ev 64 reg Ev Dom R)Run Work)as(after&New&Debit&Cap&Active&Pointer&Writes).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
exists(Yhk t((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite G,K;auto.
- change(YJa t(ev,rec)+Yhk t tail+1=YJa s(ev,rec)+Yhk s tail).
rewrite Equal;unfold YJa,YgL,Ybw;cbn[fst snd];unfold Yl in*.
rewrite(Safe _(proj1 Sep 32 ltac:(cbv[Yaxz List.In];tauto))).
rewrite M,New,R.
rewrite(Writes _(YayA ev 192(or_intror eq_refl))),(Writes _(YayA ev 104(or_introl eq_refl))).
change(memory en)with(memory s);lia.
Qed.
End QGC.
Module QKq.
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
Import QAw.
Open Scope N_scope.
Import QT QU QbS QaF FrameIterationWork QeG Qab Qbc.
Import extra.
Import QeG Qbc.
Definition YayC(op:word 8):=match Ygr(w2w op)dispatcher with|Some(_,Some(Raise _ _))=>true|_=>false end.
Lemma YayD {F} (s t:state 64 F)op rv:Ya s(strlit "op")(w2w op) ->YayC op=true ->evaluate(dispatcher,s)<>(Some(panSem.Return rv),t).
Proof.
intros Op;unfold YayC;destruct(Ygr(w2w op)dispatcher)as[[n[leaf|]]|]eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(Yl2 _ _ _ R s Op)as(_&Route&_);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_&&_)%bool;discriminate.
Qed.
Theorem YayE {F} (s t:state 64 F)op j:Ytx s t(opcode_returned op j) ->YayC op=false.
Proof.
intros(pc&z&rv&_&_&_&Run&_);destruct(YayC op)eqn:B;[|reflexivity].
exfalso;refine(YayD(Ya2(Ybp(YaZ s)pc)(w2w op))z op rv _ B Run).
unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QKq.
Module QK8.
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
Import QzO QAw.
Open Scope N_scope.
Import Qxi QZ QN QT QU QbS QaF Qab.
Import QzO FrameIterationWork QeG QJ.
Import Qww Qa7 Qa2 QGB QGC.
Lemma YayF {F} (s t:state 64 F)ev j:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ytx(dec_clock s)t(opcode_returned(n2w 0)j) ->Ybw t ev 104=0.
Proof.
intros C Ev(pc&z&rv&_&_&Work&Run&End).
set(en:=Ya2(Ybp(YaZ(dec_clock s))pc)(w2w(n2w 0:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 0))by reflexivity.
destruct(YaT3 en z ev rv j C Op Ev Run Work)as(_&Zero&_).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
unfold Ybw,Yl;rewrite M,Zero;reflexivity.
Qed.
Lemma YayG ev i:(i=64 \/i=192) ->Yaxt ev(ev+n2w i)%w.
Proof.
intros D;destruct D as[->| ->];intros j[<-|[<-|[]]]Eq;lazymatch type of Eq with(ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(YdI ev a b ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate end.
Qed.
Theorem YayH {F} (s t:state 64 F)ev rec tail k:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->spill_chain s ev rec((ev,rec)::tail) ->Yay8 ev rec tail ->YgL s ev rec=1 ->Ytx(dec_clock s)t(opcode_returned(n2w 0)k) ->exists n,Yfx t n/\ n+1=Yhk s((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Ready Step;pose proof(Yay6 s t ev k C Ev Room Step)as Eff.
destruct(Yay9 s t ev rec tail Chain Sep Eff)as(Next&Equal).
destruct(Yaxu s t k ev C Ev Step)as(Glob&Keep).
pose proof(YayF s t ev k C Ev Step)as Halt.
assert(Off:YgL t ev rec=0)by(unfold YgL;rewrite Halt;destruct(_=?_);reflexivity).
exists(Yhk t((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite Glob;auto.
- change(YJa t(ev,rec)+Yhk t tail+1=YJa s(ev,rec)+Yhk s tail).
rewrite Equal;unfold YJa;cbn[fst snd];rewrite Ready,Off;unfold Ybw,Yl.
rewrite(Keep _(YayG ev 64(or_introl eq_refl))),(Keep _(YayG ev 192(or_intror eq_refl)));lia.
Qed.
End QK8.
Module QgB.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QQ QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem QSF.
Import words.
Import Qa3 FrameIterationWork Qww QAw QJ QaP Qf0.
Import Qiu Qa2.
Definition Y0Q {F} root(start:state 64 F):=forall s t n,reached root start Yce s ->mapped s ->Ym1 s ->clock s<>0 ->Yfx s n ->evaluate(YR,dec_clock s)=(None,t) ->Ym1 t ->exists m,Yfx t m/\ m<n.
Definition YayI {F} root(start s:state 64 F)j:=reached root start Yce s/\ mapped s/\ ((~Ym1 s/\ j=0) \/Yfx s j).
End QgB.
Module Qge.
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
Import QAw.
Open Scope N_scope.
Import QZ Qa2 Qqe Qam QT.
Definition spendable {F} (s:state 64 F)ev:=Ybw s ev 64+Ybw s ev 192.
Lemma YayJ(a b:word 64):w2n(a+b)%w<=w2n a+w2n b.
Proof. unfold word_add;rewrite w2n_n2w;apply N.mod_le;discriminate. Qed.
Lemma YayK {F} (s t:state 64 F)ev reg spill ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")64)=Some(ValWord reg) ->eval s(Ybc(strlit "ev")192)=Some(ValWord spill) ->evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->spendable t ev<=w2n reg+w2n spill.
Proof.
intros Ev G S E;destruct(Yahe s t ev reg spill ret Ev G S E)as(Sum&Zero&_).
unfold spendable,Ybw,Yl;rewrite Sum,Zero;change(w2n(reg+spill)%w+0<=w2n reg+w2n spill).
rewrite N.add_0_r;apply YayJ.
Qed.
End Qge.
Module QK5.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qam QaK QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qap Qc9 QZ Qjf Qaa QdS Qqe Qge.
Lemma YayL {F} (s t:state 64 F)ev spent left err ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->eval s(Ybc(strlit "ev")184)=Some(ValWord spent) ->eval s(Ybc(strlit "ev")64)=Some(ValWord left) ->evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->Yl t ev 192=Yl s ev 192.
Proof.
intros Ev Err Spent Left Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(Yc4 _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(YdQ s _ ev 184 Ev)as A.
destruct(YbT _ _ _ _ _ _ A(YaKz s _ _ _ _ Spent Left)Burn)as(_&Charged&OtherBurn).
destruct(Ybr _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbT _ _ _ _ _ _(YdQ u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybr _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
destruct(Ybr _ _ _ _ Flag)as(_&Gz).
change(memory z(ev+n2w 192)%w=memory s(ev+n2w 192)%w);rewrite Rest,Other,OtherBurn by frame_offsets;reflexivity.
Qed.
Lemma YayM {F} (s t:state 64 F)ev addr value ptr w:eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) ->(ev+n2w 192)%w<>ptr ->evaluate(Store addr value,s)=(None,t) ->Yl t ev 192=Yl s ev 192.
Proof. intros A V D E;exact(proj2(proj2(YbT _ _ _ _ _ _ A V E))_ D). Qed.
Lemma YayN {F} (s t:state 64 F)ev rec ret:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->(ev+n2w 192)%w<>(rec+n2w 32)%w ->evaluate(Yahi,s)=(Some(panSem.Return ret),t) ->Yl t ev 192=Yl s ev 192.
Proof.
intros C D E;destruct(Yc4 _ _ _ _ _ _ E)as(u&W&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as _<-|discriminate].
exact(YayM s u ev _(panLang.Const(n2w 1))_(n2w 1) (YdQ s _ rec 32 C)eq_refl D W).
Qed.
Theorem YayO {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(Yhb 64)=Some(ValWord left) ->eval s(Yhb 192)=Some(ValWord spill) ->Yl s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->Yl t ev 192=panSem.Word(n2w 0).
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &Look&Refill&Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yahe(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit&Clear&G&Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yl v ev 184=Yl s ev 184)in Same.
assert(Reg:Yahg v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/i=184 \/i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qap.YnG write eq_refl _ _ _ Store). }
destruct(Yahh v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(YdQ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots&Gz).
rewrite(YayN z t ev rec ret ltac:(rewrite Gz,G;exact Rec) (Apart 192 ltac:(auto))Body).
rewrite(YayM v z ev _(Var Local(strlit "err"))_ err(YdQ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)Store);exact Clear.
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch Yahi,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite Yahk in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv' &z&A&L&Halt&Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as<-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Yahf entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero&Charged&_&Gz).
+apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+exact Halt.
+lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite Yahk in Clean.
destruct(Yc4 _ _ _ _ _ _ Clean)as(x&Put&Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Yahh w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(YdQ _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx&Gx).
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&Put2&End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Yahh x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (YdQ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy&Gy).
rewrite(YayN y t ev rec ret ltac:(rewrite Gy,Gx,Gz,G;exact Rec) (Apart 192 ltac:(auto))End).
rewrite(YayM x y ev _(panLang.Const(n2w 0))_(n2w 0) (YdQ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)Put2).
rewrite(YayM w x ev _(Var Global(strlit "evm_empty"))_ empty(YdQ _ _ _ 120 Ew)Em ltac:(frame_offsets)Put).
change(Yl z ev 192=panSem.Word(n2w 0)).
rewrite(YayL entry z ev spent(left+spill)%w err rv' Eu eq_refl).
*exact Clear.
*apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
*apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
*exact Halt.
Qed.
Theorem YayP {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(Yhb 64)=Some(ValWord left) ->eval s(Yhb 192)=Some(ValWord spill) ->Yl s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->spendable t ev<=w2n left+w2n spill.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run.
pose proof(Yahm s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run)as Result.
pose proof(YayO s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run)as Clear.
unfold Yahl in Result;destruct(bool_decide _)in Result;destruct Result as[Reg _];unfold spendable,Qa2.Ybw;rewrite Reg,Clear.
- change(w2n(left+spill)%w+0<=w2n left+w2n spill);rewrite N.add_0_r;apply YayJ.
- change(0<=w2n left+w2n spill);lia.
Qed.
End QK5.
Module Qa5y.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qam QaK QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QZ Qa3C Qab QeM.
Local Opaque Yi.
Definition YayQ:=match Yh guestFn_charge_state_gas with|Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition YayR:=match YayQ with|Seq _(DecCall _ _ _ _(Seq(If _(Dec _ _ _ q)_)_))=>q|_=>panLang.Skip end.
Definition YayS {F} (s:state 64 F)ev reg bank debt:=Yl s ev 64=panSem.Word reg/\ Yl s ev 72=panSem.Word bank/\ Yl s ev 192=panSem.Word debt.
Lemma YayT {F} (s t:state 64 F)ev gl rem debt ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "gl")gl ->Ya s(strlit "rem")rem ->eval s(Yhb 192)=Some(ValWord debt) ->evaluate(YayR,s)=(Some(panSem.Return ret),t) ->YayS t ev(gl-rem)%w(n2w 0) (debt+rem)%w.
Proof.
intros G Gas Rem D Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Reset&More).
destruct(Yc4 _ _ _ _ _ _ More)as(v&Pay&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(z&Owe&End).
pose proof(YdQ s _ ev 72 G)as P.
assert(Z:eval s(Const(n2w 0))=Some(ValWord(n2w 0)))by reflexivity.
destruct(YbT _ _ _ _ _ _ P Z Reset)as(_&Zero&_).
destruct(Ybr _ _ _ _ Reset)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact G).
assert(Du:eval u(Yhb 192)=Some(ValWord debt))by(eapply YaL7;[exact G|exact P|exact D|exact Reset|frame_offsets|eauto]).
assert(X:eval u(Op Sub[Var Local(strlit "gl");Var Local(strlit "rem")])=Some(ValWord(gl-rem)%w))by(cbn[eval extra.OPT_MMAP];rewrite Lu,Gas,Rem;reflexivity).
pose proof(YdQ u _ ev 64 Eu)as Q.
destruct(YbT _ _ _ _ _ _ Q X Pay)as(_&Paid&Keep).
destruct(Ybr _ _ _ _ Pay)as(Lv&Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Dv:eval v(Yhb 192)=Some(ValWord debt))by(eapply YaL7;[exact Eu|exact Q|exact Du|exact Pay|frame_offsets|eauto]).
assert(V:eval v(Var Local(strlit "rem"))=Some(ValWord rem))by(cbn[eval];rewrite Lv,Lu;exact Rem).
pose proof(YaKz v _ _ _ _ Dv V)as Sum.
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 192 Ev)Sum Owe)as(_&Added&Keep').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold YayS,Yl;change(memory(empty_locals z))with(memory z).
split;[rewrite Keep' by frame_offsets;exact Paid|split;[rewrite Keep',Keep by frame_offsets;exact Zero|exact Added]].
Qed.
Lemma YayU {F} (s t:state 64 F)x y out:Ya s(strlit "a")x ->Ya s(strlit "b")y ->w2n x+w2n y<dimword 64 ->evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out=ValWord(x+y)%w.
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
apply Yvs in R;change(FLOOKUP(locals st)(strlit "s")=Some out)in R;rewrite S in R;congruence.
Qed.
Fixpoint always_leaves(p:prog 64):bool:=match p with|panLang.Return _|Raise _ _=>true|Seq _ b|Dec _ _ _ b=>always_leaves b|_=>false end.
Lemma YayV {F} p:always_leaves p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Q st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e)as[v|];[|discriminate];destruct(bool_decide _);[|discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as ->_;eapply IHp;eauto.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st))as[[r|]u];[discriminate|eapply IHp2;eauto].
- repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
- repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
Qed.
Lemma YayW {F} yes tail k a(s t:state 64 F)x y ret:Ya s k x ->Ya s a y ->always_leaves yes=true ->evaluate(Seq(If(Cmp NotLower(Var Local k) (Var Local a))yes panLang.Skip)tail,s)=(Some(panSem.Return ret),t) ->if w2n x<? w2n y then evaluate(tail,s)=(Some(panSem.Return ret),t)else evaluate(yes,s)=(Some(panSem.Return ret),t).
Proof.
intros X Y Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n x<? w2n y);cbn iota in E.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(evaluate(yes,s))as[[r|]u]eqn:B;[exact E|exfalso;exact(YayV _ Q _ _ B)].
Qed.
End Qa5y.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qax Qam QaK QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QZ Qc9 Qa3C Qab.
Local Opaque Yi.
Definition YayX:=match Yh guestFn_credit_state_gas_refund with|Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition local_word k:exp 64:=Var Local(strlit k).
Lemma YayY {F} (s t:state 64 F)ev reg bank spill amount part ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->Ya s(strlit "spilled")spill ->Ya s(strlit "from_gl")part ->eval s(Yhb 64)=Some(ValWord reg) ->eval s(Yhb 72)=Some(ValWord bank) ->evaluate(YayX,s)=(Some(panSem.Return ret),t) ->Yl t ev 64=panSem.Word(reg+part)%w/\ Yl t ev 192=panSem.Word(spill-part)%w/\ Yl t ev 72=panSem.Word(bank+(amount-part))%w/\ (forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 192)%w ->a<>(ev+n2w 72)%w ->memory t a=memory s a).
Proof.
intros G A S P R B Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Pay&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(v&Clear&Later).
destruct(Yc4 _ _ _ _ _ _ Later)as(z&Save&End).
assert(X:eval s(Op Add[Yhb 64;local_word "from_gl"])=Some(ValWord(reg+part)%w))by(apply YaKz;[exact R|exact P]).
pose proof(YdQ s _ ev 64 G)as Ptr.
destruct(YbT _ _ _ _ _ _ Ptr X Pay)as(_&Up&Keep).
destruct(Ybr _ _ _ _ Pay)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact G).
assert(Bu:eval u(Yhb 72)=Some(ValWord bank))by(eapply YaL7;[exact G|exact Ptr|exact B|exact Pay|frame_offsets|eauto]).
assert(Y:eval u(Op Sub[local_word "spilled";local_word "from_gl"])=Some(ValWord(spill-part)%w))by(cbn[local_word eval extra.OPT_MMAP];rewrite Lu,S,P;reflexivity).
pose proof(YdQ u _ ev 192 Eu)as Pu.
destruct(YbT _ _ _ _ _ _ Pu Y Clear)as(_&Down&Keep').
destruct(Ybr _ _ _ _ Clear)as(Lv&Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Bv:eval v(Yhb 72)=Some(ValWord bank))by(eapply YaL7;[exact Eu|exact Pu|exact Bu|exact Clear|frame_offsets|eauto]).
assert(Diff:eval v(Op Sub[local_word "amount";local_word "from_gl"])=Some(ValWord(amount-part)%w))by(cbn[local_word eval extra.OPT_MMAP];rewrite Lv,Lu,A,P;reflexivity).
pose proof(YaKz v _ _ _ _ Bv Diff)as Z.
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 72 Ev)Z Save)as(_&Added&Keep'').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
unfold Yl;change(memory(empty_locals z))with(memory z);split;[rewrite Keep'',Keep' by frame_offsets;exact Up|].
split;[rewrite Keep'' by frame_offsets;exact Down|split;[exact Added|]].
intros a D1 D2 D3;rewrite Keep'',Keep',Keep by assumption;reflexivity.
Qed.
Theorem YayZ {F} (s t:state 64 F)ev reg bank spill amount ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->Yl s ev 64=panSem.Word reg ->Yl s ev 72=panSem.Word bank ->Yl s ev 192=panSem.Word spill ->evaluate(Yh guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->let part:=YSh true amount spill in Yl t ev 64=panSem.Word(reg+part)%w/\ Yl t ev 192=panSem.Word(spill-part)%w/\ Yl t ev 72=panSem.Word(bank+(amount-part))%w/\ (forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 192)%w ->a<>(ev+n2w 72)%w ->memory t a=memory s a).
Proof.
intros C Ev Amount Dom Reg Bank Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Bind& ->).
pose proof(Yfl s ev 192 spill Ev(Dom _ ltac:(cbn;auto))Spill)as S.
change(eval s(Yhb 192)=Some v)in Read;rewrite S in Read;injection Read as<-.
set(entry:=set_var(strlit "spilled") (ValWord spill)s)in*.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&b&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(A:Ya entry(strlit "amount")amount)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amount).
assert(Sp:Ya entry(strlit "spilled")spill)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,Sp in Args;injection Args as<-.
change(code entry)with(code s)in Look;rewrite C in Look.
pose proof(Yadb true _ _ _ _ _(dec_clock entry)z _ Look Call)as ->.
change(strlit "min")with(YadZ true)in Look;unfold lookup_code in Look;rewrite Yada in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCM F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock entry))z _ C Call)as Fr.
lazymatch type of Body with evaluate(_,?st)=_=>set(st0:=st)in Body end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(D:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(G:FLOOKUP(globals st0)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
destruct(YayY st0 u ev reg bank spill amount(YSh true amount spill)ret G)as(R&Down&B&Other).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sp.
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- apply(Yfl _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold Yl;rewrite Mem;exact Reg].
- apply(Yfl _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold Yl;rewrite Mem;exact Bank].
- exact Body.
- split;[exact R|split;[exact Down|split;[exact B|]]].
intros addr X Y Z;change(memory u addr=memory s addr);rewrite(Other _ X Y Z),Mem;reflexivity.
Qed.
End Qa5z.
Module QKO.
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
Import QAw.
Open Scope N_scope.
Import QZ Qa2 QT Qge Qa5y Qa5z Qa3C QN QU.
Lemma Yaya {F} (s:state 64 F)ev reg spill:Yl s ev 64=panSem.Word reg ->Yl s ev 192=panSem.Word spill ->spendable s ev=w2n reg+w2n spill.
Proof. intros A B;unfold spendable,Ybw;rewrite A,B;reflexivity. Qed.
Theorem Yayb {F} (s t:state 64 F)ev reg bank spill amount ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->YayS s ev reg bank spill ->evaluate(Yh guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom(Reg&Bank&Spill)Run.
destruct(YayZ s t ev reg bank spill amount ret C Ev A Dom Reg Bank Spill Run)as(Up&Down&_).
rewrite(Yaya s ev _ _ Reg Spill),(Yaya t ev _ _ Up Down).
set(part:=YSh true amount spill)in*.
assert(L:w2n part<=w2n spill)by(unfold part;rewrite Yadc;apply N.le_min_r).
pose proof(YayJ reg part);rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End QKO.
Module Qh6.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QN QT Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal QcO.
Definition YnY:=Yh guestFn_frame_exception.
Lemma Yayc: (call_global_check(strlit "ev")(preserves_key(strlit "ev")2)YnY,call_global_check(strlit "cur_cont")(preserves_key(strlit "cur_cont")2)YnY)=(true,true).
Proof. vm_compute;reflexivity. Qed.
Lemma YNU {F} (s t:state 64 F)ev rec rv:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ YgL t ev rec=0.
Proof.
intros C E R Run.
pose proof(YbU _ _(YbM(strlit "ev")2)_(f_equal fst Yayc)s t _ C Run)as Et.
pose proof(YbU _ _(YbM(strlit "cur_cont")2)_(f_equal snd Yayc)s t _ C Run)as Rt.
rewrite E in Et;rewrite R in Rt;split;[exact Et|split;[exact Rt|]].
pose proof(Yahn s t rv Run)as D;unfold YVK,Ybc in D;cbn[eval]in D.
rewrite(YdQ t _ _ 32 Rt)in D;cbn[ValWord mem_load mem_load_f is_wf_shape]in D.
destruct(classical_dec _)in D;[|discriminate D];destruct(memory t(rec+n2w 32)%w)as[w]eqn:W;injection D as ->.
unfold YgL,Ybw,Yl;rewrite W;reflexivity.
Qed.
End Qh6.
Module QdX.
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
Import QT QN QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qam QaK QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qap Qy8 Qc9 QZ Qjf Qaa QdS Qqe.
Lemma Yayd {F} (s t:state 64 F)ev left spill ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ybc(strlit "ev")64)=Some(ValWord left) ->eval s(Ybc(strlit "ev")192)=Some(ValWord spill) ->evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->forall addr,(forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Left Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(msg&last&_&Body& ->).
set(entry:=set_var(strlit "msg")msg s)in*.
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Add&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Copy&Tail').
destruct(Yc4 _ _ _ _ _ _ Tail')as(z&Clear&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
assert(L:eval entry(Ybc(strlit "ev")64)=Some(ValWord left))by exact Left.
assert(S:eval entry(Ybc(strlit "ev")192)=Some(ValWord spill))by exact Spill.
destruct(YbT _ _ _ _ _ _(YdQ entry _ ev 64 Ev) (YaKz entry _ _ _ _ L S)Add)as(_&Credit&OtherAdd).
destruct(Ybr _ _ _ _ Add)as(_&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(Ybr _ _ _ _ Copy)as(_&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 192 Evv) (eq_refl:eval v(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybr _ _ _ _ Clear)as(_&Gz).
assert(G:globals z=globals s)by(rewrite Gz,Gv,Gu;reflexivity).
pose proof(YaXD _ _ _ _ _(YdQ u _ ev 72 Eu)Copy)as OtherCopy.
intros addr Sep;change(memory z addr=memory s addr).
rewrite Other by(apply Sep;cbn;auto).
rewrite(YaXD _ _ _ _ _(YdQ u _ ev 72 Eu)Copy)by(apply Sep;cbn;auto).
rewrite OtherAdd by(apply Sep;cbn;auto);reflexivity.
Qed.
Lemma Yaye {F} (s t:state 64 F)ev spent left err ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "err")err ->eval s(Ybc(strlit "ev")184)=Some(ValWord spent) ->eval s(Ybc(strlit "ev")64)=Some(ValWord left) ->evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->forall addr,(forall i,List.In i[64;160;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Err Spent Left Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Burn&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Clear&Tail').
destruct(Yc4 _ _ _ _ _ _ Tail')as(z&Flag&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as<- <-|discriminate End].
pose proof(YdQ s _ ev 184 Ev)as A.
destruct(YbT _ _ _ _ _ _ A(YaKz s _ _ _ _ Spent Left)Burn)as(_&Charged&OtherBurn).
destruct(Ybr _ _ _ _ Burn)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbT _ _ _ _ _ _(YdQ u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_&Zero&Other).
destruct(Ybr _ _ _ _ Clear)as(Lv&Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 160 Evv)Er Flag)as(_&Error&Rest).
destruct(Ybr _ _ _ _ Flag)as(_&Gz).
intros addr Sep;change(memory z addr=memory s addr);rewrite Rest,Other,OtherBurn by(apply Sep;cbn;auto);reflexivity.
Qed.
Definition Yfq(ev rec addr:word 64):= (forall i,List.In i[64;72;120;128;160;184;192] ->addr<>(ev+n2w i)%w) /\ addr<>(rec+n2w 32)%w.
Lemma Yayf {F} (s t:state 64 F)rec ret addr:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->addr<>(rec+n2w 32)%w ->evaluate(Yahi,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Cur D E;destruct(Yc4 _ _ _ _ _ _ E)as(u&W&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as _<-|discriminate].
exact(proj2(proj2(YbT _ _ _ _ _ _(YdQ s _ rec 32 Cur) (eq_refl:eval s(panLang.Const(n2w 1))=_)W))addr D).
Qed.
Theorem Yayg {F} (s t:state 64 F)ev rec empty err left spill spent ret:code s=Yi ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->eval s(Yhb 64)=Some(ValWord left) ->eval s(Yhb 192)=Some(ValWord spill) ->Yl s ev 184=panSem.Word spent ->memaddrs s(ev+n2w 64)%w ->memaddrs s(ev+n2w 184)%w ->evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->forall addr,Yfq ev rec addr ->memory t addr=memory s addr.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E addr(Outside&DoneAway).
destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &Look&Refill&Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yahe(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit&Clear&G&Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yl v ev 184=Yl s ev 184)in Same.
assert(Initial:memory v addr=memory s addr).
{ exact(Yayd(set_locals(FEMPTY|++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill addr ltac:(intros i H;apply Outside;cbn[List.In]in H|- *;tauto)). }
assert(Reg:Yahg v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/i=184 \/i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qap.YnG write eq_refl _ _ _ Store). }
destruct(Yahh v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(YdQ _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots&Gz).
rewrite(Yayf z t rec ret addr ltac:(rewrite Gz,G;exact Rec)DoneAway Body).
rewrite(proj2(proj2(YbT _ _ _ _ _ _(YdQ v _ ev 160 Eu) (Uerr:eval v(Var Local(strlit "err"))=Some(ValWord err))Store))addr ltac:(apply Outside;cbn;auto 10));exact Initial.
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch Yahi,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite Yahk in Run.
destruct(YrT _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv' &z&A&L&Halt&Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as<-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Yahf entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero&Charged&_&Gz).
+apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+exact Halt.
+lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite Yahk in Clean.
destruct(Yc4 _ _ _ _ _ _ Clean)as(x&Put&Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Yahh w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(YdQ _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx&Gx).
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&Put2&End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Yahh x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (YdQ _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy&Gy).
rewrite(Yayf y t rec ret addr ltac:(rewrite Gy,Gx,Gz,G;exact Rec)DoneAway End).
rewrite(proj2(proj2(YbT _ _ _ _ _ _(YdQ x _ ev 128 Ex) (eq_refl:eval x(panLang.Const(n2w 0))=_)Put2))addr ltac:(apply Outside;cbn;auto 10)).
rewrite(proj2(proj2(YbT _ _ _ _ _ _(YdQ w _ ev 120 Ew)Em Put))addr ltac:(apply Outside;cbn;auto 10)).
change(memory z addr=memory s addr).
rewrite(Yaye entry z ev spent(left+spill)%w err rv' Eu eq_refl).
*exact Initial.
*apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
*apply(Yfl _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
*exact Halt.
*intros i I;apply Outside;cbn[List.In]in I|- *;tauto.
Qed.
End QdX.
Module Qih.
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
Import QAw.
Open Scope N_scope.
Import Qa2 Qc8 QZ QjK Qge.
Definition Yayh:list N:=[0;8;16;40].
Lemma YqU {F} (s t:state 64 F)ev rec fs P:spill_chain s ev rec fs -> (forall f,List.In f fs ->Yay1(snd f)Yayh P) -> (forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold Yl in*;rewrite Safe;[assumption|exact(Fields(ev,rec)(or_introl eq_refl)16 ltac:(cbv[Yayh List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f(or_intror I))|exact Safe]].
unfold Yju,Yl in*;specialize(Fields(ev,rec) (or_introl eq_refl));cbn[snd]in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite(proj1 WORD_ADD_0)in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv[Yayh List.In];tauto);assumption.
Qed.
Theorem Yayi {F} (s t:state 64 F)ev rec tail:FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->spill_chain s ev rec((ev,rec)::tail) -> (forall i,List.In i Yayh ->Yl t rec i=Yl s rec i) ->YYy tail(fun a=>memory t a=memory s a) ->spendable t ev<=spendable s ev ->YgL s ev rec=1 ->YgL t ev rec=0 ->exists m,Yfx t m/\m<Yhk s((ev,rec)::tail).
Proof.
intros E C Ch Head Tail Sum On Off.
assert(Keep:spill_chain t ev rec((ev,rec)::tail)).
{ apply(YqU s t ev rec _(fun a=>memory t a=memory s a)Ch);[|auto].
intros f[<-|I]i J;[exact(Head i J)|].
apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[Yaxz List.In];tauto. }
assert(T:Yhk t tail=Yhk s tail)by exact(Y83 s t tail _ Tail(fun a H=>H)).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|].
change(YJa t(ev,rec)+Yhk t tail<YJa s(ev,rec)+Yhk s tail).
unfold YJa;cbn[fst snd];rewrite T,On,Off;unfold spendable in Sum;lia.
Qed.
End Qih.
Module QRX.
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
Import QAw.
Open Scope N_scope.
Import QN QT Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 QGC Qa3 QK8 QJ.
Definition Yayj {F} (s:state 64 F):=forall ev rec tail,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->spill_chain s ev rec((ev,rec)::tail) ->w2n ev+280<=dimword 64/\ Yay8 ev rec tail/\YgL s ev rec=1.
Lemma Yayk {F} (s:state 64 F)n:Yfx s n ->exists ev rec tail,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ spill_chain s ev rec((ev,rec)::tail) /\ n=Yhk s((ev,rec)::tail).
Proof.
intros(ev&rec&fs&E&R&C& ->);inversion C;subst;eexists _,_,_;repeat split;eassumption.
Qed.
Lemma Yayl {F} (s t:state 64 F)b k n:code s=Yi -> (b=n2w 0 \/b=n2w 91) ->Yayj s ->Yfx s n ->Ytx(dec_clock s)t(opcode_returned b k) ->exists m,Yfx t m/\m<n.
Proof.
intros C Kind L P Step;destruct(Yayk s n P)as(ev&rec&tail&Ev&Cur&Ch& ->).
destruct(L ev rec tail Ev Cur Ch)as(Room&Sep&Ready);destruct Kind as[->| ->].
- destruct(YayH s t ev rec tail k C Ev Cur Room Ch Sep Ready Step)as(m&Next&Paid);exists m;split;[exact Next|lia].
- destruct(YayB s t ev rec tail k C Ev Cur Room Ch Sep Step)as(m&Next&Paid);exists m;split;[exact Next|lia].
Qed.
End QRX.
Module Qa60.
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
Import QAw.
Open Scope N_scope.
Import QN QT QU QbS QaF FrameIterationWork QeG Qab Qbc Qao.
Import extra.
Import QeG Qbc Qao Qay QKq Qab Qa3 Qcm QcO QrF.
Lemma Yaym {F} (s t:state 64 F)op tag exn:Ya s(strlit "op")(w2w op) ->YayC op=true ->evaluate(dispatcher,s)=(Some(Exception tag exn),t) ->Yj t=Yj s.
Proof.
intros Op;unfold YayC;destruct(Ygr(w2w op)dispatcher)as[[n[leaf|]]|]eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(Yl2 _ _ _ R s Op)as(_&Route&_);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_&&_)%bool;try discriminate;inversion Run;subst;reflexivity.
Qed.
Definition Yayn {F} (s t:state 64 F) (byte:word 8):=exists pc u z exn,let at_call:=Ybp(YaZ s)pc in let entry:=Ya2 at_call(w2w byte)in evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\ evaluate(Yxl,set_var(strlit "err")exn(set_locals(locals at_call)z))=(None,u) /\Yj t=Yj u.
Theorem Yayo {F} (s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->YbS s t k \/ (exists b j,Ytx s t(opcode_returned b j)) \/ (exists b j h,Ytx s t(opcode_failed b j h) /\Yayn s t b).
Proof.
intros C E W;destruct(Ym9 s t k C E W)as[Done|(pc&u&b&n&Pc&Byte&Call&N&End& ->)];[left;exact Done|right].
set(at_call:=Ybp(YaZ s)pc)in*.
destruct(YhL at_call u _ n C Byte Call N)as(z&j&J& [(rv&Run& -> & ->)|(exn&h&Run&Handler&H& ->)]).
- left;exists b,j,pc,z,rv;auto.
- right;exists b,j,h;split.
+exists pc,z,exn;split;[exact Pc|split;[exact Byte|split;[exact J|split;[exact Run|]]]].
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
split;[apply(Yaot u t End);exact(Yaho caught u Cz Handler)|].
exact(QBT.YMb YA 3 _ _ YW8 caught h Cz H).
+exists pc,u,z,exn;auto.
Qed.
End Qa60.
Module QLw.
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
Import QAw.
Open Scope N_scope.
Import Qea QZ QN QT QU Qab.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal QK5 QKO.
Import Qh6 QdX Qih QjK.
Definition Yayp ev rec tail:=YYy tail(Yfq ev rec).
Theorem Yayq {F} (s t:state 64 F)ev rec empty err reg spill spent ret tail:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->Yl s ev 64=panSem.Word reg ->Yl s ev 192=panSem.Word spill ->Yl s ev 184=panSem.Word spent -> (forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) ->spill_chain s ev rec((ev,rec)::tail) ->Yayp ev rec tail ->YgL s ev rec=1 ->evaluate(YnY,s)=(Some(panSem.Return ret),t) ->exists m,Yfx t m/\m<Yhk s((ev,rec)::tail).
Proof.
intros C Ev Rec Empty Sep Room Err R S P Dom Ch Layout On Run.
pose proof(Yfl s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Yfl s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(Yayg s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YNU s t ev rec ret C Ev Rec Run)as(Et&Ct&Off).
apply(Yayi s t ev rec tail Et Ct Ch).
- intros i In;unfold Yl;apply Safe;split.
+intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !YxH in Eq by lia;lia.
+intros Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !YxH in Eq by lia;lia.
- intros f I;destruct(Layout f I)as[A B];split;intros j J;apply Safe;[exact(A j J)|exact(B j J)].
- rewrite(Yaya s ev _ _ R S);exact(YayP s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run).
- exact On.
- exact Off.
Qed.
End QLw.
