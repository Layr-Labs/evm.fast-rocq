From Candidate Require Import ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0010 ProofBatch0023 ProofBatch0013 ProofBatch0012 ProofBatch0024 ProofBatch0025 ProofBatch0026 ProofBatch0034 ProofBatch0035 ProofBatch0005 ProofBatch0008 ProofBatch0020 ProofBatch0028 ProofBatch0011 ProofBatch0029 ProofBatch0031 ProofBatch0030 ProofBatch0019.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
Module Q4e.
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
Import Qea Qam QZ QN QT QU Qab.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 QGB QGC Qa3 QJ.
Import ProtectedGlobal.
Import QjK QbJ Qbr QQ Qaa Qkr.
Theorem YbNm {F} (s t:state 64 F)ev rec tail amount ret:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n amount=Yhk s((ev,rec)::tail).
Proof.
intros M(Ev&Cur&Ch)Place Amt Run;destruct(Yaz6 _ _ _ Place)as(Room&Sep).
destruct(YKq s t ev ret Ev Run)as(G&Writes).
assert(Outside:forall a,Yaxv ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(YWr ev a _ H Room);lia. }
assert(Eff:Yay5 s t ev)by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(Yay9 s t ev rec tail Ch Sep Eff)as(Next&Same).
destruct(Yl s ev 64)as[before]eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w)by(apply(Ycr _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YWQ s t ev before amount ret Ev Amt(Yfl _ ev 64 before Ev Dom R)Run)as(after&New&Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(YJa t(ev,rec)+Yhk t tail+w2n amount=YJa s(ev,rec)+Yhk s tail).
rewrite Same;unfold YJa,YgL,Ybw;cbn[fst snd];unfold Yl in*.
rewrite(Outside _(proj1 Sep 32 ltac:(cbv[Yaxz List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia)ltac:(lia)ltac:(lia)),(Keep 192 ltac:(lia)ltac:(lia)ltac:(lia));lia.
Qed.
Import Qaj Qdb.
Lemma YbNn {F} a e(s t:state 64 F)tag err:evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?x with _=>_ end]=>destruct x| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma YbNo {F} (s t:state 64 F)tag err:code s=Yi ->evaluate(Yh guestFn_charge_gas,s)=(Some(Exception tag err),t) ->Yx t=Yx s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yh guestFn_charge_gas body evaluate_body]in E.
destruct(eval s _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run; [injection Run as -> <-;exact(YgH _ Yh3 guard eq_refl entry v1 _ C Guard)|]end.
exfalso;do 2(rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run; [injection Run as -> <-;exact(YbNn a e st _ _ _ Put)|clear Put]end).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.
End Q4e.
Module Qa9E.
Import asm.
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
Import Qam QZ QT QU Qab.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QbJ Qbr QQ Q4e QaK QaO Qaj Qap QmZ.
Lemma YbNp {F} a e(s:state 64 F)p w:eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Addr,V;cbn[ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _)as[In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem YbNq {F} (s t:state 64 F)ev amount r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/Yx t=Yx s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i[64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr _ _ _ M Frame);destruct I as[<-|[<-|[]]];vm_compute;congruence. }
destruct(Yl s ev 64)as[reg]eqn:R;destruct(Yl s ev 184)as[spent]eqn:P.
pose proof(Yfl s ev 64 reg Ev(D _(or_introl eq_refl))R)as Read.
rewrite evaluate_eqn in E;cbn[Yh guestFn_charge_gas body evaluate_body]in E;change(eval s(Ybc(strlit "ev")64)=Some(ValWord reg))in Read;unfold Ybc,YfP in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord reg))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in E;rewrite(evaluate_eqn(Seq x y))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
assert(Bal:Ya entry(strlit "gl")reg)by reflexivity.
assert(Cost:Ya entry(strlit "amount")amount)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amt).
rewrite Bal,Cost in E;cbn[ValWord]in E.
destruct(word_cmp Lower reg amount).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP _ _)in E;[destruct(_&&_)%bool in E|];injection E as<- <-;eauto.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Diff:eval entry(Op Sub[Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(reg-amount)%w))by(cbn[eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
destruct(YbNp _ _ entry _ _(YdQ entry _ ev 64 Ev)Diff(D _(or_introl eq_refl)))as(u&Put).
unfold YfP in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(Ybr _ _ _ _ Put)as(Loc&Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Glob;exact Ev).
assert(Au:Ya u(strlit "amount")amount)by(unfold Ya;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(YbT _ _ _ _ _ _(YdQ entry _ ev 64 Ev)Diff Put)as(_&_&Other).
assert(Pu:Yl u ev 184=panSem.Word spent)by(unfold Yl;rewrite Other by frame_offsets;exact P).
pose proof(YaKz u _ _ _ _(Yfl u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount)))as Sum.
destruct(YbNp _ _ u _ _(YdQ u _ ev 184 Eu)Sum Du)as(v&Add).
unfold Qjf.Yhb,Ybc,YfP in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true)by reflexivity;rewrite B in E end;injection E as<- _;eauto.
Qed.
Import Qym.
Theorem YbNr {F} (s t:state 64 F)ev rec tail amount r:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_gas,s)=(r,t) ->YaC t ev rec tail/\ Yhk t((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=Yhk s((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(YbNq s t ev amount r M(proj1 Place) (proj1 Ch)Amt Run)as[(v& ->)|[(tag&err& ->)|Same]].
- exact(YbNm s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(YbNo _ _ _ _(proj1 M)Run)as Same.
destruct(YtL _ _ _ _ _ Same Ch)as(Ct&Eq);split;[exact Ct|lia].
- destruct r as[res|];[destruct res|];try solve[destruct(YtL _ _ _ _ _ Same Ch)as(Ct&Eq);split;[exact Ct|lia]].
exact(YbNm s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qa9E.
Module Qa9F.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qcu Qag QbI Qkz.
Import Qa9C QpC FrameIterationWork.
Definition YbNs(p:prog 64):=keeps_key(strlit "cur_cont")YnL p&&YqZ p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached QG.entry_call start p s ->YbMm start s ->YbN8 p=false ->YbNB start s p.
Definition YbNt {F}(start:state 64 F)site f args:=forall s p ls rt,reached QG.entry_call start site s ->YbMm start s ->QJ.entry_call s f args p ls rt ->YbN8 p=false ->YbNB start(set_locals ls(dec_clock s))p.
End Qa9F.
Module Qa9G.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Qaq Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qcu Qkz.
Import FrameIterationWork.
Import QGV Qa9F.
Inductive launch_plan:=Unsupported|Both(left right:launch_plan) |ProtectPhrase(p:prog 64) |ProtectCallee(site:prog 64)(f:mlstring)(args:list(exp 64)) |EnterCallee(site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition YbNu site f args:=if YnL f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=if YbNs p then ProtectPhrase p else match p with|Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b) |Dec _ _ _ b=>analyze_launch b|DecCall _ _ f args b=>Both(YbNu p f args)(analyze_launch b) |panLang.Call(Some(dst,None))f args=>if local_destination dst then YbNu p f args else Unsupported|_=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with|Unsupported=>False|Both l r=>launch_requirements start l/\launch_requirements start r|ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>YbNt start site f args|EnterCallee site f args=>YJ site f args ->YbNC start site f args end.
Fixpoint permitted_launch(allows:mlstring->bool)(plan:launch_plan):bool:=match plan with|Unsupported=>false|Both l r=>permitted_launch allows l&&permitted_launch allows r|ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
End Qa9G.
Module Qa9H.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9F Qa9G.
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with|Both l r=>spatial_launch_sites start l/\spatial_launch_sites start r|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>YbNt start site f args|_=>True end.
End Qa9H.
Module Q6z.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Definition Y05 op:=match op:N with|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode" |244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End Q6z.
Module Qft.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import Qa9C FrameIterationWork.
Import Qa9G Q6z.
Definition YbNv:=[guestFn_generic_call;guestFn_generic_create].
Definition YbNw:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].
Definition YbNx(d:decl 64):=match d with Function fd=>params fd|_=>[]end.
Definition Yax(op:N):decl 64:=match op with|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma YbNy op:YbN7 op=true ->List.In(Yax op)YbNw/\ FLOOKUP Yi(Y05 op)=Some([],(Yh(Yax op),One)).
Proof.
unfold YbN7;rewrite existsb_exists;intros(x&In&Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold Yax,YbNw;cbn[List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque Yi guestAst Yax YbNv YbNw.
End Qft.
Module QMJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Q4e QwL.
Definition YbNz {F}(p:prog 64):=forall(s t:state 64 F)v,code s=Yi ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition YbO0 {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->lookup_code(a:=64)Yi f vs=Some(p,(ls,rt)) ->@YbNz F p.
Fixpoint check_quiet(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>check_quiet allow a&&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k|DecCall _ _ f _ k=>allow f&&check_quiet allow k|panLang.Call(Some(_,Some(tag,(_,h))))_ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h|panLang.Call(Some(_,None))f _=>allow f|panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate Yi.
Theorem YbO1 {F} allow(env: @YbO0 F allow)p:check_quiet allow p=true ->@YbNz F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(QwL.YazX q eq_refl st t _ val E)end|exact(YbNn _ _ st t _ val E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;match type of B with evaluate(_,?en)=_=>exact(IH p Q en _ _ Cs B)end.
- apply andb_true_iff in Q as(A&B);destruct(evaluate(p1,st))as[[x|]u]eqn:R;[injection E as ->_;exact(IH p1 A _ _ _ Cs R)|exact(IH p2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)Cs)E)].
- apply andb_true_iff in Q as(A&B);destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IH p1 A _ _ _ Cs E)|exact(IH p2 B _ _ _ Cs E)].
- destruct o as[[dst h]|];[|discriminate Q];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
rewrite Cs in E;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[x|]u]eqn:R;[destruct x as[| | | |ret|tag exn|evt]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct dst as[[vk k]|];[destruct(is_valid_value _ _ _ _)in E|];discriminate E.
+destruct h as[[label[key handler]]|].
*apply andb_true_iff in Q as(Tag&H);apply bool_decide_spec in Tag;subst label.
destruct(bool_decide _)eqn:Match in E;[|injection E as Eq _ _;subst tag;discriminate Match].
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
match type of E with evaluate(_,?en)=_=>exact(IH handler H en _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)Cs)E)end.
*injection E as -> ->_;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ Q L en _ _ Cs R)end.
- apply andb_true_iff in Q as(A&K);destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite Cs in E.
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[x|]u]eqn:R;[destruct x as[| | | |ret|tag exn|evt]|];try discriminate E.
+destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:B;injection E as ->_;match type of B with evaluate(_,?en)=_=>exact(IH p K en _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)Cs)B)end.
+injection E as -> ->_;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ A L en _ _ Cs R)end.
Qed.
End QMJ.
Module Qa9I.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Definition current_key:=strlit "cur_cont".
End Qa9I.
Module Qa9J.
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
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ.
Lemma YbO2 {F} tail(s t:state 64 F)child ret:code s=Yi ->Ya s(strlit "child")child ->evaluate(Seq YVq tail,s)=(Some(panSem.Return ret),t) ->exists(start last u:state 64 F)value,evaluate(Yh guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\ globals start=globals s/\ memory start=memory s/\ Ya start(strlit "child")child/\ globals u=globals last/\ memory u=memory last/\ locals u=locals s/\ evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(YVq,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn YVq)in E.
cbn[YVq evaluate_body extra.OPT_MMAP eval]in E;rewrite Child in E.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(vm_compute;reflexivity).
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct(_&&_)%bool eqn:Shape in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_incorporate_child_on_error,_))as[[r|]last]eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct(negb _)eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals(locals s)last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn[YVq evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn[option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
Qed.
End Qa9J.
Module Qa9K.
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
Import QT QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qam QaK QaO Qa7 QmZ.
Local Opaque evaluate.
Import QJ Qjf.
Lemma YbO3 {F} tail(s t:state 64 F)ev reg reservoir spill rep ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s YaL2 rep ->eval s(Yhb 64)=Some(ValWord reg) ->eval s(Yhb 72)=Some(ValWord reservoir) ->eval s(Yhb 192)=Some(ValWord spill) ->evaluate(YaL5 tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\ memory u(ev+n2w 64)%w=panSem.Word(reg+rep)%w/\ memory u(ev+n2w 72)%w=panSem.Word(reservoir-rep)%w/\ memory u(ev+n2w 192)%w=panSem.Word(spill-rep)%w/\reached(YaL5 tail)s tail u/\ (forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(u&Credit&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(v&Debit&Tail').
destruct(Yc4 _ _ _ _ _ _ Tail')as(z&Clear&End).
assert(K:eval s YaL3=Some(ValWord rep))by exact Rep.
pose proof(YaKz s _ _ _ _ R K)as A.
pose proof(YdQ s _ ev 64 Ev)as P.
destruct(YbT _ _ _ _ _ _ P A Credit)as(_&C&First).
destruct(Ybr _ _ _ _ Credit)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Ku:eval u YaL3=Some(ValWord rep))by(change(FLOOKUP(locals u)YaL2=Some(ValWord rep));rewrite Lu;exact Rep).
assert(Bu:eval u(Yhb 72)=Some(ValWord reservoir))by(eapply YaL7;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert(Su:eval u(Yhb 192)=Some(ValWord spill))by(eapply YaL7;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert(D:eval u(Op Sub[Yhb 72;YaL3])=Some(ValWord(reservoir-rep)%w))by(cbn[eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof(YdQ u _ ev 72 Eu)as Q.
destruct(YbT _ _ _ _ _ _ Q D Debit)as(_&B' &Other).
destruct(Ybr _ _ _ _ Debit)as(Lv&Gv).
assert(Ev':FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Kv:eval v YaL3=Some(ValWord rep))by(change(FLOOKUP(locals v)YaL2=Some(ValWord rep));rewrite Lv;exact Ku).
assert(Sv:eval v(Yhb 192)=Some(ValWord spill))by(eapply YaL7;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert(D':eval v(Op Sub[Yhb 192;YaL3])=Some(ValWord(spill-rep)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct(YbT _ _ _ _ _ _(YdQ v _ ev 192 Ev')D' Clear)as(_&S' &Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
Qed.
End Qa9K.
Module Qa9L.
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
Import QT QU QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qa7 QmZ.
Local Opaque evaluate.
Import Qjf Qge Qa9K QJ QY.
Theorem YbO4 {F} tail(s t:state 64 F)ev reg reservoir spill ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Yhb 64)=Some(ValWord reg) ->eval s(Yhb 72)=Some(ValWord reservoir) ->eval s(Yhb 192)=Some(ValWord spill) ->evaluate(YaL6 tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)regular' reservoir' spill',evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t/\ code u=code t/\ memory u(ev+n2w 64)%w=panSem.Word regular' /\ memory u(ev+n2w 72)%w=panSem.Word reservoir' /\ memory u(ev+n2w 192)%w=panSem.Word spill' /\ w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\ w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir/\ w2n regular'+w2n spill'<=w2n reg+w2n spill/\reached(YaL6 tail)s tail u/\ (forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&last&Init&Body& ->).
change(eval s(Yhb 72)=Some x)in Init;rewrite B in Init;injection Init as<-.
set(entry:=set_var YaL2(ValWord reservoir)s)in*.
assert(Rep:Ya entry YaL2 reservoir)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Yhb 192)YaL3)=Some(ValWord(if w2n spill<? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Yhb 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaL3)with(FLOOKUP(locals entry)YaL2);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Yhb 192)YaL3) (Assign Local YaL2(Yhb 192))panLang.Skip).
assert(At:reached(YaL6 tail)s(Seq test(YaL5 tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with|- ?conclusion=>assert(Post:forall(st:state 64 F)v,FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->Ya st YaL2 v ->w2n v=N.min(w2n reservoir) (w2n spill) ->eval st(Yhb 64)=Some(ValWord reg) ->eval st(Yhb 72)=Some(ValWord reservoir) ->eval st(Yhb 192)=Some(ValWord spill) ->evaluate(YaL5 tail,st)=(Some(panSem.Return ret),last) ->evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YbO3 _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u&Tail&C&D&Z&Cut&Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YaL6 tail)s tail u)by(eapply reached_trans;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(YayJ reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill<? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Yhb 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var YaL2(ValWord spill)entry)spill);try eassumption;try lia.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local YaL2(Yhb 192),entry)=(None,set_var YaL2(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+reflexivity.
Qed.
End Qa9L.
Module QPS.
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
Import QoT Qam QaO Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QZ.
Import Qc9 Qa2 Qge Qa9J Qa9L QJ QY.
Definition YC9(parent a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem YbO5 {F} (s t:state 64 F)parent child ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->YaLB parent child -> (forall i,List.In i YaLA ->(child+n2w 192)%w<>(parent+n2w i)%w) -> (forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(YYl,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\code u=Yi/\ spendable u parent<=spendable s parent+spendable s child/\ reached(Yh guestFn_incorporate_child_on_success)s YYl u/\ (forall a,YC9 parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YbO2 _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLC _ _ _ _ _ G Kid Sep Merge)as(Gl&Merged&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr&cr&P&Ch&Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb&cb&_&_&Bank).
destruct(Yc4 _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaL9 _ _ _ _ 192 Parent KidMid Add)as(ps&cs&PS&CS&Debt&Other).
destruct(Ybr _ _ _ _ Add)as(_&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite<-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YbO4 YYl w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)as(u&last&rr&rb&rs&R&Mem&Cu&Rr&_&Rs&_&_&Credit&Reach&Prefix).
- apply(Yfl _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yl;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(Yfl _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yl;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(Yfl _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yl in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+unfold spendable,Ybw,Yl;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(YayJ pr cr);pose proof(YayJ ps cs);lia.
+rewrite success_merge_site;eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
*apply Dist;cbn;auto.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QPS.
Module QPW.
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
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QZ QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QtL QF7 QjO Quj QJ Qcs Qab.
Lemma YbO6 {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yj t=Yj u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YbO7 {F} where_ key e q(s t:state 64 F)r:r<>Error ->evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition YfY {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem YbO8 {F} (s t:state 64 F)child rec parent previous kind msg result:result<>Error ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->exists(u last:state 64 F),reached finish_body s YeJ u/\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\ Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\ Ya u(strlit "msg")msg/\ Yj u=Yj(YfY s parent previous) /\ evaluate(YeJ,u)=(Some result,last) /\ Yj last=Yj t/\ code u=code s/\ memaddrs u=memaddrs s/\ (forall flag,Yl s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbO6 _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YbO6 _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
assert(Pre:evaluate(YcH,entry)=(None,entry)).
{ unfold YcH;cbn[drop_declarations Yh guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcH in Body';pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run YcH rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbO7 _ _ _ rest entry _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbO7 _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YGJ _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QPW.
Module Q9S.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 Quj QJ Qcs QPW Qab.
Lemma YbO9 {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(YaXW _ _ _ _ _ _ _ E)as(x&u&X&B&End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End Q9S.
Module QCo.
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
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL Qmt.
Import QJ.
Lemma YbOA {F} root(start s:state 64 F)g p q:reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site(branch_run g p q s _ Test)). Qed.
Lemma YbOB {F} root(start s t:state 64 F)child r:code s=Yi ->Ya s(strlit "child")child ->reached root start Ydt s ->evaluate(Ydt,s)=(r,t) ->completed r ->reached root start(Yh guestFn_incorporate_child_on_success)(YaxT s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn[Ydt evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)in Run;[destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run|];try(rewrite Z in Run);injection Run as<- <-;destruct Done as[H|[v H]];discriminate H. }
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists[ValWord child];split;[cbn[extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_&&_)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn[Ydt evaluate_body extra.OPT_MMAP eval]in Run;rewrite Ch in Run;cbn[option.OPTION_BIND Basics.compose]in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as<- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End QCo.
Module QL2.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL.
Import QJ Qcu Qag.
Definition Yj4:=match YeJ with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")YnL Yj4=true.
Proof. vm_compute;reflexivity. Qed.
End QL2.
Module QJn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Definition Y85(f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None))f[arg].
Definition unary_entry {F}(s:state 64 F)param(w:word 64):=set_locals(FEMPTY|+ (param,ValWord w))(dec_clock s).
Lemma YYa {F}(s t:state 64 F)f name arg w body:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y85 f arg,s)=(None,t) ->exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y85 evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-];exists v,last;split;reflexivity.
Qed.
End QJn.
Module QvD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Import QJn QtL.
Definition YqQ:prog 64:=If(Cmp NotEqual(Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0))) (Y85(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600)))panLang.Skip.
Definition YjW:=match YeJ with|Seq(If _ _(Seq(If _ yes _)_))_=>yes|_=>panLang.Skip end.
Definition YAM:=match YjW with|Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YiJ:=Y85(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:YjW=Seq YiJ(Seq YVq(Seq YqQ YAM)).
Proof. reflexivity. Qed.
End QvD.
Module Q1T.
Import QbI QJ QwL Q4e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nonthrowing_loop_code(p:prog 64) :bool:=match p with|Seq a b|If _ a b=>nonthrowing_loop_code a&&nonthrowing_loop_code b|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b|Store _ _|StoreByte _ _=>true|_=>no_throw_leaf p end.
Lemma YbOC {F} (x:prog 64*state 64 F):nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH(q,u) (YPw _ _ _ _ Step)H tag err). }
clear IH;destruct p;try solve[exact(YazX _ Q _ _ _ _ E)|exact(YbNn _ _ _ _ _ _ E)|discriminate Q].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[val|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as ->_;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)Q _ B).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:L.
+injection E as -> <-;exact(Desc _ _(seq_left_run _ _ _)A _ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)B _ E).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step A _ E)|exact(Desc _ _ Step B _ E)].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate;destruct(negb _)eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[[res|]u]eqn:R;[destruct res|];try discriminate.
all:try solve[injection E as -> -> <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)Q _ R)].
all:exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto))Q _ E).
Qed.
Theorem YbOD {F} (s t:state 64 F)tag err:evaluate(Yh guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(YbOC(Yh guestFn_memcpy,s)eq_refl tag err t). Qed.
End Q1T.
Module QvE.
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
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YEX {F}(p:prog 64):=forall(s t:state 64 F)x,code s=Yi ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma YbOE {F} p q:@YEX F p ->@YEX F q ->@YEX F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)].
Qed.
Lemma YbOF {F} k sh e p:@YEX F p ->@YEX F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(P(set_var k v s)_ _ C B). Qed.
Lemma YbOG {F} g p q:@YEX F p ->@YEX F q ->@YEX F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma YbOH {F} g p:@YEX F p ->@YEX F(While g p).
Proof.
intros P s;remember(clock s)as fuel eqn:Z;revert s Z;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P(dec_clock s)_ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;change(clock u<=clock s-1)in Bound;exact(IH(clock u)ltac:(lia)u eq_refl t x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
Qed.
End QvE.
Module QBF.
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
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE.
Definition YbOI {F}(name:mlstring):=forall(args:list(panSem.v 64))p ls rt,lookup_code Yi name args=Some(p,(ls,rt)) ->@YEX F p.
Lemma YbOJ {F} name k sh args tail:@YbOI F name ->@YEX F tail -> @YEX F(DecCall k sh name args tail).
Proof.
intros Fn P s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E].
destruct(evaluate(tail,_))as[o u]eqn:R in E;injection E as ->_.
exact(P(set_var k v(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)R).
- injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
Lemma YbOK {F} name args dst:@YbOI F name ->@YEX F(panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
Lemma YbOL {F} name args:@YbOI F name ->@YEX F(panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _)in E;discriminate E].
injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End QBF.
Module Qa9M.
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
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE.
Lemma YbOM {F} tag e:tag<>strlit "EvmErr" ->@YEX F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_&&_)%bool in E;congruence. Qed.
Lemma YbON {F} op a v:@YEX F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma YbOO {F} f a b c d:@YEX F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Qa9M.
Module Qmx.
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
Import QT QN QJ Q1T Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE QBF Qa9M.
Fixpoint evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>evm_error_free allow a&&evm_error_free allow b|Dec _ _ _ q|While _ q=>evm_error_free allow q|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f|panLang.Call _ _ _=>false|DecCall _ _ f _ q=>allow f&&evm_error_free allow q|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr")) |panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true|_=>nonthrowing_loop_code p end.
Lemma YBJ {F} allow: (forall f,allow f=true ->@YbOI F f) ->forall p,evm_error_free allow p=true ->@YEX F p.
Proof.
intros Env p;induction p;intro B;cbn[evm_error_free]in B.
all:try solve[intros s t err C;exact(YbOC(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply YbOF;auto|apply YbOH;auto|apply YbON|apply YbOO].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbOE;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbOG;auto].
all:try solve[apply YbOM;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbOJ;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbOK;auto|apply YbOL;auto].
Qed.
Fixpoint evm_safe_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yi name with|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma Yn9 {F} fuel name:evm_safe_callee fuel name=true ->@YbOI F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(YBJ _(fun f=>IH f)b H).
Qed.
End Qmx.
Module QCd.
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
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE Qmx QzB Qmt QtL QvD QZ.
Definition Yqd:=match YuE with Seq p _=>p|_=>panLang.Skip end.
Definition Ynh:list(prog 64):=[YiJ;YVq;YqQ;Ydt;Yqd;YtP;Yj3].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16))Ynh=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YnA {F} p:List.In p Ynh ->@YEX F p.
Proof. intro In;apply(YBJ _(@Yn9 F 16));exact(proj1(forallb_forall _ _)cleanup_helpers_checked _ In). Qed.
End QCd.
Module QWF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qap.
Import lemmas.
Import QtL.
Lemma YNv {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto].
Qed.
End QWF.
Module QAJ.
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
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QzB Qmt QtL QvD QCd.
Definition YlG:=Seq Ydt YuE.
Definition YBg(r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:YAM=Seq Yqd(YBg YAM).
Proof. reflexivity. Qed.
Example returned_result_shape:YuE=Seq Yqd(YBg YuE).
Proof. reflexivity. Qed.
Ltac checked_cleanup_statement:=apply YnA;cbv[Ynh List.In];tauto.
End QAJ.
Module QXI.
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
Import QT QN QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Que.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL.
Import QJ QL2 QvD.
Import QAJ.
Definition YWV:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition YbOP:=match Yj4 with If _ yes _=>yes|_=>panLang.Skip end.
Definition YbOQ:=match YbOP with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YxR:=match YbOQ with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:YbOP=Dec(strlit "empty")One(Var Global(strlit "evm_empty"))YbOQ/\ YbOQ=If(Cmp NotEqual(YlN 160)(Const(n2w 0)))YjW YxR.
Proof. split;reflexivity. Qed.
End QXI.
Module QUj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf ProtectedGlobal QcI QgI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcf.
Fixpoint bound_frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with|Store a e=>YwN offsets a e|Seq a b|If _ a b=>bound_frame_writes allow offsets a&&bound_frame_writes allow offsets b|Dec _ _ _ b=>bound_frame_writes allow offsets b|DecCall _ _ f _ q=>allow f&&bound_frame_writes allow offsets q|Call(Some(None,None))f _=>allow f|Assign Global k _=>bool_decide(k<>strlit "ev") |Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YbOR allow offsets p:bound_frame_writes allow offsets p=true ->globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- apply Bool.andb_true_iff in Q as[A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.
Definition YbOS allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,allow f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma YbOT {F} root(start:state 64 F)ev allow offsets:code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) -> @global_env(strlit "ev")F allow ->YbOS allow offsets ->bound_frame_writes allow offsets root=true ->forall p s,reached root start p s ->bound_frame_writes allow offsets p=true/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YN _ _ Code _ _ Path)as C.
destruct H;cbn[bound_frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(YbOR _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as[A _];destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs&_&L&_);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L(set_locals ls(dec_clock s))u _ C H0)Ev).
Qed.
Theorem YbOU {F} root(start:state 64 F)ev allow offsets addr:code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) -> @global_env(strlit "ev")F allow ->YbOS allow offsets ->bound_frame_writes allow offsets root=true -> (forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->YfJ root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(YbOT _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(YB8 _ _ _ _ _ _ _ Ok Es A V)as(i&w&H& -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(YbOT _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.
Definition YbOV allow offsets key:=match FLOOKUP Yi key with|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma YbOW names offsets:forallb(YbOV(Ydz names)offsets)names=true ->YbOS(Ydz names)offsets.
Proof.
intros Q f vs b ls rt H L;apply Ync in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold YbOV in Q;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact Q|discriminate L].
Qed.
End QUj.
Module Q3Z.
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
Import QoT Qa1 Qax Qam QaK Qa7 QmZ.
Local Opaque evaluate.
Import Qjf.
Import QZ Qc9 Qa3C Qab.
Local Opaque Yi.
Import Qa5y Qge.
Lemma YbOX {F} (s t:state 64 F)x y out:Ya s(strlit "a")x ->Ya s(strlit "b")y ->evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->exists tot,out=ValWord tot/\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Wrap].
- exists(x+y)%w;split;[exact(YayU s t x y out X Y Fit Run)|apply Qge.YayJ].
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&V&B&_).
cbn[eval extra.OPT_MMAP]in V;rewrite X,Y in V;injection V as<-;rewrite(proj1 WORD_ADD_0)in B.
set(st:=set_var(strlit "s") (ValWord(x+y)%w)s)in*.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+y)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in B.
cbn[evaluate_body eval]in B;rewrite S,A in B;cbn[ValWord word_cmp]in B.
all:repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end.
all:try rewrite(evaluate_eqn panLang.Skip)in B;try rewrite(evaluate_eqn(panLang.Return _))in B;cbn[evaluate_body eval]in B;try rewrite S in B.
all:repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
all:injection B as<- _;eexists;split;[reflexivity|pose proof(w2n_lt(x+y)%w);pose proof(w2n_lt(n2w 18446744073709551615:word 64));lia].
Qed.
Theorem YbOY {F} (s t:state 64 F)ev reg bank debt amount ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->YayS s ev reg bank debt ->evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->exists reg' bank' debt',YayS t ev reg' bank' debt' /\ w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank/\ w2n bank'=w2n bank-w2n amount/\ debt'=(debt+n2w(w2n amount-w2n bank))%w.
Proof.
intros C G A Dom[R[B D]]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(bv&z&Bank&Body& ->).
change(eval s(Yhb 72)=Some bv)in Bank;rewrite(Yfl s ev 72 bank G(Dom 72 ltac:(cbn;auto))B)in Bank;injection Bank as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(rv&u&Reg&Branch& ->).
change(eval s(Yhb 64)=Some rv)in Reg;rewrite(Yfl s ev 64 reg G(Dom 64 ltac:(cbn;auto))R)in Reg;injection Reg as<-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st)in Branch end.
assert(Args:Ya entry(strlit "sgl")bank/\ Ya entry(strlit "gl")reg/\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Be&Ge&Ae).
lazymatch type of Branch with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(YayW yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch)as Test end.
destruct(N.ltb_spec(w2n bank) (w2n amount))as[Low|Enough].
- destruct(Ybd _ _ _ _ _ _ _ _ Test)as(vs&pc&ls&rt&v&mid&last&V&L&Call&Later& ->).
cbn[extra.OPT_MMAP eval]in V;rewrite Be,Ge in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in Call end.
destruct(YbOX callee mid bank reg v eq_refl eq_refl Call)as(tot& -> &Bound).
pose proof(@YCM F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail) (Yh guestFn_add_sat)eq_refl callee mid _ C Call)as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st)in Later end.
assert(PA:Ya pre(strlit "amount")amount/\ Ya pre(strlit "tot")tot).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as[Ap T].
lazymatch type of Later with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(YayW yes _ _ _ _ _ _ _ _ T Ap eq_refl Later)as Guard end.
destruct(N.ltb_spec(w2n tot) (w2n amount))as[Poor|Can].
{ exfalso;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Guard;cbn[evaluate_body eval]in Guard;destruct(FLOOKUP(eshapes pre) (strlit "EvmErr"))in Guard;[destruct(_&&_)%bool in Guard|];discriminate Guard. }
destruct(returned_decl _ _ _ _ _ _ _ Guard)as(rem&final&Val&Stores& ->).
assert(Bp:Ya pre(strlit "sgl")bank)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Be).
cbn[eval extra.OPT_MMAP]in Val;rewrite Ap,Bp in Val;injection Val as<-.
lazymatch type of Stores with evaluate(_,?st)=_=>set(w:=st)in Stores end.
assert(Gw:globals w=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Mw:memory w=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dw:memaddrs w=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Active:FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev))by(rewrite Gw;exact G).
assert(Rg:Ya w(strlit "gl")reg)by(unfold w,pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Ge).
assert(Rem:Ya w(strlit "rem") (amount-bank)%w)by(unfold w,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Debt:eval w(Yhb 192)=Some(ValWord debt))by(apply(Yfl _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold Yl;rewrite Mw;exact D]).
pose proof(YayT w final _ _ _ _ _ Active Rg Rem Debt Stores)as Fields.
exists(reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by(apply WORD_LS;lia);change(w2n(n2w 0:word 64))with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite<-Diff,n2w_w2n;reflexivity].
- destruct(Yc4 _ _ _ _ _ _ Test)as(v&Save&End).
assert(X:eval entry(Op Sub[Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(YbT _ _ _ _ _ _(YdQ entry _ ev 72 G)X Save)as(_&New&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists reg,(bank-amount)%w,debt;split.
+change(YayS v ev reg(bank-amount)%w debt);unfold YayS,Yl.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+rewrite word_sub_w2n by(apply WORD_LS;lia);replace(w2n amount-w2n bank)with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.
Import QKO.
Theorem YbOZ {F} (s t:state 64 F)ev reg bank spill amount ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->YayS s ev reg bank spill ->evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(YbOY s t ev reg bank spill amount ret C Ev A Dom Fields Run)as(r&b&d& (Reg&_&Debt) &Sum&Bank& ->).
destruct Fields as(R&_&S);rewrite(Yaya s ev _ _ R S),(Yaya t ev _ _ Reg Debt).
pose proof(YayJ spill(n2w(w2n amount-w2n bank)))as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End Q3Z.
Module Q3r.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qab.
Import Qcu Qag QbI Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qge Qcf QjK Qea Qbr Qap QbJ.
Import lemmas.
Import QF7 Qcu.
Import Qa4 QUj ProtectedGlobal Q3Z Qa3C QbJ.
Definition YbOa:list N:=[64;72;192].
Definition YbOb:=[strlit "add_sat"].
Example state_charge_writes_checked:List.forallb(YbOV(Ydz YbOb)YbOa)YbOb=true/\ List.forallb(preserves_key(strlit "ev")4)YbOb=true/\ bound_frame_writes(Ydz YbOb)YbOa(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YbOc {F}(s t:state 64 F)ev rec tail amount ret:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
intros M(Ev&Cur&Ch)Geo A Run;pose proof(YaMY s ev M(proj1 Geo))as Dom.
destruct(Yl s ev 64)as[reg]eqn:Reg;destruct(Yl s ev 72)as[bank]eqn:Bank;destruct(Yl s ev 192)as[spill]eqn:Spill.
pose proof(YbOZ s t ev reg bank spill amount ret(proj1 M)Ev A Dom(conj Reg(conj Bank Spill))Run)as Bound.
destruct state_charge_writes_checked as(Calls&Globals&Slots).
assert(Outside:forall addr,(forall i,List.In i YbOa ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(YbOU _ s ev _ _ addr(proj1 M)Ev(YA1 _ _ Globals)(YbOW _ _ Calls)Slots Far)as Safe.
exact(Yh0 _ _ _(proj1 M)Safe(_,s) (reached_root _ _)eq_refl _ _ Run). }
destruct(Yaz6 _ _ _ Geo)as(Room&Head&Older).
assert(Keep:forall a,Yaxv ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i[<-|[<-|[<-|[]]]];apply YWr;try assumption;lia. }
assert(Flag:Ybw t ev 104=Ybw s ev 104).
{ unfold Ybw,Yl;rewrite Outside;[reflexivity|intros i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite !YxH in Eq by lia;lia]. }
assert(Bits:YgL t ev rec=YgL s ev rec).
{ unfold YgL;rewrite Flag;unfold Ybw,Yl;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(Yao _ _(proj1 active_writer_table) (Yh guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Ev|split].
+rewrite(Yao _ _(proj2 active_writer_table) (Yh guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Cur.
+apply(Yay4 s t ev rec _(Yaxv ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YJa t(ev,rec)+Yhk t tail<=YJa s(ev,rec)+Yhk s tail).
rewrite(Y83 s t tail _ Older Keep);unfold YJa;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Q3r.
Module QD7.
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
Import QT QN QaY QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa7 QmZ.
Local Opaque evaluate.
Import Que.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import QtL QF7 QjO Quj QJ Qcs QXI.
Definition Y1u:=discard "state_restore" [Var Local(strlit "csnap")].
Definition YbOd:=match YcH with If _ yes _=>yes|_=>panLang.Skip end.
Definition YbOe:=match YbOd with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YbOf:=match YbOe with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:YcH=If YWV YbOd panLang.Skip/\ YbOd=Dec(strlit "csnap")One(YaXV 96)YbOe/\ YbOe=If(Cmp Equal(YlN 160)(Const(n2w 0)))YbOf Y1u.
Proof. repeat split;reflexivity. Qed.
End QD7.
Module Qa9N.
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
Import QT QN QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QvE Qmx Qaj Qab Qdb Qa5y.
Definition YbOg {F}(p:prog 64):=forall(s t:state 64 F)exn,code s=Yi ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->Yx t=Yx s.
Lemma YbOh {F} p:YmY(fun _=>false)p=true ->@YbOg F p.
Proof. intros Check s t x C E;exact(YgH _ Yh3 _ Check s t _ C E). Qed.
Lemma YbOi {F} key sh e p:@YbOg F p ->@YbOg F(Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Body;injection E as -> <-.
exact(S(set_var key v s)u x C Body).
Qed.
Lemma YbOj {F} g yes q:always_leaves yes=true ->@YEX F yes ->@YbOg F q -> @YbOg F(Seq(If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)eqn:Guard.
- destruct(evaluate(yes,s))as[[r|]u]eqn:Y;[injection E as -> ->;exact(False_rect _(Safe _ _ _ C Y))|exact(False_rect _(YayV _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip)in E;exact(Q s t x C E).
Qed.
Lemma YbOk {F} key sh f es q: (forall(vs:list(panSem.v 64))b ls rt,lookup_code Yi f vs=Some(b,(ls,rt)) ->YmY(fun _=>false)b=true) -> @YbOg F q ->@YbOg F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(YgH _ Yh3 _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(YgH _ Yh3 _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem YbOl {F}:@YbOg F(Yh guestFn_charge_state_gas).
Proof.
apply YbOi,YbOi,YbOj;[reflexivity|apply(YBJ _(@Yn9 F 1));reflexivity|].
apply YbOk.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
- apply YbOj;[reflexivity|apply(YBJ _(@Yn9 F 1));reflexivity|apply YbOh;reflexivity].
Qed.
End Qa9N.
Module Q9u.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX Qap QCu Qaj.
Import list.
Import QQ Qcs QtL QVW QF7 Qa3 Qaj Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qbr Qap QbJ.
Import lemmas.
Import QF7 Qym.
Import ProtectedGlobal Qa3C Qaj QbJ.
Import Q3r Q4e Qa9N QJn.
Definition YbOm state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition YbOn state_fee:=Yh(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP Yi(YbOm state_fee)=Some([(strlit "amount",One)],(YbOn state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition YbOo state_fee(amount:word 64)(normal:bool):N:=if(negb state_fee&&normal)%bool then w2n amount else 0.
Theorem YbOp {F}(s t:state 64 F)state_fee arg amount ev rec tail r:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->eval s arg=Some(ValWord amount) ->evaluate(Y85(YbOm state_fee)arg,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+YbOo state_fee amount(match r with None=>true|_=>false end)<=Yhk s((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold Y85 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_&&_)%bool in E;[|injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0)in E;[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s(strlit "amount")amount).
lazymatch type of E with context[evaluate(YbOn _,?st)]=>change st with en in E end.
destruct(YtL s en ev rec tail eq_refl Ch)as(Ce&We).
assert(Amt:Ya en(strlit "amount")amount)by(unfold en,unary_entry,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(YbOn state_fee,en))as[[o|]v]eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _)in E;[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as<- <-].
assert(Done:YaC v ev rec tail/\Yhk v((ev,rec)::tail)+YbOo state_fee amount true<=Yhk en((ev,rec)::tail)).
{ destruct state_fee.
- destruct(YbOc en v ev rec tail amount out M Ce Place Amt Call)as(Cv&Weight);split;[exact Cv|change(Yhk v((ev,rec)::tail)+0<=Yhk en((ev,rec)::tail));lia].
- destruct(YbNm en v ev rec tail amount out M Ce Place Amt Call)as(Cv&Weight);split;[exact Cv|change(Yhk v((ev,rec)::tail)+w2n amount<=Yhk en((ev,rec)::tail));lia]. }
destruct Done as(Cv&Less);destruct(YtL v(set_locals(locals s)v)ev rec tail eq_refl Cv)as(Ct&Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as<- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:Yx v=Yx en).
{ destruct state_fee;[exact(YbOl en v _(proj1 M)Call)|exact(YbNo en v _ _(proj1 M)Call)]. }
destruct(YtL en(empty_locals v)ev rec tail Same Ce)as(Ct&Wt);split;[exact Ct|destruct state_fee;change(Yhk(empty_locals v) ((ev,rec)::tail)+0<=Yhk s((ev,rec)::tail));lia].
Qed.
End Q9u.
Module Qa9O.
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
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qab.
Local Opaque evaluate.
Import QvI QaH Qaf QG.
Import SourceSemantics.
Import Qag Qcu QbI QcI QbK.
Definition YbOq(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma YbOr {F}(s t:state 64 F)ev rec cap:root_credit s ev rec cap ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") -> (forall a,List.In a(YbOq ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev&Cur&Ch) &Gas).
assert(K:Yl s rec 16=panSem.Word(n2w 0))by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold Yl;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,Ybw,Yl;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma YbOs {F} root(start:state 64 F)site f args ev rec cap:code start=Yi ->YnL f=true -> (forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->forall a,List.In a(YbOq ev rec) ->YfJ p(set_locals ls(dec_clock s))a) ->YcR root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(YN _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in*.
assert(Mem:forall a,List.In a(YbOq ev rec) ->memory t a=memory s a).
{ intros a I;exact(Yh0 p en a Cs(Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run). }
assert(G:forall key,List.forallb(entry_ok key YnL)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yao _ _ Table(p,en)Cs(YCw _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
exact(YbOr s t ev rec cap Credit(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))Mem).
Qed.
End Qa9O.
Module QNl.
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
Import Qea Qam QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr Qab.
Local Opaque evaluate.
Import QvI QaH.
Import SourceSemantics.
Import QaK Qa9O QbX Qea.
Import list.
Import QiB Qib QaO QaK.
Lemma YbOt {F}(s t:state 64 F)ev rec w cap:root_credit s ev rec cap ->Ykn ev rec[] ->Ya s(strlit "snapshot")w ->evaluate(Yrm,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund)))as Cur.
destruct(Ybr _ _ _ _ Run)as(_&G).
destruct(YbT _ _ _ _ _ _(YdQ s _ rec 24 Cur) (W:eval s(Var Local(strlit "snapshot"))=_)Run)as(_&_&AA).
apply(YbOr s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(Yaz6 _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
intros a[<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n)in Eq;rewrite !YxH in Eq by lia;lia.
Qed.
End QNl.
Module Qa9P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2F Qa2E Qa2A Qa20 Qa1a Qa2G QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2D Qa1d Qa2X Qa2E Qa2A Qa2G Qa2W Qa2J.
Lemma YbOu a b ds last:List.length a=8%nat ->List.length b=8%nat ->Yw1 a*Yw1 b<YDw*Yik ->YaRi a b=(ds,last) ->List.length ds=7%nat/\ last<base32/\ Yw1 ds+base32^7*last<2*Yik/\ equivalent(YDw*YaQp(Yw1 ds+base32^7*last)) (Yw1 a*Yw1 b).
Proof.
intros A B Product;unfold YaRi;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YaRN a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms& -> &Len&Small&T).
destruct(YaRO a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:Yw1 a*Yw1 b+Yw1 ms*Yik=YDw*(Yw1 ds+base32^7*last)).
{ apply YaQm;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YaRP;[exact T|exact High]. }
pose proof(YaRQ _ Small)as M;rewrite Len in M;change(Yw1 ms<YDw)in M.
assert(P:2*Yik<YDw)by(vm_compute;reflexivity).
assert(Ubound:Yw1 ds+base32^7*last<2*Yik).
{ assert(Yw1 ms*Yik<YDw*Yik)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
- change YDw with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
- pose proof(f_equal(fun n=>n mod Yik)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=Yw1 ds+base32^7*last)in*;unfold equivalent,YaQp;destruct(N.ltb_spec raw Yik);[symmetry;exact Cong|].
replace(YDw*raw)with(YDw*(raw-Yik)+YDw*Yik)in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem YbOv {F} (s t:state 64 F)a b v:code s=Yi ->YaRY s a b 0 ->List.length a=8%nat ->List.length b=8%nat ->Yw1 a*Yw1 b<YDw*Yik ->evaluate(accumulator,s)=(Some(panSem.Return v),t) ->number v(YaRR a b).
Proof.
intros C Entry A B Product E;pose proof(YaRf 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaRR;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u&Eu&Fu&Rl).
pose proof(YaRh 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z& (_&_&_&Carry&_) &Out&Rh).
assert(Code:code z=Yi)by(rewrite(YaTk _ u z Rh),(YaTk _ s u Rl);exact C).
assert(Calc:YaRi a b=(ds,last))by(unfold YaRi;rewrite L;exact U).
destruct(YbOu a b ds last A B Product Calc)as(Len&Small&_).
destruct(YaRp z ds last Len Small Out Carry)as(raw&V&Num).
rewrite YaPs in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(YaTj z t raw _ v Code V Num E).
Qed.
Theorem YbOw {F} (s t:state 64 F)a b c d e f g h v:let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yi ->Yjg s(strlit "a")xs ->Yjg s(strlit "b")ys ->limbs_value xs*limbs_value ys<YDw*Yik ->evaluate(Yh guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite YaTv in E.
set(st:=setup_state xs ys YaTt s).
assert(Hx:split_digits 8(limbs_value xs)=YaTm xs).
{ rewrite<-YaTo;exact(YaTp _(YaTn xs)). }
assert(Hy:split_digits 8(limbs_value ys)=YaTm ys).
{ rewrite<-YaTo;exact(YaTp _(YaTn ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(YaU0 YaTt accumulator s a b c d e f g h(fun ret=>number ret(YaRR(YaTm xs) (YaTm ys)))YaTz A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(YbOv st u(YaTm xs) (YaTm ys));[unfold st;rewrite YaU3;exact Code|apply YaU4|reflexivity|reflexivity|rewrite !YaTo;exact Product|exact Run].
Qed.
Lemma YbOx a b ds last:YaRi a b=(ds,last) ->YaRR a b=YaQp(Yw1 ds+base32^7*last).
Proof.
unfold YaRi,YaRR;destruct(lower_columns a b 0 8[]0)as[m c];destruct(upper_columns a b m 8 7 c);intros[= <- <-];reflexivity.
Qed.
Local Opaque YaRi YaRR.
Lemma YbOy a b:List.length a=8%nat ->List.length b=8%nat ->Yw1 a*Yw1 b<YDw*Yik ->YaRR a b<Yik/\equivalent(YDw*YaRR a b)(Yw1 a*Yw1 b).
Proof.
intros A B Product;destruct(YaRi a b)as[ds last]eqn:E.
destruct(YbOu _ _ _ _ A B Product E)as(_&_&Bound&Cong).
rewrite(YbOx _ _ _ _ E);split;[|exact Cong].
set(raw:=Yw1 ds+base32^7*last)in*;unfold YaQp;destruct(N.ltb_spec raw Yik);lia.
Qed.
Theorem YbOz a b:a<YDw ->b<YDw ->a*b<YDw*Yik ->bn_mul a b<Yik/\equivalent(YDw*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(YbOy _ _(YaRy 8 a)(YaRy 8 b))as W.
rewrite(split_value 8 a A),(split_value 8 b B)in W;exact(W Product).
Qed.
Lemma YbP0 a b:a<YDw ->b<YDw ->(a<Yik \/b<Yik) ->a*b<YDw*Yik.
Proof. intros A B[R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem YbP1 a b:a<YDw ->b<YDw ->(a<Yik \/b<Yik) ->bn_mul a b<Yik/\equivalent(bn_mul a b)(a*b*YKB).
Proof.
intros A B One;destruct(YbOz a b A B(YbP0 a b A B One))as(Bound&H).
split;[exact Bound|];pose proof(YaS0 _ _ YKB H)as Scaled.
rewrite<-N.mul_assoc,(N.mul_comm(bn_mul a b)YKB),N.mul_assoc in Scaled.
unfold equivalent in*;rewrite<-Scaled,N.Div0.mul_mod.
change((YDw*YKB)mod Yik)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
End Qa9P.
Module Qa9Q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2D Qa2X Qa2A Qa2J Qa9P.
Local Opaque bn_mul.
Theorem YbP2 top lead inv:top<YDw ->lead<YDw ->inv<Yik ->equivalent(inv*lead)1 ->bn_mul(bn_mul top(bn_mul inv Y5A))lead=top mod Yik.
Proof.
intros T L I Unit.
assert(S:Y5A<Yik)by(vm_compute;reflexivity).
pose proof(proj1(YaRz _ _ I S))as IS.
assert(P:Yik<YDw)by(vm_compute;reflexivity).
destruct(YbP1 top(bn_mul inv Y5A)T ltac:(lia) (or_intror IS))as(QS&Inner).
destruct(YbP1 _ _ ltac:(exact(N.lt_trans _ _ _ QS P))L(or_introl QS))as(Reduced&Outer).
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv Y5A))lead)top).
{ eapply eq_trans;[exact Outer|].
pose proof(YaS0 _ _(lead*YKB)Inner)as Q.
replace(bn_mul top(bn_mul inv Y5A)*lead*YKB)with(bn_mul top(bn_mul inv Y5A)*(lead*YKB))by ring.
eapply eq_trans;[exact Q|].
pose proof(YaS0 _ _(top*YKB*lead*YKB) (YaS1 _ _ I S))as C.
replace(top*bn_mul inv Y5A*YKB*(lead*YKB))with(bn_mul inv Y5A*(top*YKB*lead*YKB))by ring.
eapply eq_trans;[exact C|].
replace(inv*Y5A*YKB*(top*YKB*lead*YKB))with((inv*lead)*(Y5A*YKB^3*top))by(change(YKB^3)with(YKB*YKB*YKB);ring).
eapply eq_trans;[exact(YaS0 _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(YaS0(Y5A*YKB^3)1 top ltac:(vm_compute;reflexivity))as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.
Definition YbP3 top:=top-top mod Yik.
Lemma YbP4 top:YbP3 top=(top/Yik)*Yik.
Proof.
unfold YbP3;pose proof(N.div_mod top Yik ltac:(vm_compute;discriminate));nia.
Qed.
Lemma YbP5 top:YbP3(YbP3 top)=YbP3 top.
Proof.
unfold YbP3 at 1;rewrite YbP4,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma YbP6 top inverse:top<YDw ->inverse<Yik ->top mod Yik=0 ->bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:Yik<YDw)by(vm_compute;reflexivity).
destruct(YbP1 top inverse T ltac:(lia) (or_intror I))as(B&E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite(N.Div0.mul_mod top inverse Yik),Z in E;exact E.
Qed.
End Qa9Q.
Module Qa9R.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2D Qa2X Qa2A Qa2J Qa9P Qa2Y.
Local Opaque bn_mul.
Import Qa9Q Qa1b.
Lemma YbP7 v n:number v n ->n<YDw.
Proof. intros(a&b&c&d&_& <-);exact(YaLT[a;b;c;d]). Qed.
Lemma YbP8:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_mul,YhN)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yh guestFn_fq_mul.
Lemma YbP9 {F} (s t:state 64 F)q b pc ls sh v av bv:number av q ->number bv b ->(q<Yik \/b<Yik) ->code s=Yi ->lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(YbP0 _ _(YbP7 _ _ A)(YbP7 _ _ B)One)as Product.
destruct A as(a1&a2&a3&a4& -> & <-);destruct B as(b1&b2&b3&b4& -> & <-).
unfold lookup_code in L;rewrite C,YbP8 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
eapply(YbOw entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem YbPA lead top inverse:YaU7 lead inverse ->top<YDw ->lead<YDw ->exists k,number inverse k/\k<Yik/\bn_mul(bn_mul top k)lead=top mod Yik/\ bn_mul(YbP3 top)k=0.
Proof.
intros(x& (X&Inv) &Value)T L;exists(bn_mul x Y5A);split;[exact Value|].
assert(K:bn_mul x Y5A<Yik)by(exact(proj1(YaRz x Y5A X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply YbP2;try assumption;rewrite N.mul_comm;exact Inv|]].
apply YbP6;[unfold YbP3;lia|exact K|rewrite YbP4;apply N.Div0.mod_mul].
Qed.
End Qa9R.
Module Qa9S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QfR QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QfR Qa1y Qa20 Qa2K Qa2J Qa2O QaZ Qa2Q QfV Qaj QaC Qa2T QhC Qdb Qa7 Qa2g Qa2U Qa2Z Qa2h Qa9R Qa9P.
Lemma YbPB {F} (s t:state 64 F)x y v:code s=Yi ->Yqb s(strlit "a")x ->Yqb s(strlit "b")y ->y<Yik ->evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(Y6H x y Yik).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y)as[Less|Ge].
- apply(YaUq s t x y v C X Y ltac:(lia)B Run).
- unfold Y6H;replace(x<? y)with false by(symmetry;apply N.ltb_ge;exact Ge).
exact(YaSj s t x y v C X Y Ge Run).
Qed.
Theorem YbPC {F} (s t:state 64 F)x y base shift i:code s=Yi ->Yqb s(strlit "ai")x ->Yqb s(strlit "p")y ->y<Yik ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->shift+i<13 ->evaluate(YaTT,s)=(None,t) ->Yxc t base(shift+i) (Y6H x y Yik).
Proof.
intros C(av&A&An) (pv&P&Pn)Yb Base Sh Id Bound E.
destruct(Ya5 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya5 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMP _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",YhN);(strlit "b",YhN)],(Yh guestFn_fq_sub,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y6H x y Yik))by(apply(YbPB entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTQ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTU;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@YgH F _ Yh3 YaTS eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(Y4t z t);[exact(f_equal fst End)|exact(YaUr mid z YaTQ(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YbPD {F} (s t:state 64 F)dst src shift i quotient lead top:code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->Yqb s(strlit "q")quotient ->Yxc s src i lead ->Yxc s dst(shift+i)top ->quotient<Yik ->shift+i<13 ->evaluate(snd YMG,s)=(None,t) ->Yxc t dst(shift+i) (Y6H top(bn_mul quotient lead)Yik).
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Bound Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUA s YaTI src i lead bi);[|exact Lead|exact Read].
unfold YaTI;rewrite(Yvy _ _ _ _ _ 32 B I);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YbP9 sb z quotient lead p ls sh prod q bi Qn Bi(or_introl Qb)C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(Yd3 _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUA sp YaTQ dst(shift+i)top ai(YaTU sp dst shift i Da Ss Ii));[apply(Y4t s);assumption|exact Ai]. }
change(Yxc fin dst(shift+i) (Y6H top(bn_mul quotient lead)Yik)).
apply(YbPC sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact(proj1(YbP1 quotient lead(YbP7 _ _ Qn) (YbP7 _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
End Qa9S.
Module Qa9T.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa1a QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2K Qa2J Qa2O QvM Qa2T Qa7 Qa2Z Qa2c Qa2a Qa9P Qa9S Qa1b.
Import Logic.Classical_Pred_Type.
Lemma YbPE(xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
Proof.
revert ys;induction xs as[|a xs IH];intros[|b ys]Size Eq;try discriminate Size;[reflexivity|].
cbn[limbs_value]in Eq.
assert(A:=w2n_lt a);assert(B:=w2n_lt b);change(dimword 64)with 18446744073709551616 in A,B.
assert(W:w2n a=w2n b).
{ pose proof(f_equal(fun n=>n mod 18446744073709551616)Eq)as M;cbn beta in M.
rewrite !(N.mul_comm 18446744073709551616),!N.Div0.mod_add in M;rewrite !N.mod_small in M by assumption;exact M. }
assert(a=b)by(rewrite<-(n2w_w2n a),<-(n2w_w2n b);rewrite W;reflexivity).
f_equal;[assumption|apply IH;[injection Size;auto|lia]].
Qed.
Lemma YbPF {F} (s t:state 64 F)base i x:Yxc s base i x ->Yxc t base i x ->forall k,k<4 ->Yvj t base i k=Yvj s base i k.
Proof.
intros(a&b&c&d&V&A&B&C&D)(e&f&g&h&U&E&G&H&I).
pose proof(YbPE[a;b;c;d] [e;f;g;h]eq_refl(eq_trans V(eq_sym U)))as L.
injection L as<- <- <- <-;intros k K;assert(Cases:k=0 \/k=1 \/k=2 \/k=3)by lia;destruct Cases as[->|[->|[->| ->]]];congruence.
Qed.
Lemma YbPG b:b<YDw ->bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<Yik)by(vm_compute;reflexivity).
destruct(YbP1 0 b ltac:(vm_compute;reflexivity)B(or_introl Z))as(Bound&E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem YbPH {F} (s t:state 64 F)dst src shift i lead top:division_args s dst src shift 0 ->Ya s(strlit "i") (n2w i) ->Yxc s src i lead ->Yxc s dst(shift+i)top ->shift+i<13 ->evaluate(snd YMG,s)=(None,t) ->memory t=memory s.
Proof.
intros(Code&A&B&Sh&Q)I Lead Top Cap Run.
assert(L:lead<YDw).
{ destruct Lead as(a&b&c&d& <- &_);exact(YaLT[a;b;c;d]). }
pose proof(YbPD s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity)Cap Run)as Updated.
rewrite(YbPG _ L)in Updated;unfold Y6H in Updated.
replace(top<? 0)with false in Updated by(symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec(YaUE dst addr(shift+i)))as[Out|Inside].
- exact(YaUG s t dst shift i Code A Sh I Run addr Out).
- unfold YaUE in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as[k K].
assert(Kb:k<4)by(apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w)by(apply NNPP;intro N;apply K;auto).
subst addr;exact(YbPF s t dst(shift+i)top Top Updated k Kb).
Qed.
End Qa9T.
Module Qa9U.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2K Qa2J Qa2O QvM Qa2T Qa7 Qa2Z Qa2c Qa2a Qa2b Qa9S Qa1b.
Import Logic.Classical_Pred_Type.
Definition YbPI {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=division_args s dst src shift q/\ Yxc s src n lead/\ (if i<=?n then Yxc s dst(shift+n)top else Yxc s dst(shift+n) (Y6H top(bn_mul q lead)Yik)) /\ forall j k,shift+n<j<13 ->k<4 ->Yvj s dst j k=Yvj orig dst j k.
Lemma YbPJ {F} (orig s t:state 64 F)dst src shift n q lead top i:shift+n<13 ->YCy dst src ->q<Yik ->i<=n ->Ya s(strlit "i") (n2w i) ->YbPI orig dst src shift n q lead top i s ->evaluate(snd YMG,dec_clock s)=(None,t) ->YbPI orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q Active I(Args&Src&Top&High)Run.
pose proof(YaUU _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C&A&B&Sh&Qn).
pose proof(YaUG(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YaUT s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+destruct(N.leb_spec(i+1)n)as[Earlier|Last].
*apply(YaUT s);[intros k K;apply Frame,YaUR;lia|exact Top].
*assert(i=n)by lia;subst i;exact(YbPD(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+intros j k J K;rewrite<- (High j k J K);apply Frame,YaUR;lia.
Qed.
Theorem YbPK {F} (s t:state 64 F)dst src shift n q lead top ret:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->Yxc s src n lead ->Yxc s dst(shift+n)top ->shift+n<13 ->YCy dst src ->q<Yik ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->Yxc t dst(shift+n) (Y6H top(bn_mul q lead)Yik) /\ (forall j k,shift+n<j<13 ->k<4 ->Yvj t dst j k=Yvj s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set(P:=YbPI s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YbPI;destruct Args as(C&A&B&Sh&v&V&Val).
split;[unfold division_args,Ya,Yqb;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YaUQ n P s t ret ltac:(lia)D Start(fun i u v=>YbPJ s u v dst src shift n q lead top i Cap Disjoint Q)E)as(last&Post&Mem).
destruct Post as(_&_&Zero&High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
split;[exact(Y4t last t _ _ _ Mem Zero)|unfold Yvj in*;rewrite Mem;exact High].
Qed.
End Qa9U.
Module Qa9V.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2X Qa2Z Qa7 Qf0 Qa0b.
Import byte alignment.
Import QNe QNw.
Import QNf Qa9T Qa1b.
Lemma YbPL {F} (s:state 64 F)base j x:Yxc s base j x -> (Y26 s base j<->x=0).
Proof.
intros(a&b&c&d&V&A&B&C&D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=YbPE[a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0]eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/k=1 \/k=2 \/k=3)by lia;destruct Cases as[->|[->|[->| ->]]];assumption.
Qed.
Lemma YbPM {F} (s t:state 64 F)base d v x:d<13 ->Yxc s base d x ->YZI s base(d+1) ->YaVF s base v ->memory t=memory s -> (x=0/\ Y2Y t base d v) \/ (x<>0/\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(YbPL s base d x Slot)as Empty.
destruct(N.eq_dec x 0)as[Z|NZ].
- left;split;[exact Z|apply(YaVJ s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j)as[<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~Y26 s base d)by(intro H;apply NZ;apply Empty;exact H).
destruct K as[(V&All)|(j&Bound& -> &Nonzero&Tail)].
+exfalso;apply Full;intros k Kb;apply All;lia.
+assert(j=d)by(destruct(N.lt_trichotomy j d)as[Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
Qed.
End Qa9V.
Module Qa9W.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa23 QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2K Qa2J Qa2O QaZ QvM Qa2X Qa2Z Qa7 Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe.
Import QNf Qa9U Qa9Q Qa1b Qa9V.
Theorem YbPN {F} (s t:state 64 F)dst src d n q lead top:code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->Yqb s(strlit "cf")q ->Yxc s src n lead ->Yxc s dst d top ->YCy dst src ->YAD s dst ->q<Yik ->bn_mul q lead=top mod Yik ->YZI s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->exists v,locals t=locals s|+ (strlit "d0",v) /\Yxc t src n lead/\ Yxc t dst d(YbP3 top) /\ YZI t dst(d+1) /\ ((YbP3 top=0/\Y2Y t dst d v) \/ (YbP3 top<>0/\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(Ya5 _ _ _ _ E)as(u&Sub&Deg).
destruct(YaVI s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent&fin&ret&Args&Db&Me&Run&Mu&Loc).
assert(Sum:d-n+n=d)by lia.
assert(Lead':Yxc ent src n lead)by(apply(Y4t s);assumption).
assert(Top':Yxc ent dst(d-n+n)top)by(rewrite Sum;apply(Y4t s);assumption).
destruct(YbPK ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q Run)as(Val&Above).
rewrite Sum,Product in Val;unfold Y6H in Val;replace(top<? top mod Yik)with false in Val by(symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:YZI u dst(d+1)).
{ intros j k J K;unfold Yvj;rewrite Mu;change(Yvj fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold Yvj;rewrite Me;apply High;lia. }
assert(Lfin:Yxc fin src n lead).
{ apply(YaUT ent);[|exact Lead'];intros k K;apply(YaVD ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:YAD u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YAD in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVG u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
assert(U:Yxc u dst d(YbP3 top))by(apply(Y4t fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(Y4t fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(Y4t u);assumption|split;[unfold YZI,Yvj in*;rewrite Mt;exact HighU|]].
exact(YbPM u t dst d v _(proj2 Bound)U HighU Know Mt).
Qed.
End Qa9W.
Module Qa9X.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2J Qa2O QaZ QvM QfV QaC QhC Qa2Y Qa2X Qa2Z Qa7 Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe.
Import QNf QaO Qa9Q Qa9R Qa9P Qa1b Qa9W QNg.
Theorem YbPO {F} (s t:state 64 F)dst src qbase d n lead top inverse:code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->FLOOKUP(locals s)(strlit "linv")=Some inverse ->YaU7 lead inverse ->n<=d<13 ->Yxc s src n lead ->Yxc s dst d top ->YCy dst src ->YCy qbase dst ->YCy qbase src ->YAD s dst ->YZI s dst(d+1) ->evaluate(division_iteration,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ Yxc t src n lead/\Yxc t dst d(YbP3 top) /\YZI t dst(d+1) /\ ((YbP3 top=0/\Y2Y t dst d v) \/ (YbP3 top<>0/\v=ValWord(n2w d))) /\ exists k,number inverse k/\ bn_mul(YbP3 top)k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<YDw)by(destruct Lead as(a&b&c&e& <- &_);exact(YaLT[a;b;c;e])).
assert(T:top<YDw)by(destruct Top as(a&b&c&e& <- &_);exact(YaLT[a;b;c;e])).
destruct(YbPA lead top inverse Inv T L)as(x&X&Xb&Cancel&Stuck).
destruct(Yd3 _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUA s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yvy _ _ _ _ _ 32 D D0);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as<-.
pose proof(YbP9 st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qbase/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Same:forall base,YCy qbase base ->YaVO s mid base).
{ intros base Ab j k J K;rewrite(YaVR sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold Yvj;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaO.Ybr _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YAD mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold YAD in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ Yqb mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,Yqb;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
destruct(YbPN mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn(YaUT s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead) (YaUT s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)Apart Ac(proj1(YbP1 top x T(YbP7 _ _ X) (or_intror Xb)))Cancel(YaVQ s mid dst(d+1) (Same dst Qd)High)End)as(v&Loc&Lf&Vf&Hf&Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn[YcX set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa9X.
Module Qa9Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2Y Qa2X Qa2Z Qa7 QaN QcL Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe.
Import Qa9Q Qa1b QNg Qa3Z Qa9X.
Definition YbPP {F} (s:state 64 F)dst src qb d n lead top inverse:=code s=Yi/\Ya s(strlit "r0")dst/\Ya s(strlit "r1")src/\ Ya s(strlit "q")qb/\Ya s(strlit "d0") (n2w d) /\Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse/\Yxc s src n lead/\Yxc s dst d top/\ YAD s dst/\YZI s dst(d+1).
Theorem YbPQ {F} (s t:state 64 F)dst src qb d n lead top inverse:n<=d<13 ->YaU7 lead inverse ->YCy dst src ->YCy qb dst ->YCy qb src ->YbP3 top=top ->top<>0 ->YbPP s dst src qb d n lead top inverse ->evaluate(While YT4 division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s)as fuel eqn:Fuel;revert s Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YajB s d n ltac:(lia)ltac:(lia)D0 D1)in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound))in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(YiM division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YbPO(dec_clock s)u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)as(v&D0' &Lead' &Top' &High' &Cases&_).
rewrite Fixed in Top',Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u eq_refl);[|exact E].
unfold YbPP;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with|- Ya _(strlit "d0")_/\ _=>split;[exact D0'|] | |- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybg key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybg(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YAD in*;rewrite Dom;exact Access.
Qed.
End Qa9Y.
Module Qa9Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2Y Qa2X Qa2Z Qa7 QaN Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe.
Import QNf Qa9Q Qa1b QNg Qa9X Qa9Y.
Theorem YbPR {F} (s t final:state 64 F)dst src qb d n lead top inverse:n<=d<13 ->YaU7 lead inverse ->YCy dst src ->YCy qb dst ->YCy qb src ->YbPP s dst src qb d n lead top inverse ->evaluate(division_iteration,dec_clock s)=(None,t) ->evaluate(While YT4 division_iteration,t)=(None,final) ->exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\Y2Y t dst d v/\ Yxc t src n lead/\Yxc t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)Run Tail.
destruct(YbPO(dec_clock s)t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)as(v&D0' &Lead' &Top' &High' &Cases&_).
destruct Cases as[[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(YbPQ t final dst src qb d n lead(YbP3 top)inverse Bound Inv Apart Qd Qs(YbP5 top)NZ);[|exact Tail].
unfold YbPP;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with|- Ya _(strlit "d0")_/\ _=>split;[exact D0'|] | |- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybg key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybg(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YAD in*;rewrite Dom;exact Access.
Qed.
End Qa9Z.
Module Qa9a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa1a QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2X Qa2Z Qa7 Qf0 Qa0b.
Import byte alignment.
Import QNe QNw.
Import Qa1b QQ.
Definition YbPS {F} (s:state 64 F)dst src qb n lead inverse:=mapped s/\ Ya s(strlit "r0")dst/\ Ya s(strlit "r1")src/\ Ya s(strlit "q")qb/\ Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse/\ Yxc s src n lead/\ YAD s dst.
Lemma YbPT {F} (s:state 64 F)base d:exists top,Yxc s base d top.
Proof.
exists(limbs_value[YaUw s base d 0;YaUw s base d 1;YaUw s base d 2;YaUw s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply YaV0].
Qed.
End Qa9a.
Module Qa9b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2Y Qa2X Qa7 QaN QcL Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe.
Import QNf Qa1b QNg Qa3Z Qa9Y Qa9Z QQ Qa9a.
Theorem YbPU {F} (s t:state 64 F)dst src qb n lead inverse value:n<13 ->YaU7 lead inverse ->YCy dst src ->YCy qb dst ->YCy qb src ->YbPS s dst src qb n lead inverse ->FLOOKUP(locals s)(strlit "d0")=Some value ->Y2Y s dst 13 value ->evaluate(While YT4 division_iteration,s)=(None,t) ->YbPS t dst src qb n lead inverse/\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ Y2Y t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M&D&S&Q&D1&LX&Lead&Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> &Zero)|(d&Db& -> &NZ&High)].
- rewrite(YajC s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite(YajB s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(YiM division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YbPT s dst d)as(top&Top).
assert(Context:YbPP s dst src qb d n lead top inverse)by(unfold YbPP;repeat first[assumption|exact(proj1 M)|split]).
destruct(YbPR s u t dst src qb d n lead top inverse(conj Active Db)Inv Apart Qd Qs Context Run E)as(v&V&Next&Lu&Cleared).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(YajA u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YI _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybg key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybg(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_);unfold YAD;rewrite Dom;exact Ac.
Qed.
End Qa9b.
Module Qa9c.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QvM QNe QNw QNf QNg.
Open Scope N_scope.
Import Ast.
Import QJ Qa3a Qa3V QQ QaM.
Import extra.
Import Qa68 Qa3V Qa3a Qa2Y Qa2c QfV QhC Qa2Z QfR Qa2X QkO Qa20 Qa7.
Import lemmas.
Import Qa6T Qa9a.
Definition YbPV {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,n<13/\YaU7 lead inv/\YCy a b/\YCy qb a/\YCy qb b/\ YbPS s a b qb n lead inv/\FLOOKUP(locals s)(strlit "d0")=Some v/\Y2Y s a 13 v/\ Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\ w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YNt tmp a.
Definition YbPW {F} (s:state 64 F)n:=exists a b qb x y tmp lead v,mapped s/\Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\ Ya s(strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v/\Y2Y s a 13 v/\ n<13/\0<lead/\Yxc s b n lead/\ YAD s a/\YCy a b/\YCy qb a/\YCy qb b/\ Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\ w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YNt tmp a.
Lemma YbPX {F} (s u:state 64 F)n:YbPW s n ->caller_path Yazr YNp u Yb3f s ->YbPV u n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Path.
unfold Yb3f in Path;inversion Path;subst.
unfold Yb3e in H7;inversion H7;subst.
pose proof(Yb3h _ _ _ _ _ H14 eq_refl)as Same;subst u.
assert(Num:number v0 lead).
{ apply(YaUA s(indexed_address(strlit "r1")(strlit "d1")32)b n lead v0);[rewrite(Yvy _ _ _ _ _ 32 B D1);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
pose proof(proj1 M)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=Some([(strlit "a",YhN)],(Yh guestFn_fq_inv,YhN)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s))with(code s)in Look;rewrite Code,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set(entry:=st)in H11 end.
assert(Answer:YaU7 lead v1)by(apply(YaU8 entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s)by(exact(f_equal fst(@YVf F _(Yt3 9)_ inverse_data entry mid _ Code H11))).
set(u:=set_var(strlit "linv")v1(set_locals(locals(set_var(strlit "lead")v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u)by exact(YI _ _ _ _ H11(M:mapped entry)).
assert(Cells:forall base,YaVO s u base).
{ intros base j k J K;unfold Yvj;change(memory u)with(memory mid);rewrite Mem;reflexivity. }
assert(Degree':Y2Y u a 13 v).
{ unfold Y2Y,YZI,Y26,Yvj in Degree|-*;change(memory u)with(memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold YbPS;split;[exact UM|];unfold Ya;repeat first[solve[unfold YAD;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact(Y4t s u b n lead Mem Slot)|apply(YaVP s u _(Cells _));assumption|unfold YAD in*;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold Ya;repeat first[split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qa9c.
Module Qa9d.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QvM QNe QNw QNg.
Open Scope N_scope.
Import Ast.
Import QJ Qa3a Qa3c Qa3V QQ QaM.
Import extra.
Import Qa68 Qa3V Qa3a Qa2c Qa2Z Qa2X QkO Qa7.
Import lemmas.
Import Qa6U Qa6V.
Import alignment.
Import Qa9c Qa9a Qa6W.
Lemma YbPY {F} (s t:state 64 F)n:YbPW s n -> (forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YNt qb a/\YNt qb b) ->evaluate(Yb3j,s)=(None,t) ->YbPW t n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Layout E.
destruct(Layout a b qb A B Q)as(Align&Room&Br&Sa&Sb).
destruct(Yb3l _ _ qb(proj1 M)Q Align Room E)as(Loc&Cells).
pose proof(Cells a Ar Sa)as Ca;pose proof(Cells b Br Sb)as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(YI _ _ _ _ E M)|].
unfold Ya in*;rewrite Loc.
repeat first[assumption|exact(Yb3m s t a 13 v ltac:(lia)Ca Degree)|exact(YaUT s t b n lead(fun k K=>Cb n k N K)Slot)|solve[unfold YAD;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma YbPZ {F} (s u:state 64 F)n:YbPW s n -> (forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YNt qb a/\YNt qb b) ->caller_path Yazr YNp u Yb3k s ->YbPV u n.
Proof.
intros Data Layout Path;unfold Yb3k in Path;inversion Path;subst.
eapply YbPX;[eapply YbPY;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition YbPa {F} (s:state 64 F):=exists a b qb x y tmp,Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\ Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\ YAD s a/\YAD s b/\ aligned 3 qb/\w2n qb+416<=dimword 64/\w2n a+416<dimword 64/\w2n b+416<dimword 64/\ w2n tmp+416<dimword 64/\YNt qb a/\YNt qb b/\YNt a b/\YNt tmp a.
Local Opaque YGy YNp Yb3k Yb3s Yi evaluate.
Theorem YbPb {F} (s u:state 64 F):mapped s ->YbPa s ->caller_path Yazr YNp u YGy s ->exists n,YbPV u n.
Proof.
intros M(a&b&qb&x&y&tmp&A&B&Q&X&Y&T&Aa&Ab&Align&Rq&Ar&Br&Tr&Qa&Qb&Apart&Sep)Path.
rewrite pass_scan_shape in Path.
destruct(Yb3q _ _ _ _ _ b M B Ab Path)as(d1&s1&Guard&Deg1&Mem1&Dom1&Loc1&M1).
destruct(Yb09 _ _ Guard)as(G&Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1)by(rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as[[Zero _]|(n&Small& -> &NZ&_)].
{ rewrite Zero in Have1;contradiction(Yb3t _ _ Have1 G). }
assert(A1:Ya s1(strlit "r0")a)by(unfold Ya;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:YAD s1 a)by(unfold YAD;rewrite Dom1;exact Aa).
destruct(Yb3q _ _ _ _ _ a M1 A1 Ac1 Tail)as(v&st&Rest&Degree&Mem&Dom&Loc&Map).
assert(Data:memory st=memory s)by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:Ya st(strlit "q")qb)by(unfold Ya;rewrite Keys by discriminate;exact Q).
assert(Ast:Ya st(strlit "r0")a)by(unfold Ya;rewrite Keys by discriminate;exact A).
assert(Bst:Ya st(strlit "r1")b)by(unfold Ya;rewrite Keys by discriminate;exact B).
exists n;eapply YbPZ;[| |exact Rest].
- destruct(YbPT s b n)as(lead&Slot).
assert(Pos:0<lead)by(destruct(N.eq_dec lead 0);[exfalso;exact(NZ(proj2(YaV7 _ _ _ _ Slot)e))|lia]).
assert(Cells:forall base,YaVO s st base)by(intros base j k J K;unfold Yvj;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(Yb3m s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold Yvj;rewrite Mem;reflexivity))Degree)|].
assert(Access:YAD st a)by(unfold YAD;rewrite Dom,Dom1;exact Aa).
repeat first[assumption|exact(Y4t s st b n lead Data Slot)|solve[apply YaUS;unfold YNt in*;lia]|solve[unfold Ya;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold Ya in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as<-;injection B' as<-;injection Q' as<-;auto.
Qed.
End Qa9d.
Module Qa9e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2O Qa2T Qa7 Qa2Z Qa2c Qa2b Qa1b.
Import Logic.Classical_Pred_Type.
Import Qa9T.
Theorem YbPc {F} (s t:state 64 F)dst src shift n ret:division_args s dst src shift 0 ->Ya s(strlit "db") (n2w n) ->shift+n<13 -> (forall i,i<=n ->exists a b,Yxc s src i a/\ Yxc s dst(shift+i)b) ->evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift 0/\ memory u=memory s).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ split;[|reflexivity];destruct Args as(C&A&B&Sh&v&V&Val).
unfold division_args,Yqb,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YMG,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I[Ar Mem]Body;split;[exact(YaUU _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active)as(a&b&Src&Dst).
transitivity(memory u);[|exact Mem].
exact(YbPH(dec_clock u)v dst src shift i a b Ar I(Y4t s(dec_clock u)src i a Mem Src) (Y4t s(dec_clock u)dst(shift+i)b Mem Dst)ltac:(lia)Body). }
destruct(YaUQ n P s t ret ltac:(lia)Db Start Step Run)as(last& [_ Preserved] &End).
exact(eq_trans End Preserved).
Qed.
End Qa9e.
Module Qa9f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2O QaZ QvM Qa2X Qa2Z Qa7 Qf0 Qa0b.
Import byte alignment.
Import QNe QNw.
Import QNf Qa1b Qa9V Qa9a Qa9e.
Lemma YbPd {F} (s t:state 64 F)dst src d n:code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->Yqb s(strlit "cf")0 ->YAD s dst -> ~Y26 s dst d ->YZI s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->memory t=memory s/\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(Ya5 _ _ _ _ End)as(u&Sub&Deg).
destruct(YaVI s u dst src d n 0 C D S D0 D1(proj1 Bounds)Q Sub)as(ent&fin&ret&Args&Db&Me&R&Mu&Loc).
assert(P:memory fin=memory ent).
{ apply(YbPc ent fin dst src(d-n)n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(YbPT ent src j)as[a A];destruct(YbPT ent dst(d-n+j))as[b B];exists a,b;auto. }
assert(M:memory u=memory s)by(rewrite Mu,P,Me;reflexivity).
assert(Au:YAD u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YAD in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVG u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(YbPT s dst d)as[x X];assert(Xu:Yxc u dst d x)by(apply(Y4t s);assumption).
assert(HighU:YZI u dst(d+1))by(unfold YZI,Yvj in*;rewrite M;exact High).
destruct(YbPM u t dst d v x(proj2 Bounds)Xu HighU Know Mt)as[[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(YaV7 s dst d x X)Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qa9f.
Module Qa9g.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.
Import Qab.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition YbPe {F} (p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition YbPf {F} f:=forall(vs:list(v 64))pc ls sh,lookup_code Yi f vs=Some(pc,(ls,sh)) ->@YbPe F pc.
Definition YbPg {F} allow:=forall f,allow f=true ->@YbPf F f.
Definition YbPh(p:prog 64):=match p with|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate Yi.
Lemma YbPi {F} p:YbPh p=true ->@YbPe F p.
Proof.
destruct p;intro H;cbn[YbPh]in H;try discriminate H;try match type of H with(match ?k with Local=>_|Global=>_ end)=_=>destruct k;try discriminate H end;intros s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check(allow:mlstring->bool) (p:prog 64) :=match p with|panLang.Primitive _ _ _=>true|panLang.Call(Some(None,None))f _|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f|Seq p q|If _ p q=>ambient_check allow p&&ambient_check allow q|Dec _ _ _ p|While _ p=>ambient_check allow p|DecCall _ _ f _ p=>allow f&&ambient_check allow p|_=>YbPh p end.
Lemma YbPj {F} allow(env:@YbPg F allow)p:ambient_check allow p=true -> @YbPe F p.
Proof.
induction p;try solve[apply YbPi].
all:cbn[ambient_check];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;exact(IHp A(set_locals _ st)_ _ C B).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:B;pose proof(IHp1 P _ _ _ C B)as D;destruct o;[injection E as<- <-;exact D|].
rewrite(IHp2 Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E);exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[exact(IHp1 P _ _ _ C E)|exact(IHp2 Q _ _ _ C E)].
- exact(@Ya8f F _ ambient _ _(IHp A)_ _ _ C E).
- destruct o as[[[[kind key]|] [handler|]]|];try destruct kind;try discriminate A.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
all:rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
all:destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ A _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as D.
all:destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact D].
all:destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;exact D.
- apply Bool.andb_true_iff in A as[P Q];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0);[injection E as<- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(env _ P _ _ _ _ L(set_locals ls(dec_clock st))_ _ C B)as D.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact D].
destruct(_&&_)%bool;[|injection E as<- <-;exact D];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
exact(eq_trans(IHp Q(set_var m v(set_locals(locals st)u))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Y)D).
Qed.
Fixpoint ambient_routine(depth:nat)name:=match depth with O=>false|S k=>match FLOOKUP Yi name with|Some(_,(p,_))=>ambient_check(ambient_routine k)p|None=>false end end.
Theorem YbPk {F} k: @YbPg F(ambient_routine k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[ambient_routine]in Safe.
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exact(YbPj _ IH _ Safe).
Qed.
Import QNg.
Lemma YbPl {F}:@YbPe F division_iteration.
Proof. apply(YbPj _(YbPk 10));vm_compute;reflexivity. Qed.
End Qa9g.
Module Qa9h.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1f Qa1y Qa20 Qa2O QvM Qa2X Qa2Z Qa7 Qf0 Qa0b.
Import byte alignment.
Import Qa2h QNw.
Import Qa1b QNg Qa9g.
Lemma YbPm {F} (s t:state 64 F)qb d n cf:Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->evaluate(panLang.Store YaVN(Var Local(strlit "cf")),s)=(None,t) ->Yxc t qb(d-n)0/\ (Y26 s qb(d-n) ->memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVN=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn[YaVN YaVM eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(YaUr s t YaVN(Var Local(strlit "cf"))qb(d-n)0 cf ltac:(lia)At V Num Store)|intro Empty].
destruct Num as(a&b&c&e& -> &Val);pose proof(YaMF a b c e Val)as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(YaSm s t YaVN(Var Local(strlit "cf"))qb _ _ _ _ _ At V Store addr).
set(slot:=d-n)in*;cbn[limb_writes written_value];repeat rewrite<-N.add_assoc.
pose proof(Empty 0 ltac:(lia))as A;pose proof(Empty 1 ltac:(lia))as B;pose proof(Empty 2 ltac:(lia))as C;pose proof(Empty 3 ltac:(lia))as H.
unfold Yvj in A,B,C,H;rewrite N.add_0_r in A;change(8*1)with 8 in B;change(8*2)with 16 in C;change(8*3)with 24 in H.
repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma YbPn {F} p(s t:state 64 F):@YbPe F p ->code s=Yi ->evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run)as Ambient;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&Sh&Be&E&Base&Struct&Code&_).
destruct s,t;unfold ambient in Ambient;cbn in*;injection Ambient;intros;subst;reflexivity.
Qed.
End Qa9h.
Module Qa9i.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A Qa20 QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa20 Qa2J Qa2O QaZ QvM QfV QaC QhC Qa2Y Qa2X Qa2Z Qa7 Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe QNw.
Import QaO Qa9Q Qa9R Qa1b QNg Qa9Y Qa9f Qa9h QsX Qa9g.
Theorem YbPo {F} (s t:state 64 F)dst src qb d n lead top inverse:YbPP s dst src qb d n lead top inverse ->n<=d<13 ->YaU7 lead inverse ->YCy qb dst ->YbP3 top=top ->top<>0 ->evaluate(division_iteration,s)=(None,t) ->Y26 t qb(d-n) /\ (Y26 s qb(d-n) ->t=set_clock(clock t)s).
Proof.
intros(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<YDw)by(destruct Lead as(a&b&c&e& <- &_);exact(YaLT[a;b;c;e])).
assert(T:top<YDw)by(destruct Top as(a&b&c&e& <- &_);exact(YaLT[a;b;c;e])).
destruct(YbPA lead top inverse Inv T L)as(x&X&Xb&Cancel&Stuck);rewrite Fixed in Stuck.
destruct(Yd3 _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUA s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yvy _ _ _ _ _ 32 D D0);unfold Yg1;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhn _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as<-.
pose proof(YbP9 st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSp F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya5 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qb/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Saved:=YbPm sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite<-Stuck;exact Cf)Store).
assert(Same:forall base,YCy qb base ->YaVO s mid base).
{ intros base Ab j k J K;rewrite(YaVR sc mid qb d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold Yvj;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaO.Ybr _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YAD mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold YAD in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ Yqb mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,Yqb;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
assert(Mn0:Yqb mid(strlit "cf")0)by(rewrite<-Stuck;exact Mn).
assert(Tmid:Yxc mid dst d top)by(exact(YaUT s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)).
destruct(YbPd mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac ltac:(intro Z;apply NZ;apply(YaV7 mid dst d top Tmid);exact Z) (YaVQ s mid dst(d+1) (Same dst Qd)High)End)as[SameMem SameLoc].
destruct Saved as[Cleared Id];split.
- apply(proj2(YaV7 _ _ _ _(Y4t mid fin qb(d-n)0 SameMem Cleared)));reflexivity.
- intro Empty;apply(YbPn division_iteration s _ YbPl C Original).
+apply(YaXn(strlit "top")tv);apply(YaXn(strlit "cf")cf);rewrite SameLoc,Lm;reflexivity.
+change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold Y26,Yvj in*;cbn[sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
End Qa9i.
Module Qa9j.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QU.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2A QN QT QkO Qa1x.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa1y Qa2O Qa2Y Qa2X Qa2Z Qa7 QaN QcL Qf0 Qa2c Qa0b.
Import byte alignment.
Import QNe QNw.
Import Qa9Q Qa1b QNg Qa9X Qa9a Qa9Y Qa9i Qbn Qao Qay QbT QQ Qew Qa3Y Qa2u.
Lemma YbPp {F} (s u t:state 64 F)flag r:eval s YT4=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While YT4 division_iteration,s)=(r,t) ->evaluate(While YT4 division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:L;[apply N.eqb_eq in L;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma YbPq {F} (s u:state 64 F)dst src qb n lead inverse:YbPS s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->Yxc u src n lead ->YbPS u dst src qb n lead inverse.
Proof.
intros(M&D&S&Q&D1&Linv&L&Access)Run Lu;unfold YbPS;split;[exact(YI _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybg key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybg(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YAD in*;rewrite Dom;exact Access.
Qed.
Definition YbPr {F} (s:state 64 F)dst qb n fuel:= (exists j,YaWz s dst j/\fuel=j+2) \/exists d top,n<=d<13/\Ya s(strlit "d0")(n2w d) /\YZI s dst(d+1) /\ Yxc s dst d top/\YbP3 top=top/\top<>0/\ (fuel=2 \/ (fuel=1/\Y26 s qb(d-n))).
Lemma YbPs {F} (s:state 64 F)dst src qb n lead inverse fuel body: (forall st:state 64 F,mapped st ->Ya st(strlit "d1") (n2w n) ->QbT.Ybq st division_iteration body) ->n<13 ->YaU7 lead inverse ->YCy dst src ->YCy qb dst ->YCy qb src ->YbPS s dst src qb n lead inverse ->YaWz s dst fuel ->QbT.Ybq s(While YT4 division_iteration) (let g:=YA(While YT4 division_iteration)in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun(u:state 64 F)j=>YbPS u dst src qb n lead inverse/\YbPr u dst qb n j/\evaluate(While YT4 division_iteration,u)=(r,t)).
assert(Max:fuel<=13)by(destruct Index as[[->_]|(d&D& -> &_)];lia).
eapply N.le_trans with(m:=YA(While YT4 division_iteration)+(YA(While YT4 division_iteration)+body)*(fuel+2)).
2:{ set(g:=YA(While YT4 division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(Yos YA YT4 division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u(Ctx&Phase&Loop)G NZ Cl Run Nt.
destruct Ctx as(M&D&S&Q&D1&Linv&L&Acc).
assert(Ctx:YbPS st dst src qb n lead inverse)by(unfold YbPS;repeat first[assumption|split]).
split;[intros h H;exact(Paid(dec_clock st)M D1 res u h Run Nt H)|].
assert(Pos:0<j)by(destruct Phase as[(i&_& ->)|(d&a&_&_&_&_&_&_& [->|[->_]])];lia).
destruct res as[res|];[destruct res;try exact Pos;exfalso;exact(YiM division_iteration eq_refl(dec_clock st)u _ Run)|].
pose proof(YbPp st u t flag r G NZ Cl Run Loop)as Again.
destruct Phase as[(i&Index' & ->)|(d&top&Bound&D0&High&Top&Fixed&Nonzero&Reserve)].
- destruct(YaX0 st dst i n flag Ncap Index' D1 G NZ)as(d&Bound& -> &D0&High).
destruct(YbPT st dst d)as(top&Top).
destruct(YbPO(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)as(v&Value&Lu&Tu&Hu&Cases&_).
pose proof(YbPq st u dst src qb n lead inverse Ctx Run Lu)as Stay.
destruct Cases as[[Z Cert]|[Ne ->]].
+destruct Cert as[(-> &_)|(nd&Less& -> &_&Above)].
*exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
*exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(YbP3 top);repeat first[assumption|exact(YbP5 top)|left;reflexivity|split]|exact Again]]].
- assert(Context:YbPP(dec_clock st)dst src qb d n lead top inverse)by(unfold YbPP;repeat first[assumption|exact(proj1 M)|split]).
destruct(YbPo(dec_clock st)u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run)as[Cleared Same].
destruct Reserve as[->|[->Empty]].
+destruct(YbPO(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)as(v&Value&Lu&Tu&Hu&Cases&_).
rewrite Fixed in Tu,Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(YbPq st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first[assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+exfalso;apply Ok;assert(U:u=set_clock(clock u)st)by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st)by(pose proof(evaluate_clock _ _ _ _ Run)as H;cbn[dec_clock set_clock clock]in H;lia).
apply(Ya4U(While YT4 division_iteration)st(clock u)r t Sm Loop);rewrite<-U;exact Again.
Qed.
Definition YbPt:=option_map(fun b=>let g:=YA(While YT4 division_iteration)in g+(g+b)*15)Yaj8.
Theorem YbPu {F} (s:state 64 F)dst src qb n lead inverse fuel price:YbPt=Some price ->n<13 ->YaU7 lead inverse ->YCy dst src ->YCy qb dst ->YCy qb src ->YbPS s dst src qb n lead inverse ->YaWz s dst fuel ->QbT.Ybq s(While YT4 division_iteration)price.
Proof.
unfold YbPt;destruct Yaj8 as[b|]eqn:B;[|discriminate];intros[= <-]Cap.
apply YbPs;[intros st M D;exact(Yaj9 st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:YbPt=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End Qa9j.
Module Qa9k.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3a QNg QNf Qa2Y Qa2c Qa2t Qbx Qe4 Qao Qbn QnS QbT.
Open Scope N_scope.
Import Qa9a Qa9j Qa3b Qtn Qa3V.
Definition YbPv:=match YajF with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition YbPw:=match YaXA YajE,Ym4(YaI Yyq)2 YbPv with|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:YbPw=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma YbPx {F} price:YbPw=Some price ->@Yb1 F YA YajF price.
Proof.
unfold YbPw;destruct(YaXA YajE)as[a|]eqn:A;[|discriminate].
destruct(Ym4(YaI Yyq)2 YbPv)as[b|]eqn:B;[|discriminate].
intros[= <-]s r t k M.
exact(YGO YajE YbPv a b s M(fun res u h=>YaXB YajE a A s res u h M) (@YaIV F(YaI Yyq)2 YXR YbPv b B)r t k).
Qed.
Theorem YbPy {F} (s:state 64 F)a b qb n lead inv v:n<13 ->YaU7 lead inv ->YCy a b ->YCy qb a ->YCy qb b ->YbPS s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->Y2Y s a 13 v ->Ybq s YNp 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(YajL s a v Slot Cert)as[fuel Index].
apply(YGO(panLang.While YT4 division_iteration)YajF 913789 42786813772655 s(proj1 Ctx)).
- exact(YbPu s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YbPx F _ reflected_full_rotation).
Qed.
End Qa9k.
Module Qa9l.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QNg.
Open Scope N_scope.
Import Ast.
Import QJ Qa3a Qa2t Qbx Qa3c Qa3V Qay Qao QQ QaM.
Import extra.
Import Qa68 QaN Qa69 Qa3V Qa3a Qa6B Qa2X QkO Qa7.
Import lemmas.
Import alignment.
Import Qbl Qa8 Qa9d Qa9c Qa9k Qa9b Qa6Y.
Lemma YbPz {F} (s t:state 64 F)n:YbPV s n ->evaluate(YNp,s)=(None,t) ->YZY t<=n.
Proof.
intros(a&b&qb&x&y&tmp&lead&inv&v&N&Inv&AB&QA&QB&C&D&V&X&Y&T&Rt&Ra&Sep)E.
destruct(QaZ.Ya5 _ _ _ _ E)as(u&Div&Rot).
destruct(YbPU _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)as((M&A&B&_) &val&_&Rem).
assert(P:Ya u(strlit "s0")x/\Ya u(strlit "s1")y/\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;match goal with|-FLOOKUP _ ?key=_=>rewrite(Ybg key(While YT4 division_iteration)eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as(Xu&Yu&Tu).
destruct(YajJ u t a b x y tmp(proj1 M)A B Xu Yu Tu Rt Rot)as(_&Next&_&_&_&Cells).
unfold YZY;rewrite Next;change(Yaiq t a<=n).
rewrite(YajI u t a(Cells a Ra Sep));exact(Yait _ _ _ _ Rem).
Qed.
Theorem YbQ0 {F} (s t:state 64 F)r:mapped s ->YbPa s ->evaluate(YGy,s)=(r,t) -> (r=None \/r=Some panSem.Continue) ->YZY t<YZY s.
Proof.
intros M Arrays E[->| ->];[|exfalso;exact(Yb0W _ _ _ E)].
destruct(Yazs _ _ _ _(reached_root YGy s)E)as(u&last&Path&_&Rot&End).
destruct(YbPb _ _ M Arrays Path)as(n&Inputs).
pose proof(YbPz _ _ _ Inputs Rot)as Bound.
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&N&_&_&_&_& (_&_&_&_&D1&_) &_).
destruct Arrays as(a0&b0&qb0&x0&y0&tmp0&_&B&_&_&_&_&_&Acc&_).
pose proof(Yazx s u b0 n(proj1 M)B Acc N D1 Path);lia.
Qed.
Import Qa6X.
Local Opaque YGy YNp YaI Yyq source_work evaluate.
Lemma YbQ1 {F} (s t:state 64 F)r k:mapped s ->YbPa s ->evaluate(YGy,s)=(r,t) ->r<>Some TimeOut ->source_work YA YGy s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@YdY F _ YXR _ _ reflected_prefix)as Prefix.
destruct(Yb3x _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold pass_cost,YagU in*;lia.
- destruct(Yb3w _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(Yaz YA YNp u)as(j&J).
destruct(YaoY _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbPb _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YbPy u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold pass_cost,YagU in*;lia.
Qed.
End Qa9l.
Module Qa9m.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QvM QNe QNg.
Open Scope N_scope.
Import Ast.
Import QJ Qa3a Qa3c Qa3V QQ QaM.
Import extra.
Import Qa68 QaN Qa3V Qa3a Qa2X QkO Qa7.
Import lemmas.
Import alignment.
Import Qa6Z.
Import alignment.
Import Qac Qa6a Qa9d.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:Ya s(strlit "r0")a;workspace_r1:Ya s(strlit "r1")b;workspace_q:Ya s(strlit "q")qb;workspace_s0:Ya s(strlit "s0")x;workspace_s1:Ya s(strlit "s1")y;workspace_tmp:Ya s(strlit "tmp")tmp;workspace_a_read:YAD s a;workspace_b_read:YAD s b;workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;workspace_q_a:YNt qb a;workspace_q_b:YNt qb b;workspace_a_b:YNt a b;workspace_s0_layout:Yb42 a b x;workspace_s1_layout:Yb42 a b y;workspace_tmp_layout:Yb42 a b tmp}.
Definition YbQ2 {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma YbQ3 {F} (s:state 64 F):YbQ2 s ->YbPa s.
Proof.
intros(a&b&qb&x&y&tmp& [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy[Tr[Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque YGy YNp evaluate Yi.
Lemma YbQ4 {F} (s t:state 64 F)a b qb x y tmp:mapped s ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->w2n tmp+416<dimword 64 ->evaluate(YNp,s)=(None,t) ->Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "q")qb/\ Ya t(strlit "s0")y/\Ya t(strlit "s1")tmp/\Ya t(strlit "tmp")x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(QaZ.Ya5 _ _ _ _ Run)as(mid&Div&Rot).
assert(Keep:forall key,framed key(While YT4 division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)by(intros;apply(Ybg _ _ H _ _ _ Div Logic.I)).
assert(Keys:Ya mid(strlit "r0")a/\Ya mid(strlit "r1")b/\Ya mid(strlit "s0")x/\Ya mid(strlit "s1")y/\Ya mid(strlit "tmp")tmp)by(unfold Ya;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as(Am&Bm&Xm&Ym&Tm).
destruct(YajJ mid t a b x y tmp(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))Am Bm Xm Ym Tm Tr Rot)as(At&Bt&Xt&Yt&Tt&_).
assert(Qt:Ya t(strlit "q")qb)by(unfold Ya;rewrite(Ybg(strlit "q")YNp eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem YbQ5 {F} (s t:state 64 F)a b qb x y tmp:mapped s ->full_workspace s a b qb x y tmp ->evaluate(YGy,s)=(None,t) ->full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as[A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(Yazs _ _ _ _(reached_root YGy s)Run)as(u&last&Path&Here&Rot&_).
assert(Registers:forall key,In key Yb3z ->FLOOKUP(locals u)key=FLOOKUP(locals s)key/\FLOOKUP(locals t)key=FLOOKUP(locals last)key/\memory t=memory last)by(intros key In;exact(Yb41 s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key Yb3z ->Ya s key w ->Ya u key w)by(intros key w In;unfold Ya;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key Yb3z ->Ya last key w ->Ya t key w)by(intros key w In;unfold Ya;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac Yiu:=cbn[Yb3z List.map In];auto 7.
destruct(YbQ4 u last a b qb x y tmp(path_mapped _ _ _ _ M Here) (Enter(strlit "r0")_ ltac:(Yiu)A) (Enter(strlit "r1")_ ltac:(Yiu)B) (Enter(strlit "q")_ ltac:(Yiu)Q) (Enter(strlit "s0")_ ltac:(Yiu)X) (Enter(strlit "s1")_ ltac:(Yiu)Y) (Enter(strlit "tmp")_ ltac:(Yiu)T) (proj1 St)Rot)as(At&Bt&Qt&Xt&Yt&Tt).
pose proof(proj2(proj2(Registers(strlit "r0")ltac:(Yiu))))as Mem.
assert(Cells:forall base,YajH last t base)by(intros base j k J K;unfold Yvj;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
constructor;try assumption;try solve[eapply Exit;[Yiu|assumption]].
- unfold YAD;rewrite Dom;exact Ab.
- unfold YAD;rewrite Dom;exact Aa.
- unfold YNt in*;tauto.
- apply Yb43;exact Sy.
- apply Yb43;exact St.
- apply Yb43;exact Sx.
Qed.
End Qa9m.
Module Qa9n.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Open Scope N_scope.
Import Ast.
Import QJ Qa3V QaM.
Import extra.
Import Qa3V Qa2X QkO Qa7.
Import lemmas.
Import Qa7.
Local Opaque evaluate.
Import Qa6c.
Import alignment.
Import Qr7 Qbe.
Local Opaque Yb4C.
Lemma YbQ6 {F} (target:prog 64) (s u:state 64 F)a b:Yb4B(Seq a b)=false ->caller_path Yb4B target u(Seq a b)s ->exists t,evaluate(a,s)=(None,t) /\ caller_path Yb4B target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End Qa9n.
Module Quk.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU.
Open Scope N_scope.
Import Ast.
Import QJ Qa3V QQ QaM.
Import extra.
Import QaN Qa3V QfR Qa2X QkO Qa7.
Import lemmas.
Import alignment.
Import alignment.
Import Qa6a Qa6X QbM Qa9m Qa6c Qa6R.
Import Parameters SourceSemantics.
Import alignment.
Import Qa9n Qa6S.
Lemma YJZ hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as(i&E&B).
change(i<3888119741)in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8)18446744073709551616)by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma YbQ7 {F} (s t:state 64 F)hp a b c d:mapped s ->Ya s(strlit "r0")hp ->evaluate(Yb3Z 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold Yb3Z in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
change(eval s(Yb3X 0))with(FLOOKUP(locals s)(strlit "r0"))in Run;rewrite Ptr in Run.
change(eval s(Yb3Y a b c d))with(Some(quad(n2w a)(n2w b)(n2w c)(n2w d)))in Run.
cbn[ValWord]in Run;destruct(mem_stores hp _ _ _)as[m|]eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp[panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m)in Stores.
cbn[mem_stores]in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _)as[Dom|Miss];[rewrite<-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem YbQ8 {F} (s u:state 64 F)hp:mapped s ->Ya s(strlit "r0")hp ->caller_path Yb4B Yb4C u Yb3U s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(YbQ6 _ _ _ Yb3c _ eq_refl P)as(st&Clear&Path).
destruct(YbQ6 _ _ _(Yb3Z 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255)_ eq_refl Path)as(mid&Store&_).
apply(YbQ7 st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255(YI _ _ _ _ Clear M));[|exact Store].
unfold Ya;rewrite(Ybg(strlit "r0")Yb3c eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End Quk.
Module Qch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QT QU Qap QaK Qs5 Qax QQ QaN Qaa.
Open Scope N_scope.
Definition YbQ9 key off(p:prog 64):=match p with|Store a(Const _)=>bool_decide(YAp key a=Some off)|_=>false end.
Fixpoint constructor_writes key off(p:prog 64):=match p with|Seq a b=>YaMT a&& (YbQ9 key off a|| (framed key a&&constructor_writes key off b)) |DecCall name _ _ _ b=>negb(bool_decide(name=key)) &&constructor_writes key off b|_=>false end.
Local Opaque evaluate.
Lemma YbQA {F} key off p:constructor_writes key off p=true ->forall(s t:state 64 F)base ret,mapped s ->Ya s key base ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn[constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A&H).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:Left.
{ injection Run as -> ->;exfalso;exact(YnG _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite<-(proj2 M).
exact(proj1(YbT st u e(Const w)_ w(YaeY _ _ _ _ _ Hit B)eq_refl Left)).
+apply andb_true_iff in Next as(Fr&Next);apply(IHp2 Next u t base ret(YI _ _ _ _ Left M));[|exact Run].
unfold Ya;rewrite(Ybg _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff&H);apply Bool.negb_true_iff in Diff .
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&_&_&Call&Tail&_).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret(YI _ _ _ _ Call M));[|exact Tail]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes(strlit "e")40 YaMU=true/\ constructor_writes(strlit "e")216 YaMU=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.
Import Parameters.
Import Qfj Quk Qap.
Definition Yer(ev:word 64):=w2n ev+280<=dimword 64/\ forall i,40<=i<=216 ->i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma YlU ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->Yer ev.
Proof.
intros First Last;destruct(YDy _ First)as(Low&_);destruct(YDy _ Last)as(_&High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(YDy _ First)as(L&H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase)with 2701131776 in L;change(heapEnd)with 33806089704 in H.
change(dimword 64)with 18446744073709551616 in*;change(40 mod 18446744073709551616)with 40 in L,H.
pose proof(w2n_lt ev)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40)with((w2n ev+40-18446744073709551616)+1*18446744073709551616)in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;lia).
pose proof(YJZ _ First)as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0)in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40)in Low;change(w2n ev+216+8<=33806089704)in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(ev+n2w i)%w)at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End Qch.
Module QcS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QQ Qbq Qc6 QkU Qbt Qa5p Qap QU.
Open Scope N_scope.
Definition YeK cap(gs:fmap mlstring(panSem.v 64)):=exists fp sp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=cap.
Lemma YbQB cap gs key v:YaD1 Global key=true ->YeK cap gs ->YeK cap(gs|+ (key,v)).
Proof.
intros H(fp&sp&Fp&Sp&Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Definition YbQC f:=bool_decide(f=strlit "scratch_alloc" \/f=strlit "frame_mem_alloc").
Lemma YbQD {F} cap:@YtF(YeK cap)F YbQC.
Proof.
intros f H vs p ls sh L s t v Map(fp&sp&Fp&Sp&Ord)Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yed _ _ _ _ _ _ _ _ YAx L)as(n&_&Arg& ->).
destruct(YzG n(set_locals ls s)t v(proj1 Map)Arg Run)as(old&low&S&Fp' &Low&Room&_&_&G).
cbn[globals set_locals]in S;cbn[globals set_locals]in Fp'.
rewrite Sp in S;injection S as<-;rewrite Fp in Fp';injection Fp' as<-;specialize(Room(proj1 Ord)).
exists fp,(Yp9 n sp);rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
destruct(Yavt(set_locals ls s)t v(proj1 Map)Run)as(old&q&_&_&_&G&high&S&Low).
cbn[globals set_locals]in S;rewrite Sp in S;injection S as<-.
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
Qed.
Definition YbQE:=List.fold_left YrI[strlit "memzero";strlit "compute_jumpdests";strlit "lst_new_scratch";strlit "htab_new_scratch";strlit "htab_count"]YbQC.
Lemma YbQF {F} cap:@YtF(YeK cap)F YbQE.
Proof. exact(Yp4 _ _(YE3 _(YbQB cap)(F:=F))_ _(YbQD cap)). Qed.
Example constructor_order_checked:arena_check YbQE YaMU=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbQG {F} cap:@Yb6z(YeK cap)F YaMU.
Proof. exact(Yqo _(YbQB cap)_(YbQF cap)_ constructor_order_checked). Qed.
Import Qax Qch.
Theorem YbQH {F} (s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\YeK(w2n child) (globals t) /\ Yer child.
Proof.
intros Map Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&m&u&last&_&_&Mark&Next& ->).
assert(Mu:mapped u)by exact(YI _ _ _ _ Mark Map).
destruct(Ybd _ _ _ _ _ _ _ _ Next)as(vs' &pc' &ls' &rt' &m' &v&last' &_&_&Mark' &Next' & ->).
assert(Mv:mapped v)by exact(YI _ _ _ _ Mark' Mu).
destruct(Ybd _ _ _ _ _ _ _ _ Next')as(args&b&locals' &sh&child&z&last'' &Args&Look&Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YAx in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(YI _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(YzG(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p&low&_&Fl&Above&_& -> &_&G).
set(child:=Yp9(n2w 280)p)in*.
assert(Order:YeK(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists child;split.
- eapply(Y2k _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(YbQG(w2n child)en last'' _ Mz Order Rest Logic.I)|apply YlU].
+exact(YbQA _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+exact(YbQA _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest).
Qed.
End QcS.
Module Qnq.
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
Import QT QN QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qax Qa7 QmZ.
Local Opaque evaluate.
Import QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QQ QIY Qch Qg5 QcS.
Theorem YbQI {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ Yer child.
Proof.
intros Map Ev Cont K Msg E.
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YbQH entry u val Map New)as(child& -> &Arena&Cells).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(YaxB v z child parent kind msg ret Cv Arena(YaXS _ _ _ _(Cont:Yrz entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
destruct Position as(ptr&Cur&Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|exact(conj Gap Cells)]]].
Qed.
Theorem YbQJ {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Proof. intros M E R K Msg Run;destruct(YbQI s t parent kind msg ret M E R K Msg Run)as(child&rec&Ret&Ev&Cur&Gap&_);exists child,rec;auto. Qed.
End Qnq.
Module QRr.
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
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaj Qab.
Local Opaque evaluate.
Import QvI QaH.
Import SourceSemantics.
Import Qb0 QvI QiH QiB.
Lemma YbQK {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Yre s ev rec ->Yre t ev rec.
Proof. intros Eq R;apply YbNQ;apply(YAY s t ev rec YYi Eq),YbNQ,R. Qed.
End QRr.
Module Qa9o.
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
Import Qea Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ Qab.
Local Opaque evaluate.
Import QvI QaH Qbb Qaf QG.
Import SourceSemantics.
Import Qak QbK QaV Qkr Q4e QbX Qea.
Import list.
Theorem YbQL {F}(s t:state 64 F)ev rec cap amount r:mapped s ->root_credit s ev rec cap ->Ykn ev rec[] ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_gas,s)=(r,t) ->Yah r ->root_credit t ev rec cap.
Proof.
intros M(Ch&Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YbNm s t ev rec[]amount ret M Ch Geo A Run)as(Ct&_);split;[exact Ct|].
destruct(Yl s ev 64)as[before]eqn:B;pose proof(proj1 Ch)as Ev.
destruct(YWQ s t ev before amount ret Ev A(Yfl s ev 64 before Ev(Ycr s ev 64 M(proj1 Geo)ltac:(lia)eq_refl)B)Run)as(after&Cell&Debit).
destruct(YKq s t ev ret Ev Run)as(_&Keep);pose proof(proj1(Yaz6 _ _ _ Geo))as Room.
unfold spendable,Ybw,Yl in*;rewrite Cell,Keep by(intro E;apply(f_equal w2n)in E;rewrite !YxH in E by lia;lia);rewrite B in Gas;lia.
- exact(YAY s t _ _ _(YbNo _ _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Lemma YbQM {F}(s:state 64 F)f xs p ls rt:code s=Yi ->(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->QJ.entry_call s f xs p ls rt ->exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs&Args&L&Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_charge_gas)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:K in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in K as(_&K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:_=shape_of ?arg|- _=>destruct(YfI arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.
Theorem YbQN {F} root(start:state 64 F)site args ev rec cap:mapped start ->Ykn ev rec[] ->YcR root start(fun s=>root_credit s ev rec cap)site(strlit "charge_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Body End.
assert(Ms:mapped s)by(split;[exact(YN _ _(proj1 M)_ _ At)|rewrite(YbH _ _ _ _ At);exact(proj2 M)]).
destruct(YbQM s _ args p ls rt(proj1 Ms) (or_introl eq_refl)Enter)as(w&A).
destruct Enter as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
exact(YbQL(set_locals ls(dec_clock s))t ev rec cap w r Ms(YAY s(set_locals ls(dec_clock s))ev rec cap eq_refl Credit)Geo A Body End).
Qed.
End Qa9o.
Module Qa9p.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QZ Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Qge QjK Qea Qbr Qap QbJ.
Import lemmas.
Import QF7.
Import ProtectedGlobal Qa3C QbJ.
Theorem YbQO {F}(s t:state 64 F)ev rec tail offsets:YaC s ev rec tail ->Ykn ev rec tail ->globals t=globals s -> (forall i,List.In i offsets ->i<280/\i<>104) -> (forall addr,(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->spendable t ev<=spendable s ev ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch)Geo Gl R Writes Bound;destruct(Yaz6 _ _ _ Geo)as(Room&Head&Older).
assert(Keep:forall a,Yaxv ev a ->memory t a=memory s a).
{ intros a H;apply Writes;intros i I;apply YWr;try assumption;exact(proj1(R i I)). }
assert(Flag:Ybw t ev 104=Ybw s ev 104).
{ unfold Ybw,Yl;rewrite Writes;[reflexivity|intros i I Eq;destruct(R i I)as(L&N);apply(f_equal w2n)in Eq;rewrite !YxH in Eq by lia;lia]. }
assert(Bits:YgL t ev rec=YgL s ev rec).
{ unfold YgL;rewrite Flag;unfold Ybw,Yl;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split;[split;[rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|]]|].
- apply(Yay4 s t ev rec _(Yaxv ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YJa t(ev,rec)+Yhk t tail<=YJa s(ev,rec)+Yhk s tail).
rewrite(Y83 s t tail _ Older Keep);unfold YJa;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Qa9p.
Module Qa9q.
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
Import Qea Qam QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ Qab.
Local Opaque evaluate.
Import QvI QaH Qbb Qaf.
Import SourceSemantics.
Import Qak QbK QaV Q4e QaK Q9u QbX Qea.
Import list.
Import Qa9o Q3Z Qa9N Q3r Qa9p Qap QaO QaK.
Theorem YbQP {F}(s t:state 64 F)ev rec cap amount r:mapped s ->root_credit s ev rec cap ->Ykn ev rec[] ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_state_gas,s)=(r,t) ->Yah r ->root_credit t ev rec cap.
Proof.
intros M(Ch&Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YbOc s t ev rec[]amount ret M Ch Geo A Run)as(Ct&_);split;[exact Ct|].
destruct(Yl s ev 64)as[reg]eqn:R;destruct(Yl s ev 72)as[bank]eqn:B;destruct(Yl s ev 192)as[spill]eqn:S.
exact(N.le_trans _ _ _(YbOZ s t ev reg bank spill amount ret(proj1 M) (proj1 Ch)A(YaMY s ev M(proj1 Geo)) (conj R(conj B S))Run)Gas).
- change(tag=strlit "EvmErr")in End;subst tag;exact(YAY s t _ _ _(YbOl _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Theorem YbQQ {F} root(start:state 64 F)site args ev rec cap:mapped start ->Ykn ev rec[] ->YcR root start(fun s=>root_credit s ev rec cap)site(strlit "charge_state_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Run End.
assert(Ms:mapped s)by(split;[exact(YN _ _(proj1 M)_ _ At)|rewrite(YbH _ _ _ _ At);exact(proj2 M)]).
destruct(YbQM s _ args p ls rt(proj1 Ms) (or_intror eq_refl)Enter)as(w&A).
destruct Enter as(vs&_&L&_);pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms) (gas_fee_lookup true)L)as ->.
set(en:=set_locals ls(dec_clock s))in*;exact(YbQP en t ev rec cap w r Ms(YAY s en _ _ _ eq_refl Credit)Geo A Run End).
Qed.
Definition YbQR:=panLang.Store(YfP(strlit "ev")192)(panLang.Const(n2w 0)).
Lemma YbQS {F} root(start:state 64 F)ev rec cap:Ykn ev rec[] ->Yez root start(fun s=>root_credit s ev rec cap)YbQR.
Proof.
intros Geo s r t At(Ch&Gas)Run Flow.
assert(N:r=None).
{ destruct r as[[| | | |v|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(YnG YbQR eq_refl _ _ _ Run)|exact(YbNn _ _ _ _ _ _ Run)]. }
subst r;destruct(Ybr _ _ _ _ Run)as(_&G).
destruct(YbT _ _ _ _ _ _(YdQ s _ ev 192(proj1 Ch)) (eq_refl:eval s(panLang.Const(n2w 0))=_)Run)as(_&Zero&Keep).
pose proof(proj1(Yaz6 _ _ _ Geo))as Room.
assert(Other:memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w)by(apply Keep;intro E;apply(f_equal w2n)in E;rewrite !YxH in E by lia;lia).
assert(S:spendable t ev<=spendable s ev)by(unfold spendable,Ybw,Yl;rewrite Other,Zero;cbn;lia).
split;[|lia];apply(proj1(YbQO s t ev rec[] [192]Ch Geo G ltac:(intros i[<-|[]];split;lia)ltac:(intros a Away;apply Keep;apply Away;left;reflexivity)S)).
Qed.
End Qa9q.
Module QE8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbK Qaj QJ Qaq QT Qdx Qd0.
Fixpoint invariant_sites(leaf:prog 64->bool)(p:prog 64):list(prog 64):=if leaf p then[p]else match p with|Seq a b|If _ a b=>invariant_sites leaf a++invariant_sites leaf b|Dec _ _ _ b|While _ b=>invariant_sites leaf b|DecCall _ _ _ _ b=>p::invariant_sites leaf b|Call _ _ _=>[p] |_=>[]end.
Theorem YbQT {F} root(start:state 64 F) (P:state 64 F->Prop) (same:forall s t,Yx t=Yx s ->P s ->P t)leaf callee p:Yfm leaf callee p=true -> (forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->Yez root start P q) -> (forall q f args,List.In q(invariant_sites leaf p) ->callee f=true ->YJ q f args ->YcR root start P q f args) ->Yez root start P p.
Proof.
induction p;cbn[Yfm invariant_sites];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ L _;exact(L q(or_introl eq_refl)H)|]end;try discriminate.
- intros Q L C;apply YbNF;[exact same|auto].
- rewrite andb_true_iff;intros(A&B)L C;apply YbND;[apply IHp1|apply IHp2];try assumption;intros;eapply L||eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(A&B)L C;apply YbNE;[apply IHp1|apply IHp2];try assumption;intros;eapply L||eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(K&Q)L C;apply YbNK;[exact same|exact K|auto].
- destruct o as[[dst[h|]]|];try discriminate;rewrite andb_true_iff;intros(D&K)L C.
apply YbNH;[exact same|exact D|apply C;[left;reflexivity|exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q)L C;apply YbNG;[exact same|apply C;[left;reflexivity|exact K|split;reflexivity]|].
apply IHp;[exact Q|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End QE8.
Module Qf5.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qdx Qav Qag Qcu QbI Qdb Qbf.
Definition YbQU f:=bool_decide(f=strlit "charge_gas").
Definition YbQV:=excludes_site(fun _=>false)(fun f=>negb(YbQU f)).
Definition YbQW(p:prog 64):=YbQV p&&YqZ p&&keeps_key(strlit "ev")YnL p&&keeps_key(strlit "cur_cont")YnL p.
Definition YbQX:=Yfm YbQW YnL.
Definition YbQY f:=match FLOOKUP Yi f with|Some(_,(p,_))=>YbQX p|None=>false end.
Definition Yia:=Yh guestFn_run_precompile.
Definition YmL:=arithmetic_read_only no_reads.
Definition YbQZ:=Yfm YmL YbQY Yia.
Example complete_precompile_funding_plan:YbQZ=true.
Proof. vm_compute;reflexivity. Qed.
End Qf5.
Module Qa9r.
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
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QvI QaH Qaf.
Import SourceSemantics.
Import QcI QbK Qa9O QbX.
Import list.
Import Qf5 Qdx Qbf Qdb.
Definition YbQa {F}(p:prog 64)(s:state 64 F)ev rec:=forall a,List.In a(YbOq ev rec) ->YfJ p s a.
Lemma YbQb {F} root(start:state 64 F)p ev rec cap:code start=Yi ->YmL p=true ->Yez root start(fun s=>root_credit s ev rec cap)p.
Proof.
intros C Q s r t At Fund E _;apply(YAY s t _ _ _);[|exact Fund].
exact(YdJ _(@Yh3 F)p Q s t r(YN _ _ C _ _ At)E).
Qed.
Local Opaque Yi guestAst Yia YbQX.
Local Opaque YbQY.
End Qa9r.
Module QsQ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qdx Qav Qag Qcu QbI.
Import words.
Import asm.
Import panLang.
Open Scope N_scope.
Definition YbQc(p:prog 64):=match p with panLang.Store(Op Add[Var Global name;Const i])(Const w)=>bool_decide(name=strlit "ev") &&bool_decide(i=n2w 192) &&bool_decide(w=n2w 0)|_=>false end.
Definition YFB f:=bool_decide(f=strlit "set_delegation") ||bool_decide(f=strlit "prepare_dispatch").
Definition YbQd f:=bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas").
Definition YbQe f:=negb(YFB f||YbQd f).
Definition YbQf p:=excludes_site YbQc YbQe p&&YqZ p&&keeps_key(strlit "ev")YnL p&&keeps_key(strlit "cur_cont")YnL p.
Definition YbQg p:=YbQc p||YbQf p.
Definition YbQh:=Yfm YbQg YnL.
Definition YbQi(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))f:=match FLOOKUP tab f with Some(_,(p,_))=>YbQh p|None=>false end.
Definition depth_call f:=if YFB f then YbQi Yi f else YnL f.
End QsQ.
Module Qa9s.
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
Import QT QU QQ QdH.
Import asm.
Import panLang.
Open Scope N_scope.
Import QoT Qa1 Qax Qa7.
Local Opaque evaluate.
Import Qa7 Qa2O Qa3Q QmZ QSF Qax QcL Qa3R Qa5o QQ Qap.
Import Parameters.
Theorem YbQj {F}(s t:state 64 F)pc len r:mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->evaluate(Yah1,s)=(r,t) -> (r=None ->w2n len<=w2n pc+33*YahH s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s)as k eqn:K;revert s K.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->pc t r M P N Run.
change(evaluate(While YahL YUn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YahL)as[[[flag]| | ]|]eqn:G;try solve[injection Run as<- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ injection Run as<- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn[YahL eval]in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0)eqn:Zero;[injection Run as<- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(YUn,dec_clock s))as[[exit|]u]eqn:Step.
{ pose proof(YiM YUn eq_refl _ _ _ Step)as Fall;destruct exit;try contradiction;injection Run as<- <-;split;discriminate. }
destruct(Yavn(dec_clock s)u pc P Step)as(d&Width&Next).
pose proof(YqD(strlit "n")YUn 0 eq_refl(dec_clock s)len N)as Nu;rewrite Step,(proj1 WORD_ADD_0)in Nu.
assert(Lt:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Step)as C;cbn[clock dec_clock set_clock]in C;lia).
destruct(IH _ Lt u eq_refl(pc+d)%w t r(YI _ _ _ _ Step M)Next Nu Run)as(Done&NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(YahI(dec_clock s)u M Step)as Drop;change(YahH(dec_clock s))with(YahH s)in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le(w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qa5q Qa1 Qax QdS.
Theorem YbQk {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite Yaw4 in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&u&last&Args&Look&Alloc&Body&End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ Alloc M).
assert(Le:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(YrT _ _ _ _ _ _ Body)as(vs2&p&local&sh&val&z&A&L&Clear&Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init&v& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(P:Ya st0(strlit "pc")(n2w 0) /\Ya st0(strlit "n")len)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0)by exact(YI _ _ _ _ Clear Me).
change(evaluate(Seq Yah1 Yaw2,st0)=(Some(panSem.Return ret),v))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(Yah1,st0))as[r mid]eqn:ScanLoop.
destruct(YbQj st0 mid(n2w 0)len r M0(proj1 P)(proj2 P)ScanLoop)as(Bound&NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*YahH st0)in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold YahH;destruct(eval st0 YahG)as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary YbQl {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(YbQk s t len ret M L E)as Bound.
let bound:=eval vm_compute in(33*(heapEnd-sourceBase))in change(w2n len<=bound)in Bound.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qa9s.
Module QjY.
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
Import QT QN QU Qa1 Qax QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields Qaa.
Import alignment.
Import QIY Qa9s QQ Qsk QmC Qa2.
Lemma YbQm {F}(s t:state 64 F)msg len ret:mapped s ->Ya s(strlit "msg")msg ->Yl s msg 120=panSem.Word len ->evaluate(after_header,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybj s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yl in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
exact(YbQl entry z len rv Map eq_refl Call).
Qed.
Theorem YbQn {F}(s t:state 64 F)msg fp sp len ret:mapped s ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(Yl s msg 40)as[gas]eqn:G;destruct(Yl s msg 48)as[bank]eqn:B.
destruct(Yawr s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)as(u&last&e&_&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yl u msg 120=panSem.Word len).
{ unfold Yl;rewrite Far by(rewrite Yq by lia;lia);exact Len. }
exact(YbQm u last msg len ret(MapU Map)Mu Lu Run).
Qed.
Theorem YH7 {F}(s t:state 64 F)ev msg fp sp len ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)YCE=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
exact(YbQn entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End QjY.
Module Qel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qa1 Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax.
Import extra.
Import option.
Import QaH QaM QJ QbM QgM QaN Qiv QbB Qa1 Qax Qad Qap.
Import Parameters.
Fixpoint YbQo(key:mlstring) (p:prog 64):bool:=match p with|panLang.Return(Var Local k)=>bool_decide(k=key) |Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&YbQo key b|Seq p q=>framed key p&&YbQo key p&&YbQo key q|If _ a b=>YbQo key a&&YbQo key b|_=>all_returns(fun _=>false)p end.
Lemma YbQp {F} key p:YbQo key p=true ->forall(s t:state 64 F)ret out,Ya s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn[YbQo];intro Q;intros st t ret out Ptr E;try solve[exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@YPp F(fun _=>false) (fun _=>False)ltac:(intros expr Impossible;discriminate Impossible)p Q st t ret E)end].
- apply Bool.andb_true_iff in Q as(D&B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&Tail&_);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr.
- apply Bool.andb_true_iff in Q as(A&B);apply Bool.andb_true_iff in A as(K&A).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold Ya;rewrite(Ybg key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as(A&B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as(D&B);apply bool_decide_spec in D.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&x&z&u&_&_&_&Tail&_);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Ptr in E;destruct(_<=?_)in E;[injection E as<- _;reflexivity|discriminate E].
Qed.
Definition Y6Z:=match Ybk with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:Ybk=Seq panLang.Skip(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y6Z) /\ YbQo(strlit "out")Y6Z=true.
Proof. vm_compute;auto. Qed.
Theorem YzA {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Ybk,s)=(Some(panSem.Return ret),t) ->exists out,ret=ValWord out/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\ (w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&value&mid&u&Args&Look&Call&Tail&_).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(Yd8 entry mid(n2w 96)value C N Call)as(out&Heap&Room&Hi& -> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:Ya st(strlit "out")out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
pose proof(YbQp _ _(proj2 wrapper_allocation)_ _ _ out Ptr Tail)as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(Yac out(n2w 96)))in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End Qel.
Module QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaC Qa1 Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax.
Import extra.
Import option.
Import QaH QaM QJ Qak QbM QgM QaN Qiv Qa1 Qax Qap.
Import Parameters.
Import Qel.
Definition YbQq {F} key(p:prog 64):=forall(s t:state 64 F)r w,Ya s key w ->evaluate(p,s)=(r,t) ->match r with None=>Ya t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.
Lemma YbQr {F} key tag name h f args:key<>name ->@YbQq F key h -> @YbQq F key(Call(Some(None,Some(tag,(name,h))))f args).
Proof.
intros D IH s t r w P E;destruct r as[res|];[destruct res;try exact Logic.I|].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:destruct(extra.OPT_MMAP _ _);[|discriminate E].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
all:destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(pc,_))as[[out|]z]eqn:B;[destruct out|];try discriminate E.
all:try solve[destruct(negb _)in E;try discriminate E;injection E as<-;exact P].
all:destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
all:lazymatch type of E with evaluate(_,?st)=(?r,_)=>apply(IH st t r w);[|exact E]end;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
Qed.
Fixpoint checked_return depth key(p:prog 64):bool:=if YbQo key p&&framed key p then true else match depth with O=>false|S d=>match p with|Seq a b|If _ a b=>checked_return d key a&&checked_return d key b|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q|Call(Some(None,Some(_,(k,q))))_ _=>bool_decide(key<>k)&&checked_return d key q|_=>false end end.
Lemma YbQs {F} depth key p:checked_return depth key p=true ->@YbQq F key p.
Proof.
revert p;induction depth as[|d IH];intros p;cbn[checked_return];destruct(YbQo key p&&framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as(A&B);destruct r as[res|];[destruct res;try exact Logic.I;eapply YbQp;eassumption|unfold Ya;rewrite(Ybg _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+intros Q;apply Bool.andb_true_iff in Q as(D&Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as[res|];[destruct res;try exact Logic.I|].
*destruct(returned_decl _ _ _ _ _ _ _ Run)as(newval&u&_&R&_);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
*destruct(Yd3 _ _ _ _ _ _ Run)as(newval&u&_&R& ->);apply YcJ;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
+intros Q;apply Bool.andb_true_iff in Q as(A&B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection Run as<- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _(IH _ A _ _ None _ P L)Run)].
+intros Q;apply Bool.andb_true_iff in Q as(A&B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[b]| |]|];try solve[injection Run as<- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+destruct o as[[[dst|][[tag[name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as(D&Q);apply YbQr;[apply bool_decide_spec in D;exact D|apply IH,Q].
+intro Q;apply Bool.andb_true_iff in Q as(D&Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as[res|];[destruct res;try exact Logic.I|].
*destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&newval&z&u&_&_&_&R&_);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
*destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&newval&z&u&_&_&_&R& ->);apply YcJ;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
Qed.
Definition YbQt:=match Yh guestFn_frame_open with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition YaA:=match Ycq with Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12(strlit "child")YbQt=true/\checked_return 12(strlit "child")YaA=true.
Proof. vm_compute;auto. Qed.
Definition YbQu {F} (s:state 64 F):=exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ scratchStart<=w2n fp/\w2n fp<=w2n sp/\w2n sp<=scratchEnd.
Lemma YbQv {F} (s t:state 64 F)ret:code s=Yi ->YbQu s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame/\YH frame.
Proof.
intros C(fp&sp&Fp&Sp&Low&Order&High)E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&_&Bind&_).
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&v&mid&u&_&Look&Call&Tail&_).
assert(D:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yal st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YaMX en mid fp sp v C Fp Sp Low Order High Call)as(frame& -> &Record&_).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YbQs 12(strlit "child")YbQt(proj1 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.
Theorem YbQw {F} (s t:state 64 F)ret:code s=Yi ->YbQu s ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame/\YH frame.
Proof.
intros C Arena E;cbv[Ycq Yh guestFn_process_message body]in E;lazymatch type of E with evaluate(Seq ?p _,_) =_=>set(gate:=p)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s))as[[r|]a]eqn:Guard.
{ injection E as -> ->;exfalso;exact(@YPp F(fun _=>false) (fun _=>False)ltac:(intros expr Bad;discriminate Bad)gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try discriminate Guard end.
destruct(negb _)in Guard.
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip)in Guard;injection Guard as<-.
rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(pv&z&_&B&_).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cv&z' &_&Bind&_).
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&v&mid&u&_&Look&Call&Tail&_).
assert(D:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yal st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YbQv en mid v C Arena Call)as(frame& -> &Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YbQs 12(strlit "child")YaA(proj2 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.
End QfF.
Module Qpm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QgE QbX Qda QaM QbW.
Definition YbQx:=Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))root_open.
Definition YbQy:=Dec(strlit "parent")One(Var Global(strlit "ev"))YbQx.
Definition YbQz:=Seq panLang.Skip YbQy.
Definition YbR0:=Cmp asm.Lower(Const(n2w 1024))(panLang.Load One(Op asm.Add[loc "msg";Const(n2w 128)])).
Definition YbR1:=If YbR0(Raise(strlit "EvmErr")(Const(n2w 7)))panLang.Skip.
Definition YbR2(p:prog 64):=match p with DecCall _ _ f[_;Const w]_=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition YbR3(p:prog 64):=match p with Dec _ _ _ b=>YbR2 b|_=>false end.
Definition YbR4(p:prog 64):=match p with Dec _ _ _ b=>YbR3 b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>YbR4 b|_=>false end.
Example root_parent_chain:Yq5 YbR2 YbQx/\Yq5 YbR3 YbQy/\ Yq5 YbR4 YbQz/\Yq5 guard_header Ycq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque root_open.
Lemma YbR5 {F}(s t:state 64 F):evaluate(YbR1,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[YbR1 evaluate_body];destruct(eval s YbR0)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End Qpm.
Module QsS.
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
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaj Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QbX.
Import list.
Import Parameters.
Import Qar QfF Qap QiB QaH.
Definition YbR6 {F}(s:state 64 F)msg:=YZ s/\w2n msg+176<=scratchStart/\Ybw s msg 40<=200000000.
Lemma YbR7 {F}(s t:state 64 F)msg:Yx t=Yx s ->YbR6 s msg ->YbR6 t msg.
Proof.
intros Eq((hp&fp&sp&Ptr&Ord) &Range&Gas);unfold Yx in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold YaH;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold Ybw,Yl in*;rewrite Mem;exact Gas]].
Qed.
End QsS.
Module Qa9t.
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
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QbX.
Import list.
Import Qdx Qdg QsQ Qa9q QiB.
Lemma YbR8 p:YbQc p=true ->p=YbQR.
Proof.
intro H;unfold YbQc in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K&I) &W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
Local Opaque Yi Ya4 YbQh.
End Qa9t.
Module QZa.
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
Import Qam QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QiH QiB Q4e QdV Qa9q Qf5 Qdx Qbo Qap QaK QaO QsQ Qdg Qch.
Definition YbR9:prog 64:=Store(YfP(strlit "ev")200)(Var Local(strlit "used")).
Definition YbRA:prog 64:=Store(increment(strlit "msg")(n2w 48))(Ybc(strlit "ev")72).
Import asm.
Import panLang.
Definition YbRB(p:prog 64):=match p with Store(Op Add[Var Global e;Const i])(Var Local used)=>bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition YbRC(p:prog 64):=match p with Store(Op Add[Var Local m;Const i])(panLang.Load One(Op Add[Var Global e;Const j]))=>bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition Y21 p:=YmL p||(YbRB p||YbQc p||YbRC p).
Import Qa9t.
Lemma YbRD p:(YbRB p||YbQc p||YbRC p)%bool=true ->p=YbR9 \/p=YbQR \/p=YbRA.
Proof.
intros Q;apply orb_true_iff in Q as[Q|Q].
- apply orb_true_iff in Q as[Q|Q];[left|right;left;exact(YbR8 p Q)].
unfold YbRB in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as((A&B) &C);apply bool_decide_spec in A,B,C;subst;reflexivity.
- right;right;unfold YbRC in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as(((A&B) &C) &D);apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition YbRE f:=YFB f||bool_decide(f=strlit "frame_state_gas_used").
Example direct_prepare_plan:Yfm Y21 YbRE Ya4=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbRF {F}(en:state 64 F)ev rec:=forall s msg,reached Ya4 en YbRA s ->Yre s ev rec ->Ya s(strlit "msg")msg ->(rec+n2w 16)%w<>(msg+n2w 48)%w.
Lemma YNe {F} a v(s t:state 64 F)r:evaluate(Store a v,s)=(r,t) ->YaX r ->r=None.
Proof. intros Run Flow;destruct r as[[| | | |x|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(YnG(Store a v)eq_refl _ _ _ Run)|exact(YbNn _ _ _ _ _ _ Run)]. Qed.
Lemma YbRG {F} off value(s t:state 64 F)ev rec:mapped s ->Yre s ev rec ->w2n rec+104<=w2n ev ->Yer ev ->off<=216 ->evaluate(Store(YfP(strlit "ev")off)value,s)=(None,t) ->Yre t ev rec.
Proof.
intros M(E&R&Tag)Gap(Room&Cells)Small Run;destruct(Ybr _ _ _ _ Run)as(_&G).
unfold Yre;rewrite G;split;[exact E|split;[exact R|unfold Yl]].
assert(L:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by lia;lia).
rewrite(YtE s t _ _ _(w2n ev)M(YdQ s _ ev off E)L Run);[exact Tag|rewrite Yq by lia;lia].
Qed.
Lemma YbRH {F}(en s t:state 64 F)ev rec:mapped s ->Yre s ev rec ->Yer ev ->YbRF en ev rec ->reached Ya4 en YbRA s ->evaluate(YbRA,s)=(None,t) ->Yre t ev rec.
Proof.
intros M Root(_&Cells)Layout At Run;destruct Root as(E&R&Tag).
destruct(Yl s ev 72)as[w]eqn:V.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(Yfl s ev 72 w E D V)as Read.
assert(Arg:exists msg,Ya s(strlit "msg")msg).
{ pose proof Run as A;unfold YbRA in A;rewrite evaluate_eqn in A;cbn[evaluate_body increment eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "msg"))as[[[m]| |]|]eqn:L;try discriminate A;exists m;exact L. }
destruct Arg as(msg&Msg);destruct(Ybr _ _ _ _ Run)as(_&G).
destruct(YbT s t _ _ _ _(Ybj s _ msg(n2w 48)Msg)Read Run)as(_&_&Keep).
unfold Yre;rewrite G;split;[exact E|split;[exact R|unfold Yl;rewrite Keep;[exact Tag|exact(Layout s msg At(conj E(conj R Tag))Msg)]]].
Qed.
End QZa.
Module QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QbX QaM QbW.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend(d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint YLk(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with|[]=>mark p|d::rest=>match descend d p with Some q=>YLk rest mark q|None=>false end end.
Fixpoint unique_route(ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with|[]=>p=goal/\mark goal=true|d::rest=>match descend d p with Some q=>Yq5(YLk rest mark)p/\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with|[]=>p=q/\ entry=last|d::rest=>exists b u,descend d p=Some b/\child_run p entry b u/\follows_route rest b u q last end.
Lemma YbRI ds mark p goal:unique_route ds mark p goal ->YLk ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn[unique_route YLk]in*;[destruct H as[->M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem YeX {F} ds mark body goal(start last:state 64 F):unique_route ds mark body goal ->code start=Yi ->reached QG.entry_call start goal last ->exists entry,reached QG.entry_call start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail).
destruct(IH b Tail C R)as(u&At&Steps).
destruct(YkM _ _ _ _ _ Parents C At(YbRI _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End QaX.
Module QbN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QcT QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qdk Qaf QiB QbX QaM QaX QaN.
Fixpoint slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b|_,_=>false end.
Lemma Ymq {F} rest mark key sh f args b target(s u:state 64 F):unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=Yi ->child_run(DecCall key sh f args b)s b u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ u=set_var key val(set_locals(locals s)z).
Proof.
intros(((Decl&_) &_) &Tail)C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb33(YLk rest mark)Ymx Decl _ _ _ _ _ _ C E(YbRI _ _ _ _ Tail))as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma YfE {F} p(s:state 64 F)b u:code s=Yi ->child_run p s b u ->code u=Yi.
Proof. intros C Edge;exact(YN p s C _ _(reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque Yi guestAst evaluate.
Lemma Y4u(key name:mlstring) (v0:panSem.v 64)tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab|+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem YnB {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfE _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;apply andb_true_iff in Frame as(Safe&Next);rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(Ybg _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4u;exact Safe.
+destruct(Ymq _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4u;exact Safe.
Qed.
End QbN.
Module Qa9u.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ QaN Qav Qbs QbN.
Section LocalReach.
Variable key:mlstring.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaD mark allow)(functions guestAst)=true.
Fixpoint scoped_slot(p:prog 64):bool:=match p with|Seq a b=>framed key a&&scoped_slot a&&scoped_slot b|If _ a b=>scoped_slot a&&scoped_slot b|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_slot b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k)) &&scoped_slot b|Store _ _=>true|_=>excludes_site mark allow p end.
Local Opaque Yi evaluate.
Theorem YbRJ {F} p:scoped_slot p=true ->forall(s t:state 64 F)q,code s=Yi ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;try solve[exfalso;pose proof(YaR mark allow closed _ _ _ _ C Check At);congruence];destruct(Ya3 _ _ _ _ At)as[(_& ->)|(a&u&Step&More)];try reflexivity;pose proof(YfE _ _ _ _ C Step)as Cu;cbn[scoped_slot]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D&Ok);inversion Step;subst.
rewrite(IHp Ok _ _ _ Cu More Q);apply Y4u,D.
- inversion Step.
- destruct Check as((Fr&L) &R);inversion Step;subst.
+exact(IHp1 L _ _ _ Cu More Q).
+rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybg;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Allowed&D) &Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaR mark allow closed _ _ _ _ Cu Safe More);congruence.
+rewrite(IHp Ok _ _ _ Cu More Q);apply Y4u,D.
Qed.
End LocalReach.
End Qa9u.
Module Ql1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qav Qdg.
Open Scope N_scope.
Definition YbRK(p:prog 64):bool:=match p with|Raise tag e=>bool_decide(tag=strlit "EvmErr") &&match e with Const w=>bool_decide(w=n2w 1)|_=>true end|_=>false end.
Fixpoint source_callees(p:prog 64):list funname:=match p with Seq a b|If _ a b=>source_callees a++source_callees b|While _ b|Dec _ _ _ b=>source_callees b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::source_callees b|Call _ f _=>[f]|_=>[]end.
Definition YbRL names:=let kept f:=existsb(fun g=>bool_decide(f=g))names in let calls:=flat_map(fun d=>if kept(fst d)then source_callees(fst(snd(snd d)))else[])(functions guestAst)in filter(fun f=>kept f||existsb(fun g=>bool_decide(f=g))calls)(map fst(functions guestAst)).
Fixpoint grow_preparation k names:=match k with O=>names|S n=>grow_preparation n(YbRL names)end.
Definition YbRM:=Eval vm_compute in grow_preparation 30[strlit "depth0_prepare"].
Definition YbRN(f:funname):=existsb(fun g=>bool_decide(f=g))YbRM.
Example closed_preparation_members:forallb(YaD YbRK YbRN)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example preparation_revert_source_check:excludes_site YbRK YbRN Ya4=true.
Proof. vm_compute;reflexivity. Qed.
End Ql1.
Module Qa9v.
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
Import Qbq.
Import QoT Qax Qa7 QmZ.
Local Opaque evaluate.
Import QkU Qar QkO Qf0.
Import alignment.
Local Opaque Yi.
Import Qap.
Import Qc8 QIY QUi QmC QdS QcS Qg5 Qbq Qbt QZT.
Lemma YbRO {F}:@YRi F YbQC.
Proof.
intros f H vs pc ls sh L s t ret M A Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yed _ _ _ _ _ _ _ _ YAx L)as(n&_&Arg& ->).
exact(YaBg(set_locals ls s)t n ret A(proj1 M)Arg Run).
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
exact(Yazk(set_locals ls s)t ret(proj1 M)A Run).
Qed.
Definition YbRP:=List.fold_left YrI[strlit "scratch_mark";strlit "frame_mem_mark"]YbQE.
Lemma YbRQ {F}:@YRi F YbRP.
Proof. apply YaD6;apply YaD6;apply YbRO. Qed.
Example frame_new_arenas_checked:arena_check YbRP(Yh guestFn_frame_new)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbRR {F}:@YaCz F(Yh guestFn_frame_new).
Proof. exact(YwS _ YbRQ _ frame_new_arenas_checked). Qed.
Theorem YbRS {F} (s t:state 64 F)child parent kind msg ret:code s=Yi ->YZ s ->child_arena s child ->Yrz s ->Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaMZ,s)=(Some(panSem.Return ret),t) ->exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ scratchStart<=w2n rec.
Proof.
intros C(hp&f&high& (_&Fb&Sb) &_&_&Floor&_) (fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YzG(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=Yp9(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Yp9;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y9D v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YaxA entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
exists rec;split;[exact Cur|];rewrite Fp in Fb;injection Fb as<-;exact(N.le_trans _ _ _ Floor Above).
Qed.
End Qa9v.
Module Qa9w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ Qqb QU.
Open Scope N_scope.
Import lemmas.
Import extra.
Import QxR.
Fixpoint template_ceiling(limits:mlstring->option N) (p:template):option N:=match p with|literal n=>Some n|local k=>limits k|plus l r=>match template_ceiling limits l,template_ceiling limits r with|Some a,Some b=>Some(a+b)|_,_=>None end|product l r=>match template_ceiling limits l,template_ceiling limits r with|Some a,Some b=>Some(a*b)|_,_=>None end|lower _ _=>None end.
Definition YbRT {F} (s:state 64 F)limits:=forall k n w,limits k=Some n ->Ya s k w ->w2n w<=n.
Lemma YbRU {F} (s:state 64 F)limits:YbRT s limits ->forall pat n w,template_ceiling limits pat=Some n ->eval s(expression pat)=Some(ValWord w) ->w2n w<=n.
Proof.
intros Holds pat;induction pat;intros bound w C E;cbn[template_ceiling]in C;try discriminate.
- injection C as<-;injection E as<-;rewrite w2n_n2w;apply N.Div0.mod_le.
- exact(Holds _ _ _ C E).
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as<-.
change(eval s(Op Add[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X, (eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord w))in E;injection E as<-.
rewrite(proj1 WORD_ADD_0);change(w2n(n2w(w2n x+w2n y):word 64)<=a+b).
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as<-.
change(eval s(Panop Mul[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X, (eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x*y)%w)=Some(ValWord w))in E;injection E as<-.
change(w2n(n2w(w2n x*w2n y):word 64)<=a*b);rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.mul_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
Qed.
Definition YbRV(k:mlstring):option(bool*N):=if decide(k=strlit "q")then Some(true,216)else if decide(k=strlit "r")then Some(true,352)else if decide(k=strlit "vn")then Some(true,144)else if decide(k=strlit "un")then Some(true,0)else if decide(k=strlit "n")then Some(false,8)else if existsb(fun x=>bool_decide(k=strlit x)) ["i";"j";"m"]then Some(false,16)else None.
Definition YbRW(ws:N) (v:bool*N):=if fst v then ws+snd v else snd v.
Definition YbRX ws k:=option_map(YbRW ws)(YbRV k).
Fixpoint relative_ceiling(p:template):option(bool*N):=match p with|literal n=>Some(false,n)|local k=>YbRV k|plus l r=>match relative_ceiling l,relative_ceiling r with|Some(false,x),Some(b,y)|Some(b,x),Some(false,y)=>Some(b,x+y)|_,_=>None end|product l r=>match relative_ceiling l,relative_ceiling r with|Some(false,x),Some(false,y)=>Some(false,x*y)|_,_=>None end|lower _ _=>None end.
Lemma YbRY p b n ws:relative_ceiling p=Some(b,n) ->template_ceiling(YbRX ws)p=Some(YbRW ws(b,n)).
Proof.
revert b n;induction p;intros flag cap H;cbn[relative_ceiling]in H;try discriminate.
- injection H as<- <-;reflexivity.
- cbn[template_ceiling];unfold YbRX;rewrite H;reflexivity.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;injection H as<- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);cbn[YbRW fst snd];f_equal;lia.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;injection H as<- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);reflexivity.
Qed.
Definition YbRZ pat:=match relative_ceiling pat with|Some(true,n)=>n+8<=?640|_=>false end.
Example division_addresses_fit:forallb YbRZ Yaeo=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRa {F} (s:state 64 F)ws pat dst:YbRT s(YbRX ws) ->List.In pat Yaeo ->eval s(expression pat)=Some(ValWord dst) ->w2n dst+8<=ws+640.
Proof.
intros Bounds Member Addr;pose proof division_addresses_fit as Checked.
apply forallb_forall with(x:=pat)in Checked;[|exact Member].
unfold YbRZ in Checked;destruct(relative_ceiling pat)as[[[]n]|]eqn:Cap;try discriminate.
apply N.leb_le in Checked.
pose proof(YbRU s _ Bounds pat _ dst(YbRY _ _ _ ws Cap)Addr)as Hi.
cbn[YbRW fst snd]in Hi;lia.
Qed.
End Qa9w.
Module Qa9x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfV Qqb Qs5.
Open Scope N_scope.
Import lemmas.
Import extra.
Import QxR.
Import panProps.
Import Qt7 QaN QbX Qa9w.
Definition YbRb:=fmap mlstring shape.
Definition YbRc {F} (G:YbRb) (s:state 64 F):=forall k sh,FLOOKUP G k=Some sh ->YLC s k=Some sh.
Lemma YbRd {F} G(s u:state 64 F)k v sh:YbRc G s ->shape_of v=sh ->YbRc(G|+ (k,sh))(set_var k v(set_locals(locals s)u)).
Proof.
intros Env Shape x h;unfold YLC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[intros[= <-];cbn;congruence|apply Env].
Qed.
Lemma lexical_after {F} G p(s t:state 64 F)r:YbRc G s ->shape_checked p=true ->evaluate(p,s)=(r,t) ->resumes r ->YbRc G t.
Proof. intros Env Q E Ok k sh B;rewrite(YbG1 k p Q _ _ _ E Ok);apply Env,B. Qed.
Definition YbRe(G:YbRb) (e:exp 64):bool:=if YaeZ e then true else match e with|Var Local k=>match FLOOKUP G k with Some One=>true|_=>false end|RField i(Var Local k)=>match FLOOKUP G k with Some(Comb[One;One])=>i<?2|_=>false end|_=>false end.
Lemma YbRf {F} G e(s:state 64 F)v:YbRc G s ->YbRe G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YbRe;destruct(YaeZ e)eqn:Pure;[intros _;apply Yaea,Pure|].
destruct e;try discriminate.
- destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YLC in Env;change(FLOOKUP(locals s)m=Some v)in E;rewrite E in Env;injection Env as S;apply YfI,S.
- destruct e;try discriminate;destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate.
destruct sh as[|xs| ];try discriminate;destruct xs as[|x xs];try discriminate;destruct x;try discriminate;destruct xs as[|y xs];try discriminate;destruct y;try discriminate;destruct xs;try discriminate.
intros Small E;apply N.ltb_lt in Small;specialize(Env _ _ K);unfold YLC in Env.
destruct(FLOOKUP(locals s)m)as[v0|]eqn:V;[|discriminate];injection Env as Shape.
destruct(YIa _ Shape)as(a&b& ->).
cbn[eval]in E;rewrite V in E;assert(n=0 \/n=1)by lia;destruct H as[->| ->];injection E as<-;eauto.
Qed.
Fixpoint typed_writes(G:YbRb) (p:prog 64):bool:=if arithmetic_body(arithmetic_function 4)p then true else match p with|Store a e=>YbRe G e&&Yaep a e|Seq a b=>shape_checked a&&typed_writes G a&&typed_writes G b|If _ a b=>typed_writes G a&&typed_writes G b|While _ b=>shape_checked b&&typed_writes G b|Dec k sh _ b=>typed_writes(G|+ (k,sh))b|DecCall k sh f _ b=>arithmetic_function 4 f&&typed_writes(G|+ (k,sh))b|_=>false end.
Example division_stores_typed:typed_writes FEMPTY(Yh guestFn_divmnu)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate Yi arithmetic_function arithmetic_body.
Section Soundness.
Context {F:Type} (root:prog 64) (start:state 64 F) (cell:word 64).
Definition YbRg G p:=forall s t r,reached root start p s ->YbRc G s ->evaluate(p,s)=(r,t) ->memory t cell=memory s cell.
Lemma YbRh G test body:shape_checked body=true ->YbRg G body ->YbRg G(While test body).
Proof.
intros Fr Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r Site Env E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s test)as[[[w]| | ]|]eqn:Gd;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Test;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[injection E as<- <-;reflexivity|apply N.eqb_neq in Clock].
destruct(evaluate(body,dec_clock s))as[o mid]eqn:H.
pose proof(Body(dec_clock s)mid o(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ Gd Nz Clock))Env H)as Mem.
pose proof(evaluate_clock _ _ _ _ H)as Spent;change(clock mid<=clock s-1)in Spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
all:refine(eq_trans(IH(clock mid)ltac:(lia)mid eq_refl t r _(lexical_after G body(dec_clock s)mid _ Env Fr H Logic.I)E)Mem);eapply reached_child;[exact Site|eapply while_next_run;eassumption||auto].
Qed.
Hypothesis Code:code start=Yi.
Hypothesis Region:forall pat e s dst,List.In pat Yaeo ->reached root start(Store(expression pat)e)s ->eval s(expression pat)=Some(ValWord dst) ->cell<>dst.
Lemma YbRi p:forall G,typed_writes G p=true ->YbRg G p.
Proof.
induction p;intros G Q.
all:cbn[typed_writes]in Q.
all:match type of Q with context[if arithmetic_body _ ?cmd then _ else _] =>destruct(arithmetic_body(arithmetic_function 4)cmd)eqn:Pure; [intros st t r Site Env E;exact(f_equal(fun x=>fst x cell)(YVf _(@Yt3 F 4)_ Pure _ _ _(YN _ _ Code _ _ Site)E))|]end.
all:try lazymatch type of Q with false=true=>discriminate Q end.
all:try match goal with|- YbRg _(While _ _) =>apply andb_true_iff in Q as(Fr&Ok);apply YbRh;[exact Fr|apply IHp,Ok]end.
all:intros st t r Site Env E;pose proof(YN _ _ Code _ _ Site)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
exact(IHp _ Q _ _ _(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ V S)) (YbRd G st st _ _ _ Env(eq_sym S))B).
- apply andb_true_iff in Q as(Scalar&Addr);apply existsb_exists in Addr as(pat&Member&Match);apply Yaee in Match;subst e.
destruct(eval st(expression pat))as[[[dst]| | ]|]eqn:A;try solve[injection E as<- <-;reflexivity].
destruct(eval st e0)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(YbRf _ _ _ _ Env Scalar V)as(w& ->).
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;injection E as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);[exfalso;apply(Region pat e0 st dst Member Site A);congruence|reflexivity].
- apply andb_true_iff in Q as(First&Last);apply andb_true_iff in First as(Fr&Head).
destruct(evaluate(p1,st))as[o u]eqn:H.
pose proof(IHp1 _ Head _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Env H)as Mem.
destruct o;[injection E as<- <-;exact Mem|].
rewrite(IHp2 _ Last _ _ _(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ H)) (lexical_after G _ _ _ _ Env Fr H Logic.I)E);exact Mem.
- apply andb_true_iff in Q as(A&B);destruct(eval st e)as[[[w]| | ]|]eqn:H;try solve[injection E as<- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ p1 p2 _ _ H))as R;destruct(negb _);[exact(IHp1 _ A _ _ _ R Env E)|exact(IHp2 _ B _ _ _ R Env E)].
- apply andb_true_iff in Q as(A&B);destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock st=?0)eqn:Cl;[injection E as<- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls rt)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:H.
pose proof(f_equal(fun x=>fst x cell)(Yt3 4 _ A _ _ _ _ L(set_locals ls(dec_clock st))u o C H))as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
destruct(_&&_)%bool eqn:Shapes;[|injection E as<- <-;exact Mem].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:U;injection E as<- <-.
exact(eq_trans(IHp _ B _ _ _(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry H S T)) (YbRd G st u _ _ _ Env S)U)Mem).
Qed.
End Soundness.
Theorem YbRj {F} (s t:state 64 F)ws cell r:code s=Yi ->ws+640<=w2n cell -> (forall pat e u dst,List.In pat Yaeo ->reached(Yh guestFn_divmnu)s(Store(expression pat)e)u ->eval u(expression pat)=Some(ValWord dst) ->YbRT u(YbRX ws)) ->evaluate(Yh guestFn_divmnu,s)=(r,t) ->memory t cell=memory s cell.
Proof.
intros C Bound Loc Run.
eapply(YbRi _ _ _ C _ _ _ division_stores_typed _ _ _(reached_root _ s)_ Run).
Unshelve.
- intros pat e u dst In R A;pose proof(YbRa _ _ _ _(Loc _ _ _ _ In R A)In A);intro Eq;subst;lia.
- intros key sh;rewrite FLOOKUP_EMPTY;discriminate.
Qed.
End Qa9x.
Module Q4m.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qav Qbs QbN Qt7 QbX.
Open Scope N_scope.
Import Qa9x.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaD mark allow)(functions guestAst)=true.
Fixpoint scalar_store_scope(known:YbRb)(p:prog 64):bool:=match p with|Seq a b=>shape_checked a&&scalar_store_scope known a&&scalar_store_scope known b|If _ a b=>scalar_store_scope known a&&scalar_store_scope known b|Dec k sh _ b=>scalar_store_scope(known|+ (k,sh))b|DecCall k sh f _ b=>allow f&&scalar_store_scope(known|+ (k,sh))b|Store a e=>negb(mark p) ||YbRe known e|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YNs {F} p:forall known,scalar_store_scope known p=true ->forall(s t:state 64 F)a e,code s=Yi ->YbRc known s ->reached p s(Store a e)t ->mark(Store a e)=true ->forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;try solve[exfalso;pose proof(YaR mark allow closed _ _ _ _ C Q At);congruence];destruct(Ya3 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;cbn[scalar_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply YfE;eassumption|apply(YbRd _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YbRf _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply YfE;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end; [eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaR mark allow closed _ _ _ _(YfE _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply YfE;eassumption|eapply YbRd;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End CheckedStores.
End Q4m.
Module Qig.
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
Import QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QcI QiB Qdx Qap Qjf Qa9u Ql1 Qav Qbs Qaa.
Import asm.
Import panLang.
Definition YZW(p:prog 64):=match p with|Store(Op Add[Var Local m;Const i])_=>bool_decide(m=strlit "msg") &&existsb(fun n=>bool_decide(i=n2w n))[104;112;120;168] |_=>false end.
Definition YaN:=Yh guestFn_prepare_dispatch.
Definition YbRk:=match YaN with Dec _ _ _ b=>b|_=>Skip end.
Example dispatch_reads_message:YaN=Dec(strlit "msg")One(Yhb 112)YbRk.
Proof. reflexivity. Qed.
Definition YbRl:=Eval vm_compute in grow_preparation 12(source_callees YaN).
Definition YpK f:=existsb(fun g=>bool_decide(f=g))YbRl.
Example dispatch_writer_exclusion:forallb(YaD YZW YpK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_stores_scoped:scoped_slot(strlit "msg")YZW YpK YbRk=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbRk.
Theorem YbRm {F}(en s:state 64 F)ev msg q:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->reached YaN en q s ->YZW q=true ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At Mark;rewrite dispatch_reads_message in At.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(b&v&Step&Tail)];[discriminate Mark|].
inversion Step;subst;pose proof(Yfl en ev 112 msg E D Cell)as Read.
match goal with H:eval en _=Some _|- _=>rewrite Read in H;injection H as<- end.
unfold Ya;rewrite(YbRJ(strlit "msg")YZW YpK dispatch_writer_exclusion YbRk dispatch_stores_scoped(set_var(strlit "msg")(ValWord msg)en)s q C Tail Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Q4m.
Import Parameters.
Example dispatch_message_shapes:scalar_store_scope YZW YpK FEMPTY YaN=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRn a e:YZW(Store a e)=true ->exists i,List.In i[104;112;120;168] /\ a=increment(strlit "msg")(n2w i).
Proof.
intro Q;unfold YZW in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem YbRo {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->reached YaN en(Store a e)s ->YZW(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Extent Floor At Mark Dest Value.
pose proof(YbRm en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRn a e Mark)as(i&In& ->).
rewrite(Ybj s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(unfold scratchStart in Extent;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qig.
Module Q9i.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qaq QcI QT.
Import alignment.
Section WriterRegions.
Variable word_ok:exp 64->exp 64->bool.
Variable byte_ok:exp 64->exp 64->bool.
Variable called:prog 64->funname->bool.
Fixpoint site_writer_check(p:prog 64):bool:=match p with|Store a e=>word_ok a e|StoreByte a e=>byte_ok a e|Seq a b|If _ a b=>site_writer_check a&&site_writer_check b|While _ b|Dec _ _ _ b=>site_writer_check b|Call(Some(_,Some(_,(_,h))))f _=>called p f&&site_writer_check h|Call _ f _=>called p f|DecCall _ _ f _ b=>called p f&&site_writer_check b|_=>true end.
Context {F:Type} (root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Root:site_writer_check root=true.
Hypothesis Calls:forall p s f args b ls rt,reached root start p s ->YJ p f args ->called p f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Lemma YbRp p s:reached root start p s ->site_writer_check p=true \/exists b en,YfJ b en addr/\reached b en p s.
Proof.
intro R;induction R as[|p s q u At IH Step];[left;exact Root|].
destruct IH as[Q|(b&en&Safe&Inside)];[|right;exists b,en;split;[exact Safe|eapply reached_child;eassumption]].
destruct Step;cbn[site_writer_check]in Q;repeat rewrite Bool.andb_true_iff in Q;try solve[left;intuition].
- destruct(negb _);left;tauto.
- assert(K:called(Call kind f args)f=true)by(destruct kind as[[dst[[tag[key h]]|]]|];cbn[site_writer_check]in Q;tauto|| (apply Bool.andb_true_iff in Q;tauto)).
right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|exact K|eassumption]|apply reached_root].
- right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|tauto|eassumption]|apply reached_root].
Qed.
Theorem YbRq: (forall a e s dst v,reached root start(Store a e)s ->word_ok a e=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)) -> (forall a e s dst,reached root start(StoreByte a e)s ->byte_ok a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst) ->YfJ root start addr.
Proof.
intros Words Bytes;split.
- intros a e s dst v At;destruct(YbRp _ _ At)as[Direct|(b&en& (Child&_) &Site)];[apply(Words _ _ _ _ _ At Direct)|apply(Child _ _ _ _ _ Site)].
- intros a e s dst At;destruct(YbRp _ _ At)as[Direct|(b&en& (_&Child) &Site)];[apply(Bytes _ _ _ _ At Direct)|apply(Child _ _ _ _ Site)].
Qed.
End WriterRegions.
Definition YbRr word_ok byte_ok(called:funname->bool):=site_writer_check word_ok byte_ok(fun _=>called).
Definition YbRs {F} word_ok byte_ok(called:funname->bool):= @YbRq word_ok byte_ok(fun _=>called)F.
End Q9i.
Module QFM.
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
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import Qag Qcu QiB Qdx Qap Ql1 Qav.
Import asm.
Import panLang.
Import Qig Q4m.
Import Parameters.
Definition Y7u(p:prog 64):=match p with|Store(Op Add[Var Global key;Const i])_=>bool_decide(key=strlit "ev") &&existsb(fun n=>bool_decide(i=n2w n))[48;56;80] |_=>false end.
Example dispatch_frame_shapes:scalar_store_scope Y7u YpK FEMPTY YaN=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_frame_nested:forallb(YaD Y7u YpK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRt a e:Y7u(Store a e)=true ->exists i,List.In i[48;56;80] /\a=Op Add[Var Global(strlit "ev");Const(n2w i)].
Proof.
intro Q;unfold Y7u in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Definition YbRu f:=existsb(fun g=>bool_decide(f=g)) (List.map strlit["charge_gas";"charge_state_gas";"compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Definition YbRv:=Eval vm_compute in grow_preparation 12(List.map strlit["acct_is_empty";"alloc";"get_delegated_code_address";"is_warm_address";"u256_is_zero"]).
Definition YbRw f:=existsb(fun g=>bool_decide(f=g))YbRv.
Definition Y4U(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example dispatch_readers_closed:forallb(YaD Y4U YbRw)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbRx a e:=YZW(Store a e)||Y7u(Store a e).
Example dispatch_keeps_ev:keeps_key(strlit "ev")YnL YaN=true.
Proof. vm_compute;reflexivity. Qed.
End QFM.
Module Qw3.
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
Import Qam QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qag Qcu QcI QiB Qdx Qap Qch Qav Qaa.
Import asm.
Import panLang.
Import Parameters.
Import Qs5.
Definition YqE f:=bool_decide(f=strlit "charge_gas")||bool_decide(f=strlit "charge_state_gas").
Definition fee_member f:=YqE f||bool_decide(f=strlit "add_sat").
Definition YbRy(a e:exp 64):=match a with|Op Add[Var Global k;Const i]=>bool_decide(k=strlit "ev")&&existsb(fun n=>bool_decide(i=n2w n))[64;72;184;192]&&YaeZ e|_=>false end.
Definition YbRz(p:prog 64):=match p with Store a e=>negb(YbRy a e)|StoreByte _ _=>true|_=>false end.
Example fee_store_table:forallb(YaD YbRz fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbS0(a e:exp 64):YbRy a e=true ->exists i,List.In i[64;72;184;192] /\a=YfP(strlit "ev")i/\YaeZ e=true.
Proof.
intro Q;unfold YbRy in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Head&Sc);apply Bool.andb_true_iff in Head as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Lemma YbS1 {F}(s:state 64 F)f args b ls rt ev addr:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yer ev ->w2n addr<w2n ev ->YqE f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YeI YbRz fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")YnL b=true).
{ apply(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold YqE in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaR _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRy a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbS0 a e Check)as(i&I& -> &Sc);destruct(Yaea _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdQ q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
assert(B:i<=192)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
- intros a e q dst At;pose proof(YaR _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
Import QFM.
Definition Yzw f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma YbS2 f:YbRu f=true ->YqE f=true \/Yzw f=true.
Proof.
unfold YbRu,YqE,Yzw;cbn[List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End Qw3.
Module Qa9y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaA QJ QaM QbY QcL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaM QcL.
Lemma YbS3 {F} root(start s t:state 64 F)key sh fn args q ret vs pc ls rt val mid:reached root start(DecCall key sh fn args q)s ->evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(Yz3 _ _ _ _ _ _ _ _ _ _ R E)as(vs2&p2&ls2&rt2&v2&z&last&A2&L2&_&B2&Site&_).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-;exact Site.
Qed.
Lemma YbS4 {F} root(start s t:state 64 F)fn args q ret vs pc ls rt value mid:reached root start(Seq(Call(Some(None,None))fn args)q)s ->evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args)in*;destruct(evaluate(call,s))as[[r|]u]eqn:Run.
{ injection E as -> <-;exfalso;exact(YiM call eq_refl _ _ _ Run). }
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs2&pc2&ls2&sh2&v2&z&A2&L2&B2&_& ->).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End Qa9y.
Module QwC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa5l QT QN QdS QU QZ QJ QaM QbY.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbB QaM Qad Qax.
Definition YbS5:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition YbS6:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] (Seq YbS5(Dec(strlit "frame")One(Const(n2w 0))Yd9)).
Example message_setup_shape:Ybk=Seq Skip YbS6.
Proof. reflexivity. Qed.
Local Opaque Yd9 guestAst Yi evaluate.
Lemma YbS7 {F} (s z:state 64 F)base pc ls sh value:code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+96<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,Y0m in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros j J;refine(YavA 96 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room Clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qa9y.
Theorem YbS8 {F} (s t:state 64 F)base ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->aligned 3 base ->evaluate(Ybk,s)=(Some(panSem.Return ret),t) ->exists(route last:state 64 F),reached Ybk s Yd9 route/\Ya route(strlit "out")base/\Yl route base 80=panSem.Word(n2w 0) /\ Yl route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n Yy/\ code route=Yi/\evaluate(Yd9,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached Ybk s YbS6 s)by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&p&ls&rt&val&u&v&Args&Look&Body&Rest& ->).
pose proof(YbS3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body)as AllocReach.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body)as Cu.
apply(Yd8 _ _(n2w 96)_)in Body;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as(hp&At&Reserve&Ceiling& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in At;rewrite Hp in At;injection At as<-.
pose proof(Reserve Lim)as Fits;change(w2n(n2w 96:word 64))with 96 in Fits.
assert(Room:w2n base+96<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(nd:=set_var _ _ _)in Rest;destruct(YrT _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&value&z&Args&L&Clear&Tail).
pose proof(YbS4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear)as BeforeFrame.
cbn[extra.OPT_MMAP eval]in Args;unfold nd in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(YbS7 nd z base pc ls sh value Cn L Align Room Clear)as Words.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval shape_of]in Tail.
lazymatch type of Tail with context[evaluate(Yd9,?st)]=>set(route:=st)in*end.
destruct(evaluate(Yd9,route))as[r last]eqn:R;destruct(bool_decide _)in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=Yi);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cn).
Qed.
End QwC.
Module Q1p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qam QaK QaO Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qk8.
Definition YbS9:=copy_fields[(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).
Lemma YbSA {F} (s t:state 64 F)di si tail out frame value ret:Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yl s frame si=panSem.Word value ->evaluate(copy_fields[(di,si)]tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\Yl u out di=panSem.Word value/\ forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(Yc4 _ _ _ _ _ _ R)as(u&Store&Tail).
destruct(Yvb _ _ _ _ Store)as(v&Read);pose proof(YbDR s frame si v value Frame Cell Read)as ->.
destruct(YbT _ _ _ _ _ _(Ybj s _ out(n2w di)O)Read Store)as(_&V&Keep).
exists u;exact(conj Tail(conj(proj1(Ybr _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem YbSB {F} (s t:state 64 F)out frame scratch saved ret:Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yl s frame 208=panSem.Word scratch ->Yl s frame 224=panSem.Word saved ->alignment.aligned 3 scratch ->Y0K scratch saved ->evaluate(YbS9,s)=(Some(panSem.Return ret),t) ->ret=ValWord out/\Yl t out 80=panSem.Word scratch/\ exists published,Yl t out 88=panSem.Word published/\Y0K scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(YbSA s t 80 208 _ out frame scratch ret O Frame S Run)as(u&Tail&L&SS&Keep).
assert(U:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact O).
assert(B:Ya u(strlit "frame")frame)by(unfold Ya;rewrite L;exact Frame).
assert(V:exists word,Yl u frame 224=panSem.Word word/\Y0K scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w))as[E|D].
- exists scratch;split;[unfold Yl;rewrite E;exact SS|].
destruct Safe as(Lo&Hi&_);unfold Y0K;repeat split;try assumption;lia.
- exists saved;unfold Yl;rewrite Keep by exact D;auto. }
destruct V as(word&Cell&Valid).
destruct(YbSA u t 88 224 _ out frame word ret U B Cell Tail)as(last&End&Loc&Mem&Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Loc,U in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(YdI out 80 88 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End Q1p.
Module Q1s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA QnL Qk8 Qiv Q1p Qxe QaN.
Definition YbSC:=match YbDP with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)YbSC=true/\YbDF(strlit "out")[72;16;24;8]YbSC=true/\ framed(strlit "frame")YbSC=true/\framed(strlit "out")YbSC=true.
Proof. vm_compute;auto. Qed.
Lemma YbSD {F} (s t:state 64 F)ret:evaluate(YbDP,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(YbSC,s)=(None,u) /\ evaluate(YbS9,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as(Flow&_);unfold YbSC in Flow.
lazymatch eval hnf in YbDP with Seq ?a(Seq ?b ?q)=>change(all_returns(fun _=>false)(Seq a b)=true)in Flow;cbn[all_returns]in Flow;apply andb_true_iff in Flow as[Fa Fb];intro E;change(evaluate(Seq a(Seq b YbS9),s)=(Some(panSem.Return ret),t))in E;destruct(YdO a _ s t ret(YPp(fun _=>false)(fun _=>False)ltac:(intros;discriminate)a Fa)E)as(v&A&Last);destruct(YdO b _ v t ret(YPp(fun _=>false)(fun _=>False)ltac:(intros;discriminate)b Fb)Last)as(u&B&Tail);exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail]end.
Qed.
Lemma YbSE {F} (s t:state 64 F)out frame scratch saved ret:Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yl s frame 208=panSem.Word scratch ->Yl s frame 224=panSem.Word saved -> (forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->Y0K scratch saved ->evaluate(YbDP,s)=(Some(panSem.Return ret),t) ->ret=ValWord out/\Yl t out 80=panSem.Word scratch/\ exists published,Yl t out 88=panSem.Word published/\Y0K scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(YbSD _ _ _ Run)as(u&Prefix&End).
destruct mark_prefix_checked as(_&Foot&Frame&Out).
assert(Keep:forall i,List.In i[208;224] ->Yl u frame i=Yl s frame i).
{ intros i In;exact(proj2(YbDM _ _ _ Foot s u None out _ O(fun j J=>Sep i j In J) (or_introl eq_refl)Prefix)). }
apply(YbSB u t out frame scratch saved ret).
- unfold Ya;rewrite(Ybg _ _ Out _ _ _ Prefix I);exact O.
- unfold Ya;rewrite(Ybg _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by(left;reflexivity);exact V.
- rewrite Keep by(right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End Q1s.
Module QyQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qam QaK QaO Qf0 Qdd QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax QnL Qk8 Q1s Qak Qaj.
Definition YbSF {F} (s:state 64 F)out scratch ret:=ret=ValWord out/\Yl s out 80=panSem.Word scratch/\exists published,Yl s out 88=panSem.Word published/\Y0K scratch published.
Lemma YbSG {F} (s t:state 64 F)out frame scratch saved ret:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yl s frame 208=panSem.Word scratch ->Yl s frame 224=panSem.Word saved -> (forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->Y0K scratch saved ->evaluate(YbDO,s)=(Some(panSem.Return ret),t) ->YbSF t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape))in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&value&mid&u&_&Look&Body&Tail& ->).
assert(D:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(M:memory mid=memory s).
{ pose proof(@YgH F(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))mid _ C Body)as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(U:Ya entry(strlit "out")out/\Ya entry(strlit "frame")frame)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,Yl entry frame i=Yl s frame i)by(intro i;unfold Yl;change(memory mid(frame+n2w i)%w=memory s(frame+n2w i)%w);rewrite M;reflexivity).
exact(YbSE entry u out frame scratch saved ret(proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A)Sep Align Safe Tail).
Qed.
Lemma YbSH {F} rows q(s t:state 64 F)out ret:Ya s(strlit "out")out ->evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s/\locals u=locals s/\ forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as[|[d i]rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(Yc4 _ _ _ _ _ _ Run)as(mid&W&T).
destruct(Yvb _ _ _ _ W)as(x&Read);destruct(YgT s _ x Read)as(w& ->).
destruct(YbT _ _ _ _ _ _(Ybj s _ out(n2w d)O)Read W)as(_&_&Keep).
pose proof(proj1(Ybr _ _ _ _ W))as L.
assert(Out:Ya mid(strlit "out")out)by(unfold Ya;rewrite L;exact O).
destruct(IH mid Out T)as(u&Q&C&Loc&Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i(or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem YbSI {F} (s t:state 64 F)out frame scratch saved ret:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yl s frame 208=panSem.Word scratch ->Yl s frame 224=panSem.Word saved -> (forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->Y0K scratch saved ->evaluate(Ylp,s)=(Some(panSem.Return ret),t) ->YbSF t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape)in R.
destruct(YbSH _ _ _ _ _ _ O R)as(u&Tail&Cu&Lu&Kept).
assert(Keep:forall i,List.In i[208;224] ->Yl u frame i=Yl s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn[YbDN List.In]in In;repeat destruct In as[E|In];try contradiction;injection E as<- <-;lia. }
apply(YbSG u t out frame scratch saved ret(eq_trans Cu C));try(unfold Ya;rewrite Lu;assumption).
- rewrite Keep by(left;reflexivity);exact S.
- rewrite Keep by(right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn[List.In]in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End QyQ.
Module QC3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qam QaK QaO Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax QbB QbQ Qaa.
Definition Yt7:=match create_branch with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>Skip end.
Fixpoint write_output(rows:list(N*exp 64)) :prog 64:=match rows with|[]=>panLang.Return(Var Local(strlit "out")) |(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest)end.
Definition YZQ:list(N*exp 64):=[ (32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48))); (64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:Yt7=write_output YZQ.
Proof. reflexivity. Qed.
Lemma YbSJ {F} rows(s t:state 64 F)base ret:Ya s(strlit "out")base ->empty_word s -> (forall d e,List.In(d,e)rows ->scalar_field[]e) ->evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->ret=ValWord base/\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as[|[d e]rest IH];intros s Out Empty Fields Run.
- cbn[write_output]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Out in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate].
- destruct(Yc4 _ _ _ _ _ _ Run)as(mid&W&Tail).
destruct(Yvb _ _ _ _ W)as(v&V).
destruct(Yawz[]s e v ltac:(intros k H;contradiction)Empty(Fields d e(or_introl eq_refl))V)as(w& ->).
destruct(YbT _ _ _ _ _ _(Ybj s _ _(n2w d)Out)V W)as(_&_&Other).
destruct(Ybr _ _ _ _ W)as(L&G).
destruct(IH mid ltac:(unfold Ya;rewrite L;exact Out)ltac:(unfold empty_word;rewrite G;exact Empty)ltac:(intros j x H;apply(Fields j x(or_intror H)))Tail)as(Ret&Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem YbSK {F} (s t:state 64 F)base ret:Ya s(strlit "out")base ->empty_word s ->w2n base+96<=dimword 64 ->evaluate(Yt7,s)=(Some(panSem.Return ret),t) ->ret=ValWord base/\forall i,List.In i[80;88] ->Yl t base i=Yl s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YZQ ->scalar_field[]e).
{ intros d e H;cbn[YZQ List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSJ _ _ _ _ _ Out Empty Flds Run)as(Ret&Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YZQ List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as<- <-;auto. }
apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
Qed.
End QC3.
Module QcZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qa5 QnL Qak QbB QfX QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QfF QbX Qap.
Definition Ypy(name:mlstring)(p:prog 64):=match p with|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=Yh guestFn_process_create_message.
Definition YbSL name root:=match prefix_target(Ypy name)[]root with|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yjy:=YbSL(strlit "process_message")creation_body.
Example creation_child_site:prefix_target(Ypy(strlit "process_message"))[]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjy).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child")Yjy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yp1 {F} key fn es q(s t:state 64 F)ret vs pc ls rt v z:evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as(X&Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma YbSM {F} k sh fn args q(s t:state 64 F)ret vs b ls rt val mid last:evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs2&b2&l2&r2&v2&m2&u&A2&L2&B2&Q2& ->).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-;rewrite Q in Q2;injection Q2 as<-;reflexivity.
Qed.
Theorem YbSN {F} root(start s t:state 64 F)p name args ps callee tail ret:code s=Yi ->reached root start p s ->prefix_target(Ypy name)[]p=Some(DecCall(strlit "child")One name args tail) ->FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists child entry mid body_start last,ret=ValWord child/\reached root start callee entry/\ evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start/\ memory body_start=memory mid/\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(Yhh _ _ _ _ Prefix _ _ _ _ _ Site Run)as(b&end_&P&At&_&E).
destruct(YsJ _ _ _ _ _ P _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
assert(Cb:code b=Yi)by(rewrite(YlT _ _ _ _ At),<-(YlT _ _ _ _ Site);exact C).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(child& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st)in*end.
pose proof(YbQs 12(strlit "child")tail Check body_start last(Some(panSem.Return ret))child ltac:(unfold body_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Exec)as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory end_)in M;rewrite M.
exact(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End QcZ.
Module Qd7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QcT QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qdk Qaf QU QiB QaW QbX Qda QaM Qaj QcZ Qa5.
Definition invokes_name fn(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition YbSO fn(f:funname):=bool_decide(f=fn).
Definition YbSP(p:prog 64):=match p with Seq(If(Cmp asm.Lower(Const w)_) (Raise _ _)_) (Seq panLang.Skip(Dec k _ _ _))=>bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition YbSQ(p:prog 64):=match p with DecCall k _ f[] (Dec d _ _(Seq(Call _ g _)_))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition YbSR(p:prog 64):=match p with Seq panLang.Skip(DecCall k _ f[Const n] (Seq(Call _ g _) (Dec d _ _ _)))=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition Ysd f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition YfG:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]Yjy.
Definition Yh5:=match prefix_target Yol[] (Yh guestFn_process_unchecked_system_transaction)with Some q=>q|None=>panLang.Skip end.
Definition YUT fn:=Ye1(invokes_name fn)QG.entry_call.
Definition YbSS mark fn body(arg:mlstring) (sites:list(prog 64)):=YBi mark Ymx(YbSO fn) /\mark body=true/\mark QG.entry_call=false/\ excludes_site(Yiw mark Ymx)(fun _=>true)QG.entry_call=true/\ FLOOKUP Yi fn=Some([(strlit "msg",One)],(body,One)) /\YUT fn=sites/\ List.Forall(fun site=>YJ site fn[Var Local arg])sites.
Example process_callers:YbSS YbSP(strlit "process_message")Ycq(strlit "msg") [YfG;Ysd(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:YbSS YbSQ(strlit "process_create_message")creation_body(strlit "msg") [Ysd(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:YbSS YbSR(strlit "process_message_call") (Yh guestFn_process_message_call) (strlit "m") [Yh5;YcT].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque Yi guestAst.
Theorem YbST {F} mark fn body arg sites(start en:state 64 F)msg:YbSS mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->Ya en(strlit "msg")msg ->exists p s,List.In p sites/\reached QG.entry_call start p s/\Ya s arg msg/\Yx en=Yx s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R Ptr.
destruct(Ygm _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbSO in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc7 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUT fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YJ]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate].
unfold Ya in Ptr;cbn[set_locals locals]in Ptr;change(Some v=Some(ValWord msg))in Ptr;injection Ptr as ->.
exists p,s;auto.
Qed.
End Qd7.
Module Qg6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QbX QaM QcZ Qd7 QaX.
Definition YbSU f(p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition YbSV(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition YbSW:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition Y2B:=YbSW++[conditional_no].
Definition YbSX:=YbSW++[conditional_yes;binding_tail;seq_second].
Definition YbSY:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition YhO:=Yh guestFn_process_message_call.
Example ordinary_route_checked:unique_route Y2B(YbSU(strlit "process_message"))YhO(Ysd(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route YbSX(YbSU(strlit "process_create_message"))YhO(Ysd(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route YbSY YbSV creation_body YfG.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qg6.
Module Qa9z.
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
Import QT QU QaO Qa1 QN QbC Qbe Qvf QaZ Qaa QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 QaK.
Definition YbSZ byte k:prog 64:=if byte:bool then StoreByte(YaXE k)(panLang.Const(n2w 0))else Store(YaXE k)(panLang.Const(n2w 0)).
Inductive clear_block(d:N):prog 64->Prop:= |clear_advance:clear_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d))) |clear_write byte k tail:k<d ->clear_block d tail ->clear_block d(Seq(YbSZ byte k)tail).
Lemma YbSa {F} d p:clear_block d p ->forall(s t:state 64 F)dst x size,Ya s(strlit "dst")dst ->Ya s(strlit "i") (n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 ->evaluate(p,s)=(None,t) ->Yeh s t(w2n dst)size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct(Yc5 _ _ _ _ E)as(? &_& ->);intros a R;reflexivity.
- destruct(Ya5 _ _ _ _ E)as(u&Put&Tail).
pose proof(YaXF s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
assert(Post:locals u=locals s/\ Yeh s u(w2n dst)size).
{ destruct byte;cbn[YbSZ]in Put.
- destruct(YG3 _ _ _ _ _ _ _ A Inside Put)as(L&_&O);auto.
- split;[exact(proj1(Ybr _ _ _ _ Put))|intros a R].
destruct(YbT _ _ _(panLang.Const(n2w 0))_(n2w 0)A eq_refl Put)as(_&_&Other);apply Other;intros ->;lia. }
destruct Post as(L&O);assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite L;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite L;exact X).
intros a Range;rewrite(IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first[apply clear_advance|lazymatch goal with|-clear_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ true k) | |-clear_block _(Seq(StoreByte _ _)_)=>apply(clear_write _ true 0) | |-clear_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ false k) | |-clear_block _(Seq(Store _ _)_)=>apply(clear_write _ false 0)end;[lia|check_clear_block]].
Lemma YbSb {F} dst size full d p:clear_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d -> (full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 -> @YaXH F dst size(While(chunk_guard(strlit "i") (strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t(x&Bound&Cur&D).
remember(size-x)as rem;revert x Heqrem s t Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Y2T _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as<-;split;[exists x;auto|intros a R;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Ya3e p(dec_clock s)Ordinary)as R;rewrite B in R;destruct r;contradiction||discriminate E. }
destruct Cur as[I Narg];pose proof(YbSa d p Shape(dec_clock s)u dst x size D I Go Cap B)as Mem.
pose proof(YqD _ _ _ Step(dec_clock s)_ I)as I';rewrite B in I';cbn[Ywl]in I';rewrite word_add_n2w in I'.
pose proof(YqD _ _ _ Out(dec_clock s)_ D)as D';rewrite B in D';cbn[Ywl]in D';rewrite(proj1 WORD_ADD_0)in D'.
pose proof(YqD _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B in N';cbn[Ywl]in N';rewrite(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(C&M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma YbSc {F} (s t:state 64 F)dst size ret:Ya s(strlit "dst")dst ->Ya s(strlit "n") (n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n dst)size.
Proof.
intros D Len Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Run& ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
assert(C:Y9H start dst size)by(exists 0;split;[lia|];unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(Yeh start last(w2n dst)size).
eapply(YaXN dst size);[| |exact C|exact Run].
2:{ apply YaXN;[|apply YaXN;[|intros st en v _ R;rewrite(Yqg _ _ _ R);intros a H;reflexivity]].
all:split;[apply YaXK;reflexivity|].
all:first[apply(YbSb dst size true 8)|apply(YbSb dst size false 1)]; [check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room]. }
apply YaXM,YaXL.
all:split;[apply YaXK;reflexivity|].
all:first[apply(YbSb dst size true 32)|apply(YbSb dst size true 8)]; [check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qa9z.
Module Qre.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr7 Qa9z QdS Qeu Ql3 Qab.
Lemma YbSd {F}:@Ql3.global_frame F(Yh guestFn_memzero).
Proof. apply Yabs;repeat first[apply Yabq|apply Yabr|apply(@Ya8f F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition YHF dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma YRw {F} (s t:state 64 F)dst len base size:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(YHF dst len,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n base)size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn[YHF evaluate_body extra.OPT_MMAP]in E;rewrite D,N in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Y0m in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memzero,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
split;[reflexivity|split].
- exact(YbSd entry u _ C R).
- exact(YbSc entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qre.
Module QqE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM Qd7 QaX QaN QZ Qa2 Qax Qa7 Qg6 Qar Qad Qiw Qre QsS Qaa Qbe QbB QbX.
Import Parameters.
Import lemmas.
Definition Y1a {F}(s:state 64 F)msg:=exists hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\w2n msg+176<=w2n hp/\Ybw s msg 40<=200000000.
Lemma YbSe {F}(s:state 64 F)msg:Y1a s msg ->YbR6 s msg.
Proof. intros(hp&fp&sp&Ptr&Ord&End&Cap);split;[exists hp,fp,sp;auto|split;[unfold YbD in Ord;lia|exact Cap]]. Qed.
Definition YpR:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition YbSf:=YHF(loc "out")(Const(n2w 96)).
Definition YbSg:=Dec(strlit "frame")One(Const(n2w 0))Yd9.
Definition YbSh:=Seq YbSf YbSg.
Definition YbSi:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]YbSh.
Lemma YbSj:YhO=Seq panLang.Skip YbSi.
Proof. reflexivity. Qed.
Lemma YHH {F} ds rest p(s:state 64 F)q t:follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u/\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b&u&D&E&R);destruct(IH _ _ R)as(c&v&L&S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque Yd9 evaluate Yi guestAst.
Lemma YbSk {F} (s t:state 64 F)q msg:code s=Yi ->Ya s(strlit "msg")msg ->Y1a s msg ->follows_route YpR YhO s q t ->q=Yd9/\Ya t(strlit "msg")msg/\Y1a t msg.
Proof.
intros C Msg(hp&fp&sp&P&O&End&Gas)H;rewrite YbSj in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbSi in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yac hp(n2w 96)))in Room.
unfold YbSh in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbSf,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YRw st u(loc "out")(Const(n2w 96))hp 96 Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yac hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbSg in Decl;inversion Decl;subst;split;[reflexivity|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+exists(Yac hp(n2w 96)),fp,sp;split;[unfold YaH;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold Ybw,Yl in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
*cbn[set_var set_locals memory]in*;rewrite Mem;exact Gas.
*left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YbSl {F}(s t:state 64 F):follows_route[seq_first;conditional_no]Yd9 s(Ysd(strlit "process_message"))t ->t=s.
Proof.
intros H;rewrite(proj2 Ysu)in H.
destruct H as(p&u& [= <-] &First&q&last& [= <-] &Branch&_& <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma YV7 {F} (entry u:state 64 F)p:code entry=Yi ->follows_route YpR YhO entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=Yd9.
Proof.
intros C Prefix;rewrite YbSj in Prefix.
destruct Prefix as(o&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&tail& [= <-] &Decl&Q&T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbSi in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;discriminate L end.
- unfold YbSh in Clear;inversion Clear;subst;unfold YbSg in Decl;inversion Decl;subst.
match goal with E:evaluate(YbSf,_)=(None,_) |- _=>pose proof(QaN.Ybg(strlit "msg")YbSf eq_refl _ _ _ E Logic.I)as Keep end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QqE.
Module Qkf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qar Qad Qiw Qbe QbX.
Import Parameters.
Import lemmas.
Import QqE QdS Qlg QeM.
Definition Yqk {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,YaH s hp fp sp/\YbD hp fp sp/\w2n msg+176<=w2n hp.
Lemma Y38 {F}(s t:state 64 F)msg:globals t=globals s ->Yqk s msg ->Yqk t msg.
Proof. intros G(hp&fp&sp&Ptr&Ord&Range);exists hp,fp,sp;split;[unfold YaH;rewrite G;exact Ptr|auto]. Qed.
Lemma YbSm {F}(s:state 64 F)msg:Yqk s msg ->Ybw s msg 40<=200000000 ->Y1a s msg.
Proof. intros(hp&fp&sp&Ptr&Ord&Range)Gas;exists hp,fp,sp;auto. Qed.
Theorem YbSn {F}(s t:state 64 F)ret:code s=Yi ->YZ s ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg/\Yqk t msg.
Proof.
intros C(hp&fp&sp&Ptr&Ord)E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)u hp fp sp _ C Ptr Ord L B)as(-> &Room&New&Order&Mem).
change(w2n hp+176<=w2n(Yac hp(n2w 176)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
destruct(YaGi entry z hp _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)L2 ltac:(unfold YbD in Ord;tauto)ltac:(pose proof(w2n_lt(Yac hp(n2w 176)));lia)Clear)as(G&_).
pose proof(Yvs _ _ _ _ End)as V;change(Ya entry(strlit "m")hp)in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last;exists hp;split;[reflexivity|].
exists(Yac hp(n2w 176)),fp,sp;split;[unfold YaH;change(YaH z(Yac hp(n2w 176))fp sp);unfold YaH;rewrite G;exact New|auto].
Qed.
End Qkf.
Module QaA0.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QaP QbA.
Open Scope N_scope.
Section Analysis.
Variable charge:prog 64 ->N.
Variable allowance:mlstring ->N.
Definition YbSo(p:prog 64) :=match p with|Call _ _ _|DecCall _ _ _ _ _|Store _ _=>charge p|_=>0 end.
  Fixpoint event_quote(p:prog 64) :option N:=match p with|Seq x y=>Yn4(event_quote x) (event_quote y) |If _ x y=>YyZ N.max(event_quote x) (event_quote y) |Dec _ _ _ b=>event_quote b|While _ b=>match event_quote b with Some 0=>Some 0|_=>None end|Call(Some(_,Some(_,(_,h))))f _|DecCall _ _ f _ h=>Yix(YbSo p+allowance f) (event_quote h) |Call _ f _=>Some(YbSo p+allowance f) |_=>Some(YbSo p)end.
Definition YbSp(f:mlstring) (p:prog 64) :=match event_quote p with Some n=>n<=?allowance f|None=>false end.
Definition table_ok(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) :=forall f args p sh,FLOOKUP tab f=Some(args,(p,sh)) ->YbSp f p=true.
Lemma YbSq rows tab:forallb(fun row=>YbSp(fst row) (fst(snd(snd row))))rows=true ->table_ok tab ->table_ok(FUPDATE_LIST tab rows).
Proof.
revert tab;induction rows as[|[f[args[p sh]]]rows IH];intros tab Q T;[exact T|].
apply Bool.andb_true_iff in Q as[B Q]. apply IH;[exact Q|].
intros fn ps body ret L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[->|].
- injection L as<- <- <-;exact B.
- eapply T;exact L.
Qed.
Hypothesis guest_checked:table_ok Yi.
Section Soundness.
Context {F:Type}.
Local Opaque Yi evaluate.
End Soundness.
End Analysis.
End QaA0.
Module QaA1.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP.
Open Scope N_scope.
Import QaA0.
Definition system_entry:=strlit "process_unchecked_system_transaction".
Definition YbSr(p:prog 64) :N:=match p with|Call _ f _|DecCall _ _ f _ _=>if decide(f=system_entry)then 1 else 0|_=>0 end.
Definition body_allowance(f:mlstring) :N:=if decide(f=strlit "process_checked_system_transaction")then 1 else if decide(f=strlit "process_general_purpose_requests")then 4 else if existsb(fun n=>bool_decide(f=n)) [strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]then 6 else 0.
Definition YbSs:table_ok YbSr body_allowance Yi.
Proof. apply YbSq;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End QaA1.
Module Qfr.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QT Qa3D.
Open Scope N_scope.
Definition YbSt(bank:bool) :N:=if bank then 97920*16 else 30000000.
Definition YbSu(bank:bool) :exp 64:=if bank then Panop Mul[Const(n2w 97920);Const(n2w 16)]else Const(n2w 30000000).
Definition YbSv(bank:bool) :prog 64:=Store(Op Add[Var Local(strlit "m");Const(n2w(if bank then 48 else 40))]) (YbSu bank).
Lemma YbSw {F} bank(s:state 64 F) :eval s(YbSu bank)=Some(ValWord(n2w(YbSt bank))).
Proof. destruct bank;reflexivity. Qed.
End Qfr.
Module Qdy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QbX Qda QaM Qdh Qa5 Qd7 QaX.
Fixpoint spine_route(mark:prog 64->bool)(p:prog 64):list lexical_edge:=if mark p then[]else match p with|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[]end.
Definition YPe(p:prog 64):=match p with DecCall _ _ f _(Seq panLang.Skip(Seq(Call _ g _)_))=>bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition YRa(p:prog 64):=match p with DecCall _ _ f _(Dec k _ _ _)=>bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition YbSx:=match find_binding(strlit "m")(Yh guestFn_process_unchecked_system_transaction)with Some p=>p|None=>panLang.Skip end.
Definition Y2C:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition YbSy:=spine_route YPe YbSx.
Definition YbSz:=spine_route YRa Y2C.
Example system_constructor_route:unique_route YbSy YPe YbSx Yh5.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route YbSz YRa Y2C YcT.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdy.
Module Qu1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qkf QaK QdV Qfr QmJ.
Definition YbT0 {F}(paid:bool)(s:state 64 F)msg:=mapped s/\Ya s(strlit "m")msg/\Yqk s msg/\ (paid=true ->Yl s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F)msg,YbT0 paid s msg ->follows_route ds p s Yh5 last ->YbT0 true last msg.
Definition YbT1 {F} paid next p:=forall(s t:state 64 F)msg,YbT0 paid s msg ->evaluate(p,s)=(None,t) ->YbT0 next t msg.
Lemma YbT2 {F} paid next a b ds:a<>b ->@YbT1 F paid next a -> @system_phase F next ds b ->@system_phase F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q&u& [= <-] &Edge&Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma YbT3 {F} paid next s t msg off rhs:YbT0 paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) -> (next=true ->Yl t msg 40=panSem.Word(n2w 30000000)) ->YbT0 next t msg.
Proof.
intros(Map&M&Region&_)W Keep;destruct(Ybr _ _ _ _ W)as(L&G).
split;[eapply YI;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(Y38 s t msg G Region)|exact Keep]]].
Qed.
Lemma YbT4 {F} off rhs:@YbT1 F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply YbT3;[exact H|exact W|discriminate]. Qed.
Lemma YbT5 {F}:@YbT1 F false true(YbSv false).
Proof.
intros s t msg H W;eapply YbT3;[exact H|exact W|intro _H].
exact(proj1(proj2(YbT _ _ _ _ _ _(Ybj _ _ _ _(proj1(proj2 H))) (YbSw false s)W))).
Qed.
Lemma YbT6 {F} off e:40<off<176 ->@YbT1 F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply YbT3;[exact H|exact W|intro _H].
destruct H as(Map&M& (hp&fp&sp&Ptr&Ord&End) &Gas).
specialize(Gas eq_refl);unfold Yl in Gas|-*;rewrite<-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YtE s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybj _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma YbT7 {F}:@YbT1 F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as<-;exact H. Qed.
Lemma YbT8 {F}:@system_phase F true[]Yh5.
Proof. intros s last msg H(_& <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new -> @system_phase F true ds b ->@system_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg(Map&M& (hp&fp&sp&Ptr&Ord&End) &Paid) (q&u& [= <-] &Edge&Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(proj1(YbDo _ _ _ _ _ _ _(msg+n2w 40)%w L Map B))as Frame;pose proof(YI _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold Yl;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End Qu1.
Module QtN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM Qd7 QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qdy Qu1.
Definition system_fields:=match YbSx with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YPe system_fields.
Lemma YbT9:YbSx=DecCall(strlit "m")One(strlit "msg_new")[]system_fields/\YbSy=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma YbTA {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first[exact YbT8|eapply YbT2;[discriminate|first[apply YbT5|apply YbT4|apply YbT6;split;reflexivity|apply YbT7]|]|apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps Yh5 Yi.
End QtN.
Module QaA2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qaj.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect(p:prog 64):bool:=match p with|Seq a b=>(YmY allow a&&single_effect b)||(single_effect a&&YmY allow b) |If _ a b=>single_effect a&&single_effect b|Dec _ _ _ b=>single_effect b|DecCall _ _ f _ b=>allow f&&single_effect b|Call(Some(None,None))f _=>allow f||bool_decide(f=writer) |_=>YmY allow p end.
Context {F:Type} (env:@read_env F allow).
Local Opaque Yi evaluate YmY.
End SingleEffect.
End QaA2.
Module QaA3.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN Qaj Qdb Qa2e QkO QT.
Lemma YbTB {F}:@Y59 F(Yh guestFn_precompile_index).
Proof.
apply(@YgH F(grant(strlit "is_zero_bytes")no_reads)).
- apply Ya8i;[apply Yh3|].
apply(Ya8h no_reads _ _ _ _ YaUd Yh3);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma YbTC:FLOOKUP Yi(strlit "precompile_index")=Some([(strlit "addr",One)],(Yh guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End QaA3.
Module QaA4.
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
Import QT QN QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj Qa6o.
Lemma frame_values_preserved {F} (s t:state 64 F):Yx t=Yx s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yx in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yl in*;rewrite Mem,Gl;auto 8.
Qed.
End QaA4.
Module QaA5.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import QJ Qaj.
Open Scope N_scope.
  Fixpoint needs_call_data(p:prog 64):bool:=match p with|panLang.Skip|panLang.Return _=>false|Seq a b=>needs_call_data a||needs_call_data b|_=>true end.
Section Context.
Context {F:Type} (P:state 64 F->Prop) (keep:forall s t,Yx t=Yx s ->P s ->P t) (allow:mlstring->bool) (env:@read_env F allow).
End Context.
End QaA5.
Module QZZ.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA3 QdI Qa2i QJ Q7i QT QN Qaj Qdb.
Open Scope N_scope.
Local Opaque Yi.
Definition YbTD:=grant(strlit "precompile_index")no_reads.
Lemma YbTE {F} f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) -> @Y59 F b -> @Y58 F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_&&_)%bool;[injection L as<- _ _;exact B|discriminate L].
Qed.
Lemma YbTF {F}:@read_env F YbTD.
Proof.
apply Ya8i;[exact Yh3|].
exact(YbTE _ _ _ _ YbTC YbTB).
Qed.
Local Opaque YahU Yi Yly.
End QZZ.
Module QaA6.
Import asm.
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
Import Qea Qam QT Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QjK QbJ Qbr Qaa Qap QmZ.
Lemma YbTG {F} (s t:state 64 F)ev rec tail offset:YaC s ev rec tail ->Ykn ev rec tail ->offset<280 ->~List.In offset Yay0 ->globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)=Yhk s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Chain)Place Bound Unused G Write;destruct(Yaz6 _ _ _ Place)as(Room&Head&Stack).
assert(Outer:forall a,Yaxv ev a ->a<>(ev+n2w offset)%w)by(intros a Far;exact(YWr _ _ _ Far Room Bound)).
assert(Cells:YYy((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f[<-|In].
- split.
+intros i I Eq;apply(f_equal w2n)in Eq;assert(i<280)by(cbn[Yay0 List.In]in I;intuition lia).
cbn[fst]in Eq;rewrite !Yq in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+intros i I;apply Outer;exact(Head i I).
- exact(Yaz5 tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(Yay4 _ _ _ _ _ _ Chain(fun f I=>proj2(Cells f I))Write).
- exact(Y83 _ _ _ _ Cells Write).
Qed.
Lemma YbTH {F} (s t:state 64 F)ev rec tail offset e r:YaC s ev rec tail ->Ykn ev rec tail ->offset<280 ->~List.In offset Yay0 -> (forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(Store(YfP(strlit "ev")offset)e,s)=(r,t) ->locals t=locals s/\YaC t ev rec tail/\Yhk t((ev,rec)::tail)=Yhk s((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YdQ s _ ev offset(proj1 Ch))in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as _<-;auto].
destruct(Scalar v V)as(w& ->);cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec _)in E;injection E as _<-;[|auto].
split;[reflexivity|];lazymatch goal with|-YaC ?u _ _ _/\ _=>apply(YbTG s u ev rec tail offset Ch Place Bound Unused eq_refl)end.
intros a Apart;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QaA6.
Module QaA7.
Import asm.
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
Import QN QT QU Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QbJ Qbr QQ Qap QmZ Qaj Qdd QgI QgH Qym Qa9E.
Definition YbTI {F} ev rec tail cap(s:state 64 F):=YaC s ev rec tail/\Yhk s((ev,rec)::tail)<=cap.
Definition YbTJ {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Lemma YbTK {F} key keys(s t:state 64 F)w:YbTJ keys s ->YbTJ(key::keys) (set_var key(ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key))as[->|Dif].
- exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as[Eq|In];[congruence|];destruct(K x In)as(v&W);exists v;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys(e:exp 64):bool:=match e with|Var Local k=>existsb(fun x=>bool_decide(x=k))keys|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma YbTL {F} keys(s:state 64 F)e:YbTJ keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn[word_value]in Check;try discriminate Check.
- injection Read as<-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as(x&In&Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In)as(w&W);cbn[eval]in Read;rewrite W in Read;injection Read as<-;eauto.
- destruct s0;try discriminate Check;exact(YgT _ _ _ Read).
- exact(Yyk _ _ _ _ Read).
Qed.
Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@YbTI F ev rec tail cap.
Lemma YbTM(s t:state 64 F):Yx t=Yx s ->ok s ->ok t.
Proof. intros Eq[Ch B];destruct(YtL s t _ _ _ Eq Ch)as(Ct&W);split;[exact Ct|lia]. Qed.
Hypothesis Place:Ykn ev rec tail.
Definition YbTN(allow:mlstring->bool):=forall f vs b ls sh(s t:state 64 F)r,allow f=true ->lookup_code Yi f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma YbTO {f} : @Y58 F f ->forall vs b ls sh(s t:state 64 F)r,lookup_code Yi f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M[Ch B]Run.
pose proof(Pure vs b ls sh L(set_locals ls(dec_clock s))t r(proj1 M)Run)as Same.
destruct(YtL s t _ _ _ Same Ch)as(Ct&W);split;[exact Ct|lia].
Qed.
Lemma YbTP vs b ls sh(s t:state 64 F)r:lookup_code Yi(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M[Ch B]Run;unfold lookup_code in L.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:A in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v])by(inversion T as[|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as[v ->];destruct(Yayr _ _ T)as(amount& ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YtL s st _ _ _ eq_refl Ch)as(Ch' &Same);destruct(YbNr st t ev rec tail amount r M Ch' Place eq_refl Run)as(Ct&W);change(Yhk st((ev,rec)::tail))with(Yhk s((ev,rec)::tail))in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End QaA7.
Module QaA8.
Import asm.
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
Import Qcf QAw.
Open Scope N_scope.
Import Qam QT QU Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QjK Qbr QQ Qap QmZ Qaj QaA6 QgI Qdb QaA7 Qcf.
Definition write_field keys offsets(a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets&&word_value keys e|None=>false end.
Definition YbTQ calls keys offsets(p:prog 64):=match p with|Store a e=>write_field keys offsets a e|Call(Some(None,None))f _=>calls f|_=>false end.
Fixpoint cap_check calls keys offsets(p:prog 64):bool:=match p with|Dec k One _ b=>cap_check calls(k::keys)offsets b|DecCall k One f _ b=>calls f&&cap_check calls(k::keys)offsets b|Seq a b=>YbTQ calls keys offsets a&&cap_check calls keys offsets b|If _ a b=>cap_check calls keys offsets a&&cap_check calls keys offsets b|panLang.Return _|panLang.Skip|Raise _ _=>true|_=>YbTQ calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=YfP(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold YfP;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@YbTI F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:Ykn ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280/\~List.In i Yay0.
Hypothesis Env:@YbTN F ev rec tail cap calls.
Ltac YbTR st H:=eapply(YbTM ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:YbTQ calls keys offsets p=true ->forall(s t:state 64 F)r,mapped s ->YbTJ keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t/\(r=None ->locals t=locals s).
Proof.
destruct p;cbn[YbTQ];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr)as[off|]eqn:Addr in Q;[pose proof(field_address _ _ Addr)as Eq;subst addr|discriminate Q]end;apply Bool.andb_true_iff in Q as[A S];apply existsb_exists in A as(i&In&Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off)in*.
destruct(Off i In)as(B&Unused);destruct Ch as(Chain&Limit).
destruct(YbTH start fin ev rec tail i _ r Chain Place B Unused(YbTL keys start _ K S)E)as(Loc&Ct&Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as[[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;split;[YbTR start Ch|discriminate]].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;split;[YbTR start Ch|discriminate]].
destruct(clock start=?0);[injection E as<- <-;split;[YbTR start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as<- <-;split;[YbTR u Cu|discriminate]].
destruct(negb _)in E;injection E as<- <-;split;try(YbTR u Cu);auto;discriminate.
Qed.
Theorem YbTS p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F)r,mapped s ->YbTJ keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(YgH _ Yh3 pc eq_refl start fin r(proj1 M)E)as Same;exact(YbTM ev rec tail cap start fin Same Ch)end].
- destruct s;cbn[cap_check YbTQ]in Q;try discriminate;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[v|];[|injection E as _<-;exact Ch];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as _<-;exact Ch].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[out u]eqn:B;injection E as<- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st)by(YbTR start Ch);pose proof(IHp _ Q st u out M(YbTK _ _ start start w K)Cs B)as Cu;YbTR u Cu end.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start))as[out u]eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B)as(Cu&Loc).
destruct out;[injection E as _<-;exact Cu|];refine(IHp2 keys D u fin r(YI _ _ _ _ B M)_ Cu E).
intros k In;destruct(K k In)as(w&W);exists w;unfold Ya;rewrite Loc;auto.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[[[w]| | ]|];try solve[injection E as _<-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn[cap_check YbTQ]in Q;try discriminate;apply Bool.andb_true_iff in Q as[A D].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _<-;exact Ch].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as _<-;exact Ch].
destruct(clock start=?0);[injection E as _<-;YbTR start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;YbTR u Cu].
destruct(_&&_)%bool eqn:S;[apply Bool.andb_true_iff in S as[S _];apply bool_decide_spec in S|injection E as _<-;YbTR u Cu].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[o y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st)by(YbTR u Cu);pose proof(IHp _ D st y o(YI _ _ _ _ B M) (YbTK _ _ start u w K)Cs Y)as Cy;YbTR y Cy end.
Qed.
End Check.
End QaA8.
Module Q8M.
Import asm.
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
Import QT Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr Qap QmZ Qaj QgI Qdb QaA7.
Definition arithmetic_reads:=grant(strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma YbTT {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@Y58 F(strlit "add_sat")).
{ apply(Ya8h no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_add_sat)One);[vm_compute;reflexivity|exact Yh3|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads))by(apply Ya8i;[exact Yh3|exact A]).
assert(B:@Y58 F(strlit "ceil32")).
{ apply(Ya8h(grant(strlit "add_sat")no_reads)_[(strlit "v",One)] (Yh guestFn_ceil32)One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)))by(apply Ya8i;assumption).
unfold arithmetic_reads;apply Ya8i;[exact E2|].
apply(Ya8h(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))_[(strlit "n",One)] (Yh guestFn_words_of)One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition YbTU:=grant(strlit "charge_gas")arithmetic_reads.
Lemma YbTV {F} ev rec tail cap:Ykn ev rec tail -> @YbTN F ev rec tail cap YbTU.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold YbTU,grant in A.
destruct(decide _)as[<-|Other].
- exact(YbTP ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(YbTO ev rec tail cap(YbTT f A)vs b ls sh s t r L M Ch Run).
Qed.
End Q8M.
Module QaA9.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj Qab Qa2 Qa2i Qdb.
Fixpoint precompile_target p(plan:pre_plan p)idx:option mlstring:=match plan with|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p(plan:pre_plan p):bool:=match plan with Last q=>YmY no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End QaA9.
Module QaAA.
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
Import QN QFw Qa8 QbA Qbn Qao QT QQ.
Open Scope N_scope.
Import asm.
Import QCq Qa1M Qa1O Qjl QbT Qn0 Qa0X.
Definition outer_step(p:prog 64):=match p with Seq(Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit(p:prog 64) :option(prog 64) :=match p with|While _ b=>if outer_step b then Some p else outer_visit b|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit(Yh guestFn_divmnu)with Some p=>p|_=>panLang.Skip end.
Definition YbTW:=match outer_loop with While _(Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape:outer_loop=While(positive_guard(strlit "j")) (Seq(YyE(strlit "j"))YbTW).
Proof. reflexivity. Qed.
Definition YbTX n:=1+(YA(YyE(strlit "j"))+declaration_work YbTW n).
Lemma YbTY {F} n:Yb5C=Some n -> @Yb1 F YA(Seq(YyE(strlit "j"))YbTW) (YbTX n).
Proof.
intros Price s r t k M E ok W.
refine(Yr1 s _ _(YA(YyE(strlit "j")))_ _ _ r t k E ok W).
- intros out fin v;apply(YdY _ YaIn(YyE(strlit "j"))_ eq_refl s out fin v M).
- intros u Run;apply YWZ.
pose proof(YI _ _ _ _ Run M)as U.
cbn[YbTW outer_loop outer_visit outer_step Yh guestFn_divmnu body after_declarations];intros a _ b _ c _ q _ rh _.
intros out fin v;apply(Yb5E n Price(set_var(strlit "rhat")rh(set_var(strlit "qhat")q(set_var(strlit "ujn2")c(set_var(strlit "ujn1")b(set_var(strlit "ujn")a u)))))out fin v U).
Qed.
Definition YbTZ g p:=if outer_step p then option_map(fun n=> (YA(While g p)+YbTX n)*YaIo)Yb5C else division_loop_extra 2 g p.
Definition YbTa:=normal_quote_using YbTZ YaIm(Yh guestFn_divmnu).
Lemma YbTb {F} extra:YbTZ(positive_guard(strlit "j")) (Seq(YyE(strlit "j"))YbTW)=Some extra -> @Yb1 F YA outer_loop(YA outer_loop+extra).
Proof.
unfold YbTZ;change(outer_step(Seq(YyE(strlit "j"))YbTW))with true.
destruct Yb5C as[n|]eqn:Price;[intros[= <-]|discriminate].
rewrite outer_shape;apply YaIq;[reflexivity|apply YbTY,Price].
Qed.
Lemma YbTc {F}:@loop_obligations YbTZ F(Yh guestFn_divmnu).
Proof.
cbv[Yh guestFn_divmnu body];cbn[loop_obligations];repeat split.
all:first[exact(@YbTb F)|unfold YbTZ;apply YaIr;[division_obligations|division_iterations]].
Qed.
Theorem YbTd {F} n:YbTa=Some n -> @Yb1 F YA(Yh guestFn_divmnu)n.
Proof. apply YCj;[apply YaIn|apply YbTc]. Qed.
Example revised_divider_checked:YbTa=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.
Import Qbx Qpk.
Definition YbTe:YoP:=FEMPTY|+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma YbTf {F}:@Ydq F(YaI YbTe).
Proof.
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
refine(@YlX F _ _ _ _ _ _ _ D(YbTd _ revised_divider_checked)).
intros f args p sh n L Q;apply(YaJw _ _ _ _ _ L);unfold YaI in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition YbTg:=map strlit["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition YbTh:=List.fold_left YaK0 YbTg YbTe.
Lemma YbTi {F}:@Ydq F(YaI YbTh).
Proof.
unfold YbTh;generalize(@YbTf F);generalize YbTe;induction YbTg as[|f rest IH];intros m S;[exact S|apply IH,YaK2,S].
Qed.
End QaAA.
Module QaAB.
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
Import QcQ QU QFW QFw Qa8 Qbn Qao QT QQ Qay.
Open Scope N_scope.
Import asm.
Import Qa1M QaN QbC Qa1O Qjl QbT Qn0 Qlw QaAA QGy Qa5q.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add[Op Sub[local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition YbTj:prog 64:=Assign Local(strlit "j")count_expr.
Definition YbTk {F} (s:state 64 F) (m n:word 64):=mapped s/\ Ya s(strlit "m")m/\ Ya s(strlit "n")n.
Definition YbTl {F} (p:prog 64)m n price:=forall s:state 64 F,YbTk s m n ->QbT.Ybq s p price.
Lemma YbTm {F} (s t:state 64 F)m n:Ya s(strlit "m")m ->Ya s(strlit "n")n ->evaluate(YbTj,s)=(None,t) ->Ya t(strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct(Yc5 _ _ _ _ E)as(x&X& ->).
cbn[count_expr local_arg eval extra.OPT_MMAP]in X;rewrite M,Nw in X.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x)in X;rewrite(proj1 WORD_ADD_0)in X;injection X as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value(m n:word 64):w2n n<=w2n m ->w2n m+1<dimword 64 ->w2n((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616)in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by(apply WORD_LS;exact A).
change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[reflexivity|change(w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition YbTn m n:=YA outer_loop+ (YA outer_loop+YbTX 1752440687144141325498)*(m-n+1).
Lemma YbTo {F} (s t:state 64 F)m n:YbTk s m n ->w2n n<=w2n m ->w2n m+1<dimword 64 ->evaluate(YbTj,s)=(None,t) ->QbT.Ybq t outer_loop(YbTn(w2n m) (w2n n)).
Proof.
intros(Map&M&Nw)A B Init;pose proof(YbTm s t m n M Nw Init)as J.
intros r z k Run NT W;unfold YbTn;rewrite outer_shape in*.
rewrite<-(count_value m n A B),<-(YxL w2n _ _ _ J).
eapply(Yos YA _ _(fun st j=>mapped st/\ j=YvP w2n st(strlit "j")) (YbTX 1752440687144141325498)); [|exact(conj(YI _ _ _ _ Init Map)eq_refl)|exact Run|exact NT|exact W].
intros st j v res u[S ->]G nz clk Step ok;split.
- intros h H;exact(YbTY _ region_price_checked(dec_clock st)res u h S Step ok H).
- destruct(Ya7Z _ _ _ G nz)as(w&Slot&Pos).
rewrite(YxL _ _ _ _ Slot);destruct res as[res|];[destruct res|];try exact Pos.
all:pose proof(Ya7e(strlit "j")YbTW(dec_clock st)u w _ eq_refl Slot Step ltac:(auto))as After;exists(YvP w2n u(strlit "j"));split; [rewrite(YxL _ _ _ _ After),word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia] |split;[exact(YI _ _ _ _ Step S)|reflexivity]].
Qed.
Definition YbTp:=normal_quote_using(division_loop_extra 2)YaIm.
Definition YbTq(p:prog 64):=match p with Seq _(Seq(While _ b)_)=>outer_step b|_=>false end.
Definition YbTr:=match Yh guestFn_divmnu with|Dec _ _ _(Dec _ _ _(Seq _ long))=>let fix tail(p:prog 64):=if YbTq p then match p with Seq _(Seq _ b)=>b|_=>panLang.Skip end else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long|_=>panLang.Skip end.
Definition YbTs:=Seq YbTj(Seq outer_loop YbTr).
Definition start_price m n tail:=1+(YA YbTj+(1+(YbTn m n+tail))).
Lemma YbTt {F} m n tail:w2n n<=w2n m ->w2n m+1<dimword 64 -> @Yb1 F YA YbTr tail -> @YbTl F YbTs m n(start_price(w2n m) (w2n n)tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as(M&A&B);apply Yr1.
- intros r t k;apply(YdY _ YaIn YbTj _ eq_refl s r t k M).
- intros u E;apply Yr1.
+exact(YbTo s u m n(conj M(conj A B))Le Cap E).
+intros z L r t k;apply(Tail z r t k(YI _ _ _ _ L(YI _ _ _ _ E M))).
Qed.
Definition YbTu k:=negb(bool_decide(k=strlit "m") ||bool_decide(k=strlit "n")).
Lemma YbTv {F} (s t:state 64 F)k v m n:YbTu k=true ->YbTk s m n ->mapped t ->YbTk(set_var k v(set_locals(locals s)t))m n.
Proof.
intros Good(Map&A&B)Mt;split;[exact Mt|].
unfold YbTu in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[Km Kn].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct(decide _)as[Same|Diff];try assumption;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in*;discriminate.
Qed.
Lemma YbTw {F} p tail m n a b:framed(strlit "m")p=true ->framed(strlit "n")p=true -> @Yb1 F YA p a -> @YbTl F tail m n b -> @YbTl F(Seq p tail)m n(1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s(M&A&B);apply Yr1.
- intros r t k;exact(Paid s r t k M).
- intros u E;apply Tail;split;[exact(YI _ _ _ _ E M)|].
unfold Ya;rewrite(Ybg _ _ Mfr _ _ _ E Logic.I),(Ybg _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma YbTx {F} k sh e tail m n b:YbTu k=true -> @YbTl F tail m n b -> @YbTl F(Dec k sh e tail)m n(YA(Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact(YbTv s s k v m n Fresh Inputs(proj1 Inputs)).
Qed.
Lemma YbTy {F} k sh f args tail m n a b:YbTu k=true ->YaIm f=Some a -> @YbTl F tail m n b -> @YbTl F(DecCall k sh f args tail)m n(YA(DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply(Yavz _ _ _ _ _ a b s(fun _=>True));[exact(proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact(YaIn _ _ _ _ _ L Price(set_locals ls(dec_clock s))r t h(proj1 Inputs)).
- intros u v Map _;apply Tail;exact(YbTv s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n(p:prog 64):option N:=if YbTq p then option_map(start_price m n) (YbTp YbTr)else match p with|Seq a b=>Yix 1(Yn4(YbTp a) (packed_quote m n b)) |Dec _ _ _ b=>Yix(YA p) (packed_quote m n b) |DecCall _ _ f _ b=>Yix(YA p) (Yn4(YaIm f) (packed_quote m n b)) |_=>None end.
Fixpoint spine_checks {F} (p:prog 64) :Prop:=if YbTq p then p=YbTs/\ @loop_obligations(division_loop_extra 2)F YbTr else match p with|Seq a b=>framed(strlit "m")a=true/\ framed(strlit "n")a=true/\ @loop_obligations(division_loop_extra 2)F a/\ @spine_checks F b|Dec k _ _ b|DecCall k _ _ _ b=>YbTu k=true/\ @spine_checks F b|_=>False end.
Lemma YbTz {F} m n p price:w2n n<=w2n m ->w2n m+1<dimword 64 -> @spine_checks F p ->packed_quote(w2n m) (w2n n)p=Some price -> @YbTl F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn[spine_checks]in C;cbn[packed_quote]in Q;match type of C with context[if YbTq ?cmd then _ else _]=>destruct(YbTq cmd)eqn:Mark end;try solve[destruct C as(Eq&Checks);rewrite Eq;destruct(YbTp YbTr)as[b|]eqn:T;[injection Q as<-|discriminate];apply YbTt;[exact Le|exact Cap|exact(YCj _ _ YaIn _ _ Checks T)]];try contradiction.
- destruct C as(Fresh&Chk);destruct(packed_quote _ _ p)as[b|]eqn:B;[injection Q as<-|discriminate].
apply YbTx;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as(M&Nw&Chk&Rest);destruct(YbTp p1)as[a|]eqn:A,(packed_quote _ _ p2)as[b|]eqn:B;try discriminate.
injection Q as<-;apply YbTw;[exact M|exact Nw|exact(YCj _ _ YaIn _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as(Fresh&Rest);match type of Q with context[YaIm ?f]=>destruct(YaIm f)as[a|]eqn:A end;destruct(packed_quote _ _ p)as[b|]eqn:B;try discriminate.
injection Q as<-;apply YbTy;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma YbU0 {F}:@spine_checks F(Yh guestFn_divmnu).
Proof.
cbv[Yh guestFn_divmnu body];cbn[spine_checks YbTq outer_step];repeat split;first[reflexivity|division_obligations|unfold YbTr;cbn[Yh guestFn_divmnu body YbTq outer_step];division_obligations].
Qed.
Definition YbU1:list N:=[0;1;2;3;4;5;6;7;8].
Lemma YbU2 n:n<=8 ->List.In n YbU1.
Proof. cbn[YbU1 List.In];lia. Qed.
Definition YbU3:=39660499759751141272831.
Definition YbU4:=forallb(fun m=>forallb(fun n=>if n<=?m then match packed_quote m n(Yh guestFn_divmnu)with Some price=>price<=?YbU3|_=>false end else true)YbU1)YbU1.
Example packed_prices_checked:YbU4=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbU5 {F} (s:state 64 F)m n:YbTk s m n ->w2n n<=w2n m ->w2n m<=8 ->QbT.Ybq s(Yh guestFn_divmnu)YbU3.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold YbU4 in Check.
apply forallb_forall with(x:=w2n m)in Check;[|apply YbU2;lia].
apply forallb_forall with(x:=w2n n)in Check;[|apply YbU2;lia].
rewrite(proj2(N.leb_le _ _)Le)in Check.
destruct(packed_quote _ _ _)as[p|]eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof(YbTz m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia)YbU0 Price s Inputs r t k E NT W);lia.
Qed.
Import QJ.
End QaAB.
Module QK6.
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
Import QcQ QU QN Qa8 QbA Qbn Qao QT QQ Qay.
Open Scope N_scope.
Import asm.
Import Qa1M QaN Qa1O QbT Qn0 Qa0X Qlw QaAA QGy Qa5q QaAB Qro QJ QLR QbM Qbx.
Local Opaque evaluate Yi.
Lemma YbU6 {F} (s:state 64 F)key sh f args tail a b: (forall p ls rt,entry_call s f args p ls rt ->let entry:=set_locals ls(dec_clock s)in QbT.Ybq entry p a/\ forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->QbT.Ybq(set_var key value(set_locals(locals s)mid))tail b) ->QbT.Ybq s(DecCall key sh f args tail) (YA(DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args pc ls rt)by(exists vs;auto).
destruct(Paid pc ls rt Entry)as(Body&Tail).
set(st:=set_locals ls(dec_clock s))in*;destruct(evaluate(pc,st))as[out u]eqn:R.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz YA pc st)as(j&J);rewrite J in W.
pose proof(Body _ _ _ R Ok J)as BP;destruct out as[exit|];[destruct exit|];try solve[injection W as<-;lia].
destruct(_&&_)%bool;[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry]=>set(next:=entry)in*end.
destruct(Yaz YA tail next)as(h&H);rewrite H in W.
destruct(evaluate(tail,next))as[res z]eqn:T;injection E as<- _.
pose proof(Tail _ _ eq_refl _ _ _ T Nt H);injection W as<-;lia.
Qed.
Definition YbU7 k ptr len p a b:=YA(Yb04 k ptr len p)+(a+b).
Lemma YbU8 {F} (s:state 64 F)key ptr len p(count:word 64)b:mapped s ->eval s len=Some(ValWord count) ->w2n count<=8 -> (forall(mid:state 64 F)w,mapped mid ->w2n w<=w2n count ->QbT.Ybq(set_var(strlit key)(ValWord w)(set_locals(locals s)mid))p b) ->QbT.Ybq s(Yb04 key ptr len p) (YbU7 key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply YbU6;intros pc ls rt Entry st.
destruct(Yb03 s _ _ _ _ _ _(proj1 M)Read Entry)as(-> &Slot).
split;[intros r t k E ok W;pose proof(Yb02 st t count r k Slot E ok W);lia|].
intros v u E;destruct(Yb01 st u count v Slot E)as(w& -> &B);apply Tail;[exact(YI _ st u _ E M)|exact B].
Qed.
Definition YbU9 {F} (s:state 64 F) (mm n:word 64):=mapped s/\ Ya s(strlit "mm")mm/\ Ya s(strlit "n")n.
Lemma YbUA {F} (s:state 64 F)mm n:YbU9 s mm n ->w2n n<=w2n mm ->w2n mm<=8 ->QbT.Ybq s Y1q(YA Y1q+YbU3).
Proof.
intros(Map&MM&Nw)Le Cap;apply YaX4;intros vs pc ls rt A L.
destruct(Yb0C s n mm vs Nw MM A)as(q&r&u&v& ->).
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yb0B,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ D L)as(-> &DM&DN).
exact(YbU5(set_locals ls(dec_clock s))mm n(conj Map(conj DM DN))Le Cap).
Qed.
Definition wrapper_quote:=Yda(YaI YbTh).
Definition YbUB:=match scan_suffix with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition YbUC:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition YbUD:=match division_tail with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Example YaNu:scan_suffix=Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq YbUB(Seq shorter(Seq YbUC(Seq YbUD(Seq Y1q Yb0A))))).
Proof. reflexivity. Qed.
Lemma YbUE {F} p(s t:state 64 F)mm n:framed(strlit "mm")p=true ->framed(strlit "n")p=true ->YbU9 s mm n ->evaluate(p,s)=(None,t) ->YbU9 t mm n.
Proof.
intros A B(Map&M&Nw)E;split;[exact(YI _ _ _ _ E Map)|].
unfold Ya;rewrite(Ybg _ _ A _ _ _ E Logic.I),(Ybg _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma YbUF {F} (s:state 64 F)p k:wrapper_quote p=Some k ->mapped s ->QbT.Ybq s p k.
Proof. intros Q M r t h;exact(YdY _ YbTi _ _ Q s r t h M). Qed.
Lemma YbUG {F} (s t:state 64 F)mm n:YbU9 s mm n ->evaluate(shorter,s)=(None,t) ->t=s/\ w2n n<=w2n mm.
Proof.
intros(_&M&Nw)E;rewrite evaluate_eqn in E;cbn[shorter evaluate_body below local_arg eval]in E;rewrite M,Nw in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n mm) (w2n n)).
- change(evaluate(panLang.Call None(strlit "digits_to_u256") [local_arg "u"],s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[o|]z];[destruct o|];try discriminate;destruct(negb _)in E;discriminate.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto.
Qed.
Definition YbUH:=1+((YA Y1q+YbU3)+46).
Definition YbUI:=1+(2+(1+(132+YbUH))).
Definition YbUJ:=2+(1+(260+(1+(50+YbUI)))).
Local Opaque YbU3 YbTh.
Lemma YbUK {F} (s:state 64 F)mm n:YbU9 s mm n ->w2n mm<=8 ->QbT.Ybq s scan_suffix YbUJ.
Proof.
intros(Map&M&Nw)Cap;rewrite YaNu;intros r t k E NT W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set(u:=set_var(strlit "i")v s).
assert(U:YbU9 u mm n)by(split;[exact Map|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine(Yr1 u _ _ 260 _(YbUF u YbUB 260 eq_refl Map)_ out rstate cost).
intros z Q;pose proof(YbUE YbUB u z mm n eq_refl eq_refl U Q)as Z.
apply(Yr1 z _ _ 50 YbUI(YbUF z shorter 50 eq_refl(proj1 Z))).
intros zz Fall;destruct(YbUG z zz mm n Z Fall)as(-> &Le).
apply(Yr1 z _ _ 2 _(YbUF z YbUC 2 eq_refl(proj1 Z))).
intros y Reset;pose proof(YbUE YbUC z y mm n eq_refl eq_refl Z Reset)as Y.
apply(Yr1 y _ _ 132 YbUH(YbUF y YbUD 132 eq_refl(proj1 Y))).
intros w Clear;pose proof(YbUE YbUD y w mm n eq_refl eq_refl Y Clear)as I.
apply(Yr1 w _ _ _ 46(YbUA w mm n I Le Cap)).
intros fin Divide;exact(YbUF fin Yb0A 46 eq_refl(YI _ _ _ _ Divide(proj1 I))).
Qed.
Definition pair_price:=YbU7 "n" "v" (panLang.Const(n2w 8)) (Yb04 "mm" "u" (local_arg "m")scan_suffix)183(YbU7 "mm" "u" (local_arg "m")scan_suffix 183 YbUJ).
Lemma YbUL {F} (s:state 64 F)m:mapped s ->Ya s(strlit "m")m ->w2n m<=8 ->QbT.Ybq s Yb05 pair_price.
Proof.
intros Map M Cap;apply(YbU8 s _ _ _ _(n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set(u:=set_var(strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert(Read:eval u(local_arg "m")=Some(ValWord m))by(unfold u,local_arg;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply(YbU8 u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply(YbUK _ mm n);[|lia].
split;[exact Mz|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition YbUM:prog 64:=panLang.Call(Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].
Definition YbUN:=declaration_work scan_body(1+(75+pair_price)).
Lemma YbUO {F} (s:state 64 F)m:mapped s ->Ya s(strlit "m")m ->w2n m<=8 ->QbT.Ybq s scan_body YbUN.
Proof.
intros Map M Cap;apply YWZ.
cbn[scan_body Yh guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set(u:=set_var(strlit "v")v(set_var(strlit "r")r(set_var(strlit "q")q s))).
apply(Yr1 u YbUM Yb05 75 pair_price(YbUF u YbUM 75 eq_refl Map)).
intros z Run;apply(YbUL z m(YI _ _ _ _ Run(Map:mapped u)));[|exact Cap].
unfold Ya;rewrite(Ybg(strlit "m")YbUM eq_refl _ _ _ Run Logic.I).
unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.
Import Qpk.
Definition YbUP(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote(p:prog 64) :option N:=match p with|Seq a b=>Yix 1(Yn4(wrapper_quote a) (u256_quote b)) |Dec _ _ _ b=>Yix(YA p) (u256_quote b) |DecCall _ _ f _ b=>Yix(YA p) (if YbUP p then Yn4(Some YbUN) (wrapper_quote b)else Yn4(YaI YbTh f) (u256_quote b)) |_=>wrapper_quote p end.
Definition YbUQ:FLOOKUP Yi(strlit "digits_divmod")=Some(Yb0D,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YbUR {F} key sh p b:wrapper_quote p=Some b -> @Yb1 F YA(DecCall key sh(strlit "digits_divmod")Yb0F p) (YA(DecCall key sh(strlit "digits_divmod")Yb0F p)+(YbUN+b)).
Proof.
intros Tail s r t k M;refine(YbU6 s _ _ _ _ _ _ _ _ r t k);intros pc ls rt(args&A&L&_)st.
destruct(Yb0G s args A)as(u&d& ->);rewrite(proj1 M)in L.
destruct(Yb0E _ _ _ _ _ _ _ _ YbUQ L)as(-> &Len).
split;[exact(YbUO st(n2w 8)M Len ltac:(reflexivity))|].
intros v z E;apply YbUF;[exact Tail|exact(YI _ st z _ E M)].
Qed.
Fixpoint literal_sites(p:prog 64):Prop:=match p with|Seq _ b|Dec _ _ _ b=>literal_sites b|DecCall _ _ f args b=>if YbUP p then f=strlit "digits_divmod" /\ args=Yb0F else literal_sites b|_=>True end.
Lemma YbUS {F} p n:literal_sites p ->u256_quote p=Some n -> @Yb1 F YA p n.
Proof.
revert n;induction p;intros price Check Q;cbn[u256_quote]in Q;try solve[apply YdY with(callee:=YaI YbTh);[exact YbTi|exact Q]].
- destruct(u256_quote p)as[n|]eqn:N;[injection Q as<-|discriminate].
intros st r t k M E NT W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact(IHp n Check eq_refl(set_var m v st)o u h M).
- destruct(wrapper_quote p1)as[a|]eqn:A,(u256_quote p2)as[b|]eqn:B;try discriminate.
injection Q as<-;intros st r t k M;refine(Yr1 st _ _ _ _(YbUF st p1 a A M)_ r t k).
intros u Run o fin h;exact(IHp2 b Check eq_refl u o fin h(YI _ _ _ _ Run M)).
- cbn[literal_sites]in Check;destruct(YbUP _)eqn:Is in Check,Q.
+destruct Check as(-> & ->);destruct(wrapper_quote p)as[b|]eqn:B;[injection Q as<-|discriminate].
apply YbUR,B.
+destruct(YaI YbTh m0)as[a|]eqn:A,(u256_quote p)as[b|]eqn:B;try discriminate Q.
injection Q as<-;intros st r t k M;refine(Yavz _ _ _ _ _ a b st(fun _=>True)M _ _ r t k).
*intros ps pc rt ls D;split;[|auto];intros o u h;exact(YbTi _ _ _ _ _ D A(set_locals ls(dec_clock st))o u h M).
*intros u v Map _ o fin h;exact(IHp b Check eq_refl(set_var m v(set_locals(locals st)u))o fin h Map).
Qed.
Definition YbUT:=u256_quote(Yh guestFn_u256_divmod).
Example u256_sites_checked:literal_sites(Yh guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition YbUU:YoP:=FEMPTY|+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:YbUT=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition YbUV:=List.fold_left YaK0 YbTg YbUU.
Lemma YbUW {F}:@Ydq F(YaI YbUV).
Proof.
assert(D:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])], (Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
assert(Seed:@Ydq F(YaI YbUU)).
{ refine(@YlX F _ _ _ _ _ _ _ D(YbUS _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply(YaJw _ _ _ _ _ L);unfold YaI in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold YbUV;generalize Seed;generalize YbUU;induction YbTg as[|f rest IH];intros table Env;[exact Env|apply IH,YaK2,Env].
Qed.
End QK6.
Module QJU.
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
Import QfQ Qa7 QN QT Qbc QxR.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbUX:=Comb[One;One;One;One].
Lemma YHu:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,YbUX)).
Proof. vm_compute;reflexivity. Qed.
Definition YbUY(p:prog 64):=match YaT6 p with Some(exist _(w,_)_)=>Some w|None=>None end.
Fixpoint stack_debit(p:prog 64) :option(word 64):=match p with|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then stack_debit q else None|Seq _ _=>YbUY p|_=>None end.
Definition YbUZ(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=match YaT4 leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end|_=>None end.
Local Opaque Ygr dispatcher YbUZ.
End QJU.
Module Qo2.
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
Import QT Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 QjK Qa3 QJ.
Import alignment.
Import Parameters SourceSemantics.
Import Qaa Qap Qbr.
Lemma YbUa parent prev rest floor:Ykn parent prev rest ->floor<=w2n prev ->YYy((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros((Lo&Hi&Al) &Below&Tail)Low;change(w2n parent+280<=2965299200)in Hi.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros f[<-|In].
- split;cbn[fst snd];intros i I.
+assert(i<=192)by(cbn[Yay0 List.In]in I;intuition lia);rewrite Yq by lia;lia.
+assert(i<=40)by(cbn[Yaxz List.In]in I;intuition lia);rewrite Yq by lia;lia.
- refine(Yaz5 _ _ _ _ Tail f In);intros a[_ H];lia.
Qed.
End Qo2.
Module QdT.
Import asm.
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
Import QT Qab.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QjK QbJ Qaa Qap QmZ.
Definition Ymy(lo size:N) (a:word 64):=w2n a<lo \/lo+size<=w2n a.
Lemma YbUb(ws:list(word_lab 64))addr dom m m':w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->forall a,Ymy(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m Room E a Out;cbn[mem_stores]in E;[injection E as<-;reflexivity|].
cbn[List.length]in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8)by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply Yq;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia)E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[unfold Ymy in Out;lia|reflexivity]|unfold Ymy in*;rewrite Next;lia].
Qed.
Lemma YMV {F} a e(s t:state 64 F)r dst size:eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 -> (forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->evaluate(Store a e,s)=(r,t) ->globals t=globals s/\ (forall x,Ymy(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s e)as[v|]eqn:V in E;[|injection E as _<-;auto].
cbn[ValWord]in E;destruct(mem_stores _ _ _ _)as[mem|]eqn:Write in E;injection E as _<-;[|auto].
split;[reflexivity|intros x Out];apply(YbUb(flatten v)dst(memaddrs s) (memory s)mem ltac:(pose proof(Width v V);lia)Write);unfold Ymy in*;pose proof(Width v V);lia.
Qed.
Definition YbUc ev rec tail(base:word 64)count:=w2n base+32*count<dimword 64/\YYy((ev,rec)::tail) (Ymy(w2n base)(32*count)).
Lemma YbUd {F} (s t:state 64 F)ev rec tail(base dst:word 64)count i a e r:YaC s ev rec tail ->YbUc ev rec tail base count ->i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) -> (forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Store a e,s)=(r,t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)=Yhk s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch) (Room&Cells)Range Addr A Width E.
destruct(YMV a e s t r dst 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)E)as(G&Write).
assert(Safe:forall x,Ymy(w2n base)(32*count)x ->memory t x=memory s x)by(intros x H;apply Write;unfold Ymy in*;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(Y83 _ _ _ _ Cells Safe)].
exact(Yay4 _ _ _ _ _ _ Ch(fun f I=>proj2(Cells f I))Safe).
Qed.
End QdT.
