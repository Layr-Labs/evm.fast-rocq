From Candidate Require Import ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0010 ProofBatch0023 ProofBatch0013 ProofBatch0035 ProofBatch0012 ProofBatch0024 ProofBatch0025 ProofBatch0026 ProofBatch0034 ProofBatch0005 ProofBatch0008 ProofBatch0020 ProofBatch0028 ProofBatch0011 ProofBatch0029 ProofBatch0031 ProofBatch0030 ProofBatch0019.
From Galette.cakeml.compiler.encoders.asm Require asm.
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
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.

Module Qa9U.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QZ Qii QVz QaG QaK Qag Qap QjK QbF.
Lemma YbND {F} a e(s:state 64 F)p w:
eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Addr,V;cbn[ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _)as[In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem YbNE {F} (s t:state 64 F)ev amount r:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/Yy t=Yy s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i[64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf _ _ _ M Frame);destruct I as[<-|[<-|[]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeI s ev 64 reg Ev(D _(or_introl eq_refl))R)as Read.
rewrite evaluate_eqn in E;cbn[Yh guestFn_charge_gas body evaluate_body]in E;change(eval s(Yba(strlit "ev")64)=Some(ValWord reg))in Read;unfold Yba,Yfn in Read;rewrite Read in E.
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
destruct(YbND _ _ entry _ _(Ydx entry _ ev 64 Ev)Diff(D _(or_introl eq_refl)))as(u&Put).
unfold Yfn in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(Ybj _ _ _ _ Put)as(Loc&Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Glob;exact Ev).
assert(Au:Ya u(strlit "amount")amount)by(unfold Ya;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(YbH _ _ _ _ _ _(Ydx entry _ ev 64 Ev)Diff Put)as(_&_&Other).
assert(Pu:Yj u ev 184=panSem.Word spent)by(unfold Yj;rewrite Other by frame_offsets;exact P).
pose proof(YaL7 u _ _ _ _(YeI u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount)))as Sum.
destruct(YbND _ _ u _ _(Ydx u _ ev 184 Eu)Sum Du)as(v&Add).
unfold QhR.Ygk,Yba,Yfn in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true)by reflexivity;rewrite B in E end;injection E as<- _;eauto.
Qed.
Import Qt7.
Theorem YbNF {F} (s t:state 64 F)ev rec tail amount r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(r,t) ->
YaK t ev rec tail/\
Ygz t((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(YbNE s t ev amount r M(proj1 Place) (proj1 Ch)Amt Run)as[(v& ->)|[(tag&err& ->)|Same]].
- exact(YbNA s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(YbNC _ _ _ _(proj1 M)Run)as Same.
destruct(Yr7 _ _ _ _ _ Same Ch)as(Ct&Eq);split;[exact Ct|lia].
- destruct r as[res|];[destruct res|];try solve[destruct(Yr7 _ _ _ _ _ Same Ch)as(Ct&Eq);split;[exact Ct|lia]].
exact(YbNA s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qa9U.

Module Qa9V.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT.
Definition YbNG(p:prog 64):=keeps_key(strlit "cur_cont")YmA p&&Ypk p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached QG.entry_call start p s ->YbMA start s ->
YbMW p=false ->YbMZ start s p.


Definition YbNH {F}(start:state 64 F)site f args:=forall s p ls rt,reached QG.entry_call start site s ->
YbMA start s ->QJ.entry_call s f args p ls rt ->YbMW p=false ->YbMZ start(set_locals ls(dec_clock s))p.
End Qa9V.

Module Qa9W.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V.
Inductive launch_plan:=Unsupported|Both(left right:launch_plan) |ProtectPhrase(p:prog 64)
|ProtectCallee(site:prog 64)(f:mlstring)(args:list(exp 64)) |EnterCallee(site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition YbNI site f args:=if YmA f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=
if YbNG p then ProtectPhrase p else match p with
|Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b)
|Dec _ _ _ b=>analyze_launch b
|DecCall _ _ f args b=>Both(YbNI p f args)(analyze_launch b)
|panLang.Call(Some(dst,None))f args=>if local_destination dst then YbNI p f args else Unsupported
|_=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with
|Unsupported=>False|Both l r=>launch_requirements start l/\launch_requirements start r
|ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>YbNH start site f args
|EnterCallee site f args=>YN site f args ->YbMa start site f args end.




Fixpoint permitted_launch(allows:mlstring->bool)(plan:launch_plan):bool:=match plan with
|Unsupported=>false|Both l r=>permitted_launch allows l&&permitted_launch allows r
|ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
End Qa9W.

Module Qa9X.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W.
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with
|Both l r=>spatial_launch_sites start l/\spatial_launch_sites start r
|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>YbNH start site f args
|_=>True end.
End Qa9X.

Module QXd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.
Definition YYy op:=match op:N with
|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode"
|244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End QXd.

Module Qf5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd.
Definition YbNJ:=[guestFn_generic_call;guestFn_generic_create].
Definition YbNK:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].


Definition YbNL(d:decl 64):=match d with Function fd=>params fd|_=>[]end.


Definition Yaz(op:N):decl 64:=match op with
|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma YbNM op:YbMV op=true ->List.In(Yaz op)YbNK/\
FLOOKUP Yi(YYy op)=Some([],(Yh(Yaz op),One)).
Proof.
unfold YbMV;rewrite existsb_exists;intros(x&In&Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold Yaz,YbNK;cbn[List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque Yi guestAst Yaz YbNJ YbNK.
End Qf5.

Module QIt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import QVz Qr4.
Definition YbNN {F}(p:prog 64):=forall(s t:state 64 F)v,code s=Yi ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition YbNO {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->
lookup_code(a:=64)Yi f vs=Some(p,(ls,rt)) ->@YbNN F p.
Fixpoint check_quiet(allow:mlstring->bool)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>check_quiet allow a&&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k
|DecCall _ _ f _ k=>allow f&&check_quiet allow k
|panLang.Call(Some(_,Some(tag,(_,h))))_ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h
|panLang.Call(Some(_,None))f _=>allow f
|panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate Yi.
Theorem YbNP {F} allow(env: @YbNO F allow)p:check_quiet allow p=true ->@YbNN F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(Qr4.Yaz3 q eq_refl st t _ val E)end|exact(YbNB _ _ st t _ val E)].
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
End QIt.

Module Qa9Y.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import QVz Qr4 QIt.
Definition current_key:=strlit "cur_cont".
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
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY.
Lemma YbNQ {F} tail(s t:state 64 F)child ret:
code s=Yi ->Ya s(strlit "child")child ->
evaluate(Seq YUj tail,s)=(Some(panSem.Return ret),t) ->
exists(start last u:state 64 F)value,
evaluate(Yh guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\
globals start=globals s/\ memory start=memory s/\ Ya start(strlit "child")child/\
globals u=globals last/\ memory u=memory last/\ locals u=locals s/\
evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(YUj,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn YUj)in E.
cbn[YUj evaluate_body extra.OPT_MMAP eval]in E;rewrite Child in E.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_error")=
Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(vm_compute;reflexivity).
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct(_&&_)%bool eqn:Shape in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_incorporate_child_on_error,_))as[[r|]last]eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct(negb _)eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals(locals s)last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn[YUj evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn[option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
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
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QJ QhR.
Lemma YbNR {F} tail(s t:state 64 F)ev reg reservoir spill rep ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
Ya s Y75 rep ->eval s(Ygk 64)=Some(ValWord reg) ->
eval s(Ygk 72)=Some(ValWord reservoir) ->eval s(Ygk 192)=Some(ValWord spill) ->
evaluate(YaLC tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\
memory u(ev+n2w 64)%w=panSem.Word(reg+rep)%w/\
memory u(ev+n2w 72)%w=panSem.Word(reservoir-rep)%w/\
memory u(ev+n2w 192)%w=panSem.Word(spill-rep)%w/\reached(YaLC tail)s tail u/\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Credit&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Debit&Tail').
destruct(YcO _ _ _ _ _ _ Tail')as(z&Clear&End).
assert(K:eval s YaLA=Some(ValWord rep))by exact Rep.
pose proof(YaL7 s _ _ _ _ R K)as A.
pose proof(Ydx s _ ev 64 Ev)as P.
destruct(YbH _ _ _ _ _ _ P A Credit)as(_&C&First).
destruct(Ybj _ _ _ _ Credit)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Ku:eval u YaLA=Some(ValWord rep))by(change(FLOOKUP(locals u)Y75=Some(ValWord rep));rewrite Lu;exact Rep).
assert(Bu:eval u(Ygk 72)=Some(ValWord reservoir))by
(eapply YaLE;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert(Su:eval u(Ygk 192)=Some(ValWord spill))by
(eapply YaLE;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert(D:eval u(Op Sub[Ygk 72;YaLA])=Some(ValWord(reservoir-rep)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof(Ydx u _ ev 72 Eu)as Q.
destruct(YbH _ _ _ _ _ _ Q D Debit)as(_&B' &Other).
destruct(Ybj _ _ _ _ Debit)as(Lv&Gv).
assert(Ev':FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Kv:eval v YaLA=Some(ValWord rep))by(change(FLOOKUP(locals v)Y75=Some(ValWord rep));rewrite Lv;exact Ku).
assert(Sv:eval v(Ygk 192)=Some(ValWord spill))by
(eapply YaLE;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert(D':eval v(Op Sub[Ygk 192;YaLA])=Some(ValWord(spill-rep)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 192 Ev')D' Clear)as(_&S' &Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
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
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR Qgn Qa9a QJ Qaa.
Theorem YbNS {F} tail(s t:state 64 F)ev reg reservoir spill ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Ygk 64)=Some(ValWord reg) ->
eval s(Ygk 72)=Some(ValWord reservoir) ->eval s(Ygk 192)=Some(ValWord spill) ->
evaluate(YaLD tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t/\ code u=code t/\
memory u(ev+n2w 64)%w=panSem.Word regular' /\
memory u(ev+n2w 72)%w=panSem.Word reservoir' /\
memory u(ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir/\
w2n regular'+w2n spill'<=w2n reg+w2n spill/\reached(YaLD tail)s tail u/\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&last&Init&Body& ->).
change(eval s(Ygk 72)=Some x)in Init;rewrite B in Init;injection Init as<-.
set(entry:=set_var Y75(ValWord reservoir)s)in*.
assert(Rep:Ya entry Y75 reservoir)by
(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Ygk 192)YaLA)=
Some(ValWord(if w2n spill<? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Ygk 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaLA)with(FLOOKUP(locals entry)Y75);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Ygk 192)YaLA) (Assign Local Y75(Ygk 192))panLang.Skip).
assert(At:reached(YaLD tail)s(Seq test(YaLC tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with|- ?conclusion=>assert(Post:forall(st:state 64 F)v,
FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->
Ya st Y75 v ->w2n v=N.min(w2n reservoir) (w2n spill) ->
eval st(Ygk 64)=Some(ValWord reg) ->eval st(Ygk 72)=Some(ValWord reservoir) ->
eval st(Ygk 192)=Some(ValWord spill) ->
evaluate(YaLC tail,st)=(Some(panSem.Return ret),last) ->evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YbNR _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u&Tail&C&D&Z&Cut&Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YaLD tail)s tail u)by(eapply Yn;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(Yaxp reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill<? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Ygk 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var Y75(ValWord spill)entry)spill);try eassumption;try lia.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local Y75(Ygk 192),entry)=(None,set_var Y75(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+reflexivity.
Qed.
End Qa9b.

Module QLD.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY.

Import Qc0 Qba Qgn QaG Qa9Z Qa9b QJ Qaa.
Definition YAM(parent a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem YbNT {F} (s t:state 64 F)parent child ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
Ya s(strlit "child")child ->YaLI parent child ->
(forall i,List.In i YaLH ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(YT6,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\code u=Yi/\
spendable u parent<=spendable s parent+spendable s child/\
reached(Yh guestFn_incorporate_child_on_success)s YT6 u/\
(forall a,YAM parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YbNQ _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLJ _ _ _ _ _ G Kid Sep Merge)as(Gl&Merged&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr&cr&P&Ch&Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb&cb&_&_&Bank).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaLG _ _ _ _ 192 Parent KidMid Add)as(ps&cs&PS&CS&Debt&Other).
destruct(Ybj _ _ _ _ Add)as(_&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite<-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YbNS YT6 w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)
as(u&last&rr&rb&rs&R&Mem&Cu&Rr&_&Rs&_&_&Credit&Reach&Prefix).
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yj in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+unfold spendable,Ybi,Yj;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(Yaxp pr cr);pose proof(Yaxp ps cs);lia.
+rewrite success_merge_site;eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
*apply Dist;cbn;auto.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QLD.

Module QOb.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0 Qac.
Lemma YbNU {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:
r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YbNV {F} where_ key e q(s t:state 64 F)r:
r<>Error ->evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->
exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition Yfj {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem YbNW {F} (s t:state 64 F)child rec parent previous kind msg result:
result<>Error ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
YiQ s rec parent previous kind msg ->kind<>n2w 2 ->
evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->
exists(u last:state 64 F),reached finish_body s Yd4 u/\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\
Ya u(strlit "msg")msg/\ Yl u=Yl(Yfj s parent previous) /\
evaluate(Yd4,u)=(Some result,last) /\ Yl last=Yl t/\
code u=code s/\ memaddrs u=memaddrs s/\
(forall flag,Yj s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YbNU _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbNU _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok:=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbNU _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YEn st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct(YbNU _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YEn st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbNU _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
assert(Pre:evaluate(Ycr,entry)=(None,entry)).
{ unfold Ycr;cbn[drop_declarations Yh guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>
change q with Ycr in Body';
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run Ycr rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbNV _ _ _ rest entry _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbNV _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YEn _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QOb.

Module Q57.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0 QOb Qac.
Lemma YbNX {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(YaXf _ _ _ _ _ _ _ E)as(x&u&X&B&End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End Q57.

Module Qy8.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qc0 Qm0 Qa5y QbX.

Import QvX QJ Qaa Qbu.




Lemma YbNY {F} root(start s:state 64 F)g p q:
reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site(branch_run g p q s _ Test)). Qed.
Lemma YbNZ {F} root(start s t:state 64 F)child r:code s=Yi ->Ya s(strlit "child")child ->
reached root start Ydd s ->evaluate(Ydd,s)=(r,t) ->completed r ->
reached root start(Yh guestFn_incorporate_child_on_success)(Yax0 s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn[Ydd evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)in Run;[destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run|];
try(rewrite Z in Run);injection Run as<- <-;destruct Done as[H|[v H]];discriminate H. }
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists[ValWord child];split;[cbn[extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_&&_)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn[Ydd evaluate_body extra.OPT_MMAP eval]in Run;rewrite Ch in Run;cbn[option.OPTION_BIND Basics.compose]in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as<- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End Qy8.

Module QJB.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qc0 Qm0 Qa5y QbX.

Import QvX QJ Qaa Qbu Qce Qah QbU Qjv Qbn.
Definition Yi1:=match Yd4 with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")YmA Yi1=true.
Proof. vm_compute;reflexivity. Qed.
End QJB.

Module QFZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR.

Import Qa62 QFR Qa61 QBX Qt7.
Definition Y4i(f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None))f[arg].
Definition unary_entry {F}(s:state 64 F)param(w:word 64):=set_locals(FEMPTY|+ (param,ValWord w))(dec_clock s).
Lemma YVp {F}(s t:state 64 F)f name arg w body:
FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(Y4i f arg,s)=(None,t) ->
exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y4i evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-];exists v,last;split;reflexivity.
Qed.
End QFZ.

Module Qrj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR.

Import Qa62 QFR Qa61 QBX Qt7 QFZ Qpt.
Definition Ypu:prog 64:=
If(Cmp NotEqual(Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0)))
(Y4i(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600)))panLang.Skip.
Definition Yjx:=match Yd4 with
|Seq(If _ _(Seq(If _ yes _)_))_=>yes|_=>panLang.Skip end.
Definition YzQ:=match Yjx with
|Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YhR:=Y4i(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:Yjx=Seq YhR(Seq YUj(Seq Ypu YzQ)).
Proof. reflexivity. Qed.
End Qrj.

Module QY6.
Import Qbu QJ Qah Qr4 QVz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nonthrowing_loop_code(p:prog 64) :bool:=
match p with
|Seq a b|If _ a b=>nonthrowing_loop_code a&&nonthrowing_loop_code b
|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b
|Store _ _|StoreByte _ _=>true
|_=>no_throw_leaf p end.
Lemma YbNa {F} (x:prog 64*state 64 F):
nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH(q,u) (YL9 _ _ _ _ Step)H tag err). }
clear IH;destruct p;try solve[exact(Yaz3 _ Q _ _ _ _ E)|exact(YbNB _ _ _ _ _ _ E)|discriminate Q].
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
Theorem YbNb {F} (s t:state 64 F)tag err:
evaluate(Yh guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(YbNa(Yh guestFn_memcpy,s)eq_refl tag err t). Qed.
End QY6.

Module QqE.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YDu {F}(p:prog 64):=forall(s t:state 64 F)x,code s=Yi ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma YbNc {F} p q:@YDu F p ->@YDu F q ->@YDu F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)].
Qed.
Lemma YbNd {F} k sh e p:@YDu F p ->@YDu F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(P(set_var k v s)_ _ C B). Qed.
Lemma YbNe {F} g p q:@YDu F p ->@YDu F q ->@YDu F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma YbNf {F} g p:@YDu F p ->@YDu F(While g p).
Proof.
intros P s;remember(clock s)as fuel eqn:Z;revert s Z;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P(dec_clock s)_ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;change(clock u<=clock s-1)in Bound;exact(IH(clock u)ltac:(lia)u eq_refl t x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
Qed.
End QqE.

Module Qwe.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE.
Definition Y83 {F}(name:mlstring):=forall(args:list(panSem.v 64))p ls rt,
lookup_code Yi name args=Some(p,(ls,rt)) ->@YDu F p.
Lemma YbNg {F} name k sh args tail:@Y83 F name ->@YDu F tail ->
@YDu F(DecCall k sh name args tail).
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
Lemma YbNh {F} name args dst:@Y83 F name ->@YDu F(panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
Lemma YbNi {F} name args:@Y83 F name ->@YDu F(panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _)in E;discriminate E].
injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End Qwe.

Module Qa9c.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE.
Lemma YbNj {F} tag e:tag<>strlit "EvmErr" ->@YDu F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_&&_)%bool in E;congruence. Qed.
Lemma YbNk {F} op a v:@YDu F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma YbNl {F} f a b c d:@YDu F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Qa9c.

Module Qkw.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qa9c.
Fixpoint evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>evm_error_free allow a&&evm_error_free allow b
|Dec _ _ _ q|While _ q=>evm_error_free allow q
|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f&&evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma YAd {F} allow: (forall f,allow f=true ->@Y83 F f) ->
forall p,evm_error_free allow p=true ->@YDu F p.
Proof.
intros Env p;induction p;intro B;cbn[evm_error_free]in B.
all:try solve[intros s t err C;exact(YbNa(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply YbNd;auto|apply YbNf;auto|apply YbNk|apply YbNl].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNc;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNe;auto].
all:try solve[apply YbNj;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNg;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbNh;auto|apply YbNi;auto].
Qed.
Fixpoint evm_safe_callee(fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP Yi name with
|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma Ym7 {F} fuel name:evm_safe_callee fuel name=true ->@Y83 F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(YAd _(fun f=>IH f)b H).
Qed.
End Qkw.

Module QyU.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QvX Qm0 Qpt Qrj QY.
Definition YoF:=match Yt3 with Seq p _=>p|_=>panLang.Skip end.
Definition Yma:list(prog 64):=[YhR;YUj;Ypu;Ydd;YoF;Yr9;Yi0].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16))Yma=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymp {F} p:List.In p Yma ->@YDu F p.
Proof. intro In;apply(YAd _(@Ym7 F 16));exact(proj1(forallb_forall _ _)cleanup_helpers_checked _ In). Qed.
End QyU.

Module QUw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR.

Import Qa62 QFR Qa61 QBX Qt7 QFZ Qpt Qrj.
Lemma YK6 {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto].
Qed.
End QUw.

Module Qxx.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QvX Qm0 Qpt Qrj QY QyU QUw.
Definition Yk0:=Seq Ydd Yt3.
Definition Yza(r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:YzQ=Seq YoF(Yza YzQ).
Proof. reflexivity. Qed.
Example returned_result_shape:Yt3=Seq YoF(Yza Yt3).
Proof. reflexivity. Qed.


Ltac checked_cleanup_statement:=apply Ymp;cbv[Yma List.In];tauto.
End Qxx.

Module QUs.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qc0 Qm0 Qa5y QbX.

Import QvX Qy8 QJ QJB Qaa Qrj QcK.

Import Qxx.
Definition YSM:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition YbNm:=match Yi1 with If _ yes _=>yes|_=>panLang.Skip end.
Definition YbNn:=match YbNm with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yzi:=match YbNn with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:YbNm=Dec(strlit "empty")One(Var Global(strlit "evm_empty"))YbNn/\
YbNn=If(Cmp NotEqual(YkV 160)(Const(n2w 0)))Yjx Yzi.
Proof. split;reflexivity. Qed.
End QUs.

Module QQu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qak QN QT QJ Qaf ProtectedGlobal QbX Qgs QvX Qa3 Qbu.
Open Scope N_scope.

Local Opaque evaluate Yi.
Import QbU.
Fixpoint bound_frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
|Store a e=>Yvn offsets a e
|Seq a b|If _ a b=>bound_frame_writes allow offsets a&&bound_frame_writes allow offsets b
|Dec _ _ _ b=>bound_frame_writes allow offsets b
|DecCall _ _ f _ q=>allow f&&bound_frame_writes allow offsets q
|Call(Some(None,None))f _=>allow f
|Assign Global k _=>bool_decide(k<>strlit "ev")
|Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
|_=>false end.
Lemma YbNo allow offsets p:bound_frame_writes allow offsets p=true ->
globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- apply Bool.andb_true_iff in Q as[A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.

Definition YbNp allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,
allow f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma YbNq {F} root(start:state 64 F)ev allow offsets:
code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->YbNp allow offsets ->bound_frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
bound_frame_writes allow offsets p=true/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YP _ _ Code _ _ Path)as C.
destruct H;cbn[bound_frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(YbNo _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as[A _];destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs&_&L&_);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L(set_locals ls(dec_clock s))u _ C H0)Ev).
Qed.

Theorem YbNr {F} root(start:state 64 F)ev allow offsets addr:
code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->YbNp allow offsets ->bound_frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->YeW root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(YbNq _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(YAb _ _ _ _ _ _ _ Ok Es A V)as(i&w&H& -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(YbNq _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition YbNs allow offsets key:=match FLOOKUP Yi key with
|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma YbNt names offsets:
forallb(YbNs(Ydr names)offsets)names=true ->
YbNp(Ydr names)offsets.
Proof.
intros Q f vs b ls rt H L;apply Ymc in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold YbNs in Q;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact Q|discriminate L].
Qed.
End QQu.

Module Q2t.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.


Import QY Qc0 Q5L Qac QaD QdU.
Local Opaque Yi.


Import Qa61 Qgn.
Lemma YbNu {F} (s t:state 64 F)x y out:
Ya s(strlit "a")x ->Ya s(strlit "b")y ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists tot,out=ValWord tot/\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Wrap].
- exists(x+y)%w;split;[exact(Yay0 s t x y out X Y Fit Run)|apply Qgn.Yaxp].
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
Theorem YbNv {F} (s t:state 64 F)ev reg bank debt amount ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->
Yaxy s ev reg bank debt ->
evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
exists reg' bank' debt',Yaxy t ev reg' bank' debt' /\
w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank/\
w2n bank'=w2n bank-w2n amount/\ debt'=(debt+n2w(w2n amount-w2n bank))%w.
Proof.
intros C G A Dom[R[B D]]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(bv&z&Bank&Body& ->).
change(eval s(Ygk 72)=Some bv)in Bank;rewrite(YeI s ev 72 bank G(Dom 72 ltac:(cbn;auto))B)in Bank;injection Bank as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(rv&u&Reg&Branch& ->).
change(eval s(Ygk 64)=Some rv)in Reg;rewrite(YeI s ev 64 reg G(Dom 64 ltac:(cbn;auto))R)in Reg;injection Reg as<-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st)in Branch end.
assert(Args:Ya entry(strlit "sgl")bank/\ Ya entry(strlit "gl")reg/\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Be&Ge&Ae).
lazymatch type of Branch with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(Yay2 yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch)as Test end.
destruct(N.ltb_spec(w2n bank) (w2n amount))as[Low|Enough].
- destruct(Ya8 _ _ _ _ _ _ _ _ Test)as(vs&pc&ls&rt&v&mid&last&V&L&Call&Later& ->).
cbn[extra.OPT_MMAP eval]in V;rewrite Be,Ge in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in Call end.
destruct(YbNu callee mid bank reg v eq_refl eq_refl Call)as(tot& -> &Bound).
pose proof(@YB9 F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail)
(Yh guestFn_add_sat)eq_refl callee mid _ C Call)as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st)in Later end.
assert(PA:Ya pre(strlit "amount")amount/\ Ya pre(strlit "tot")tot).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as[Ap T].
lazymatch type of Later with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(Yay2 yes _ _ _ _ _ _ _ _ T Ap eq_refl Later)as Guard end.
destruct(N.ltb_spec(w2n tot) (w2n amount))as[Poor|Can].
{ exfalso;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Guard;
cbn[evaluate_body eval]in Guard;destruct(FLOOKUP(eshapes pre) (strlit "EvmErr"))in Guard;[destruct(_&&_)%bool in Guard|];discriminate Guard. }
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
assert(Debt:eval w(Ygk 192)=Some(ValWord debt))by
(apply(YeI _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Mw;exact D]).
pose proof(Yaxz w final _ _ _ _ _ Active Rg Rem Debt Stores)as Fields.
exists(reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by(apply WORD_LS;lia);change(w2n(n2w 0:word 64))with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite<-Diff,n2w_w2n;reflexivity].
- destruct(YcO _ _ _ _ _ _ Test)as(v&Save&End).
assert(X:eval entry(Op Sub[Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(YbH _ _ _ _ _ _(Ydx entry _ ev 72 G)X Save)as(_&New&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists reg,(bank-amount)%w,debt;split.
+change(Yaxy v ev reg(bank-amount)%w debt);unfold Yaxy,Yj.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+rewrite word_sub_w2n by(apply WORD_LS;lia);replace(w2n amount-w2n bank)with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.

Import QFR.
Theorem YbNw {F} (s t:state 64 F)ev reg bank spill amount ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->
Yaxy s ev reg bank spill ->
evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(YbNv s t ev reg bank spill amount ret C Ev A Dom Fields Run)as(r&b&d& (Reg&_&Debt) &Sum&Bank& ->).
destruct Fields as(R&_&S);rewrite(Yay6 s ev _ _ R S),(Yay6 t ev _ _ Reg Debt).
pose proof(Yaxp spill(n2w(w2n amount-w2n bank)))as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End Q2t.

Module Q3O.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.
Definition YbNx:list N:=[64;72;192].
Definition YbNy:=[strlit "add_sat"].
Example state_charge_writes_checked:
List.forallb(YbNs(Ydr YbNy)YbNx)YbNy=true/\
List.forallb(preserves_key(strlit "ev")4)YbNy=true/\
bound_frame_writes(Ydr YbNy)YbNx(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YbNz {F}(s t:state 64 F)ev rec tail amount ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros M(Ev&Cur&Ch)Geo A Run;pose proof(YaMg s ev M(proj1 Geo))as Dom.
destruct(Yj s ev 64)as[reg]eqn:Reg;destruct(Yj s ev 72)as[bank]eqn:Bank;destruct(Yj s ev 192)as[spill]eqn:Spill.
pose proof(YbNw s t ev reg bank spill amount ret(proj1 M)Ev A Dom(conj Reg(conj Bank Spill))Run)as Bound.
destruct state_charge_writes_checked as(Calls&Globals&Slots).
assert(Outside:forall addr,(forall i,List.In i YbNx ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(YbNr _ s ev _ _ addr(proj1 M)Ev(YyU _ _ Globals)(YbNt _ _ Calls)Slots Far)as Safe.
exact(YgR _ _ _(proj1 M)Safe(_,s) (reached_root _ _)eq_refl _ _ Run). }
destruct(Yayc _ _ _ Geo)as(Room&Head&Older).
assert(Keep:forall a,YaxR ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i[<-|[<-|[<-|[]]]];apply YTL;try assumption;lia. }
assert(Flag:Ybi t ev 104=Ybi s ev 104).
{ unfold Ybi,Yj;rewrite Outside;[reflexivity|intros i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite !YvQ in Eq by lia;lia]. }
assert(Bits:Yhd t ev rec=Yhd s ev rec).
{ unfold Yhd;rewrite Flag;unfold Ybi,Yj;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(Yap _ _(proj1 active_writer_table) (Yh guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Ev|split].
+rewrite(Yap _ _(proj2 active_writer_table) (Yh guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Cur.
+apply(Yaxa s t ev rec _(YaxR ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YGA t(ev,rec)+Ygz t tail<=YGA s(ev,rec)+Ygz s tail).
rewrite(Y6o s t tail _ Older Keep);unfold YGA;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Q3O.

Module QBF.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ Qpt Qce QCI QjB Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0 Q57 QUs Qy8 QaD.
Definition YYX:=discard "state_restore" [Var Local(strlit "csnap")].
Definition YbO0:=match Ycr with If _ yes _=>yes|_=>panLang.Skip end.
Definition YbO1:=match YbO0 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YbO2:=match YbO1 with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:Ycr=If YSM YbO0 panLang.Skip/\
YbO0=Dec(strlit "csnap")One(YaXe 96)YbO1/\
YbO1=If(Cmp Equal(YkV 160)(Const(n2w 0)))YbO2 YYX.
Proof. repeat split;reflexivity. Qed.
End QBF.

Module Qa9d.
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
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QjB QBF Qag Qac QcD Qa61 Qa0M.
Definition YbO3 {F}(p:prog 64):=forall(s t:state 64 F)exn,
code s=Yi ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->Yy t=Yy s.
Lemma YbO4 {F} p:Ylx(fun _=>false)p=true ->@YbO3 F p.
Proof. intros Check s t x C E;exact(Yf5 _ Yg5 _ Check s t _ C E). Qed.
Lemma YbO5 {F} key sh e p:@YbO3 F p ->@YbO3 F(Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Body;injection E as -> <-.
exact(S(set_var key v s)u x C Body).
Qed.
Lemma YbO6 {F} g yes q:always_leaves yes=true ->@YDu F yes ->@YbO3 F q ->
@YbO3 F(Seq(If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)eqn:Guard.
- destruct(evaluate(yes,s))as[[r|]u]eqn:Y;[injection E as -> ->;exact(False_rect _(Safe _ _ _ C Y))|exact(False_rect _(Yay1 _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip)in E;exact(Q s t x C E).
Qed.
Lemma YbO7 {F} key sh f es q:
(forall(vs:list(panSem.v 64))b ls rt,lookup_code Yi f vs=Some(b,(ls,rt)) ->Ylx(fun _=>false)b=true) ->
@YbO3 F q ->@YbO3 F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(Yf5 _ Yg5 _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(Yf5 _ Yg5 _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem YbO8 {F}:@YbO3 F(Yh guestFn_charge_state_gas).
Proof.
apply YbO5,YbO5,YbO6;[reflexivity|apply(YAd _(@Ym7 F 1));reflexivity|].
apply YbO7.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
- apply YbO6;[reflexivity|apply(YAd _(@Ym7 F 1));reflexivity|apply YbO4;reflexivity].
Qed.
End Qa9d.

Module Qa9e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.
Import Q3O QVz Qa9d QFZ Qa9U.
Definition YbO9 state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition YbOA state_fee:=Yh(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP Yi(YbO9 state_fee)=Some([(strlit "amount",One)],(YbOA state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition YbOB state_fee(amount:word 64)(normal:bool):N:=if(negb state_fee&&normal)%bool then w2n amount else 0.
Theorem YbOC {F}(s t:state 64 F)state_fee arg amount ev rec tail r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->eval s arg=Some(ValWord amount) ->
evaluate(Y4i(YbO9 state_fee)arg,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)+YbOB state_fee amount(match r with None=>true|_=>false end)<=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold Y4i in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_&&_)%bool in E;[|injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0)in E;[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s(strlit "amount")amount).
lazymatch type of E with context[evaluate(YbOA _,?st)]=>change st with en in E end.
destruct(Yr7 s en ev rec tail eq_refl Ch)as(Ce&We).
assert(Amt:Ya en(strlit "amount")amount)by(unfold en,unary_entry,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(YbOA state_fee,en))as[[o|]v]eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _)in E;[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as<- <-].
assert(Done:YaK v ev rec tail/\Ygz v((ev,rec)::tail)+YbOB state_fee amount true<=Ygz en((ev,rec)::tail)).
{ destruct state_fee.
- destruct(YbNz en v ev rec tail amount out M Ce Place Amt Call)as(Cv&Weight);split;[exact Cv|change(Ygz v((ev,rec)::tail)+0<=Ygz en((ev,rec)::tail));lia].
- destruct(YbNA en v ev rec tail amount out M Ce Place Amt Call)as(Cv&Weight);split;[exact Cv|change(Ygz v((ev,rec)::tail)+w2n amount<=Ygz en((ev,rec)::tail));lia]. }
destruct Done as(Cv&Less);destruct(Yr7 v(set_locals(locals s)v)ev rec tail eq_refl Cv)as(Ct&Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as<- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:Yy v=Yy en).
{ destruct state_fee;[exact(YbO8 en v _(proj1 M)Call)|exact(YbNC en v _ _(proj1 M)Call)]. }
destruct(Yr7 en(empty_locals v)ev rec tail Same Ce)as(Ct&Wt);split;[exact Ct|destruct state_fee;change(Ygz(empty_locals v) ((ev,rec)::tail)+0<=Ygz s((ev,rec)::tail));lia].
Qed.
End Qa9e.

Module Qa9f.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU.
Definition YbOD(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma YbOE {F}(s t:state 64 F)ev rec cap:root_credit s ev rec cap ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->
(forall a,List.In a(YbOD ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev&Cur&Ch) &Gas).
assert(K:Yj s rec 16=panSem.Word(n2w 0))by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold Yj;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,Ybi,Yj;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma YbOF {F} root(start:state 64 F)site f args ev rec cap:
code start=Yi ->YmA f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->
forall a,List.In a(YbOD ev rec) ->YeW p(set_locals ls(dec_clock s))a) ->
YcE root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(YP _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in*.
assert(Mem:forall a,List.In a(YbOD ev rec) ->memory t a=memory s a).
{ intros a I;exact(YgR p en a Cs(Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run). }
assert(G:forall key,List.forallb(entry_ok key YmA)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yap _ _ Table(p,en)Cs(Yz8 _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
exact(YbOE s t ev rec cap Credit(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))Mem).
Qed.
End Qa9f.

Module QI2.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QgN QgH QcP QaK QaG Qa1.
Lemma YbOG {F}(s t:state 64 F)ev rec w cap:
root_credit s ev rec cap ->Yjf ev rec[] ->Ya s(strlit "snapshot")w ->
evaluate(Yrz,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund)))as Cur.
destruct(Ybj _ _ _ _ Run)as(_&G).
destruct(YbH _ _ _ _ _ _(Ydx s _ rec 24 Cur) (W:eval s(Var Local(strlit "snapshot"))=_)Run)as(_&_&AA).
apply(YbOE s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(Yayc _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
intros a[<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n)in Eq;rewrite !YvQ in Eq by lia;lia.
Qed.
End QI2.

Module Qa9g.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2E Qa1e Qa2Y Qa2F Qa2B Qa2H Qa2X Qa2K.
Lemma YbOH a b ds last:
List.length a=8%nat ->List.length b=8%nat ->Yu7 a*Yu7 b<YBb*Yhi ->
YaRq a b=(ds,last) ->List.length ds=7%nat/\ last<base32/\ Yu7 ds+base32^7*last<2*Yhi/\
equivalent(YBb*YaQw(Yu7 ds+base32^7*last)) (Yu7 a*Yu7 b).
Proof.
intros A B Product;unfold YaRq;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YaRV a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms& -> &Len&Small&T).
destruct(YaRW a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:Yu7 a*Yu7 b+Yu7 ms*Yhi=YBb*(Yu7 ds+base32^7*last)).
{ apply YaQt;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YaRX;[exact T|exact High]. }
pose proof(YaRY _ Small)as M;rewrite Len in M;change(Yu7 ms<YBb)in M.
assert(P:2*Yhi<YBb)by(vm_compute;reflexivity).
assert(Ubound:Yu7 ds+base32^7*last<2*Yhi).
{ assert(Yu7 ms*Yhi<YBb*Yhi)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
-
change YBb with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
- pose proof(f_equal(fun n=>n mod Yhi)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=Yu7 ds+base32^7*last)in*;unfold equivalent,YaQw;destruct(N.ltb_spec raw Yhi);[symmetry;exact Cong|].
replace(YBb*raw)with(YBb*(raw-Yhi)+YBb*Yhi)in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem YbOI {F} (s t:state 64 F)a b v:
code s=Yi ->YaRg s a b 0 ->List.length a=8%nat ->List.length b=8%nat ->
Yu7 a*Yu7 b<YBb*Yhi ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) ->number v(YaRZ a b).
Proof.
intros C Entry A B Product E;pose proof(YaRn 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaRZ;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u&Eu&Fu&Rl).
pose proof(YaRp 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z& (_&_&_&Carry&_) &Out&Rh).
assert(Code:code z=Yi)by(rewrite(YaTt _ u z Rh),(YaTt _ s u Rl);exact C).
assert(Calc:YaRq a b=(ds,last))by(unfold YaRq;rewrite L;exact U).
destruct(YbOH a b ds last A B Product Calc)as(Len&Small&_).
destruct(YaRx z ds last Len Small Out Carry)as(raw&V&Num).
rewrite YaPz in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(YaTs z t raw _ v Code V Num E).
Qed.
Theorem YbOJ {F} (s t:state 64 F)a b c d e f g h v:
let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yi ->
Yik s(strlit "a")xs ->Yik s(strlit "b")ys ->
limbs_value xs*limbs_value ys<YBb*Yhi ->
evaluate(Yh guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite YaU4 in E.
set(st:=setup_state xs ys YaU2 s).
assert(Hx:split_digits 8(limbs_value xs)=YaTv xs).
{ rewrite<-YaTx;exact(YaTy _(YaTw xs)). }
assert(Hy:split_digits 8(limbs_value ys)=YaTv ys).
{ rewrite<-YaTx;exact(YaTy _(YaTw ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(YaU9 YaU2 accumulator s a b c d e f g h
(fun ret=>number ret(YaRZ(YaTv xs) (YaTv ys)))YaU8 A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(YbOI st u(YaTv xs) (YaTv ys));[unfold st;rewrite YaUC;exact Code|apply YaUD|reflexivity|reflexivity|rewrite !YaTx;exact Product|exact Run].
Qed.

Lemma YbOK a b ds last:YaRq a b=(ds,last) ->YaRZ a b=YaQw(Yu7 ds+base32^7*last).
Proof.
unfold YaRq,YaRZ;destruct(lower_columns a b 0 8[]0)as[m c];destruct(upper_columns a b m 8 7 c);intros[= <- <-];reflexivity.
Qed.
Local Opaque YaRq YaRZ.
Lemma YbOL a b:List.length a=8%nat ->List.length b=8%nat ->Yu7 a*Yu7 b<YBb*Yhi ->
YaRZ a b<Yhi/\equivalent(YBb*YaRZ a b)(Yu7 a*Yu7 b).
Proof.
intros A B Product;destruct(YaRq a b)as[ds last]eqn:E.
destruct(YbOH _ _ _ _ A B Product E)as(_&_&Bound&Cong).
rewrite(YbOK _ _ _ _ E);split;[|exact Cong].
set(raw:=Yu7 ds+base32^7*last)in*;unfold YaQw;destruct(N.ltb_spec raw Yhi);lia.
Qed.
Theorem YbOM a b:a<YBb ->b<YBb ->a*b<YBb*Yhi ->
bn_mul a b<Yhi/\equivalent(YBb*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(YbOL _ _(YaS6 8 a)(YaS6 8 b))as W.
rewrite(split_value 8 a A),(split_value 8 b B)in W;exact(W Product).
Qed.
Lemma YbON a b:a<YBb ->b<YBb ->(a<Yhi \/b<Yhi) ->
a*b<YBb*Yhi.
Proof. intros A B[R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem YbOO a b:a<YBb ->b<YBb ->(a<Yhi \/b<Yhi) ->
bn_mul a b<Yhi/\equivalent(bn_mul a b)(a*b*YHO).
Proof.
intros A B One;destruct(YbOM a b A B(YbON a b A B One))as(Bound&H).
split;[exact Bound|];pose proof(YaS8 _ _ YHO H)as Scaled.
rewrite<-N.mul_assoc,(N.mul_comm(bn_mul a b)YHO),N.mul_assoc in Scaled.
unfold equivalent in*;rewrite<-Scaled,N.Div0.mul_mod.
change((YBb*YHO)mod Yhi)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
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
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2E Qa1e Qa2Y Qa2F Qa2B Qa2H Qa2X Qa2K Qa9g Qa2M Qa2Z Qa2R.
Local Opaque bn_mul.
Theorem YbOP top lead inv:
top<YBb ->lead<YBb ->inv<Yhi ->equivalent(inv*lead)1 ->
bn_mul(bn_mul top(bn_mul inv Y09))lead=top mod Yhi.
Proof.
intros T L I Unit.
assert(S:Y09<Yhi)by(vm_compute;reflexivity).
pose proof(proj1(YaS7 _ _ I S))as IS.
assert(P:Yhi<YBb)by(vm_compute;reflexivity).
destruct(YbOO top(bn_mul inv Y09)T ltac:(lia) (or_intror IS))as(QS&Inner).
destruct(YbOO _ _ ltac:(exact(N.lt_trans _ _ _ QS P))L(or_introl QS))as(Reduced&Outer).
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv Y09))lead)top).
{ eapply eq_trans;[exact Outer|].
pose proof(YaS8 _ _(lead*YHO)Inner)as Q.
replace(bn_mul top(bn_mul inv Y09)*lead*YHO)with(bn_mul top(bn_mul inv Y09)*(lead*YHO))by ring.
eapply eq_trans;[exact Q|].
pose proof(YaS8 _ _(top*YHO*lead*YHO) (YaS9 _ _ I S))as C.
replace(top*bn_mul inv Y09*YHO*(lead*YHO))with
(bn_mul inv Y09*(top*YHO*lead*YHO))by ring.
eapply eq_trans;[exact C|].
replace(inv*Y09*YHO*(top*YHO*lead*YHO))with
((inv*lead)*(Y09*YHO^3*top))by(change(YHO^3)with(YHO*YHO*YHO);ring).
eapply eq_trans;[exact(YaS8 _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(YaS8(Y09*YHO^3)1 top ltac:(vm_compute;reflexivity))as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.

Definition YbOQ top:=top-top mod Yhi.
Lemma YbOR top:YbOQ top=(top/Yhi)*Yhi.
Proof.
unfold YbOQ;pose proof(N.div_mod top Yhi ltac:(vm_compute;discriminate));nia.
Qed.
Lemma YbOS top:YbOQ(YbOQ top)=YbOQ top.
Proof.
unfold YbOQ at 1;rewrite YbOR,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma YbOT top inverse:top<YBb ->inverse<Yhi ->top mod Yhi=0 ->
bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:Yhi<YBb)by(vm_compute;reflexivity).
destruct(YbOO top inverse T ltac:(lia) (or_intror I))as(B&E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite(N.Div0.mul_mod top inverse Yhi),Z in E;exact E.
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
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import Qa2E Qa1e Qa2Y Qa2F Qa2B Qa2H Qa2X Qa2K Qa9g Qa2M Qa2Z Qa2R.
Local Opaque bn_mul.
Import Qa9h Qa2a Qa1c.
Lemma YbOU v n:number v n ->n<YBb.
Proof. intros(a&b&c&d&_& <-);exact(YaLZ[a;b;c;d]). Qed.
Lemma YbOV:FLOOKUP Yi(strlit "fq_mul")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_mul,Yg9)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yh guestFn_fq_mul.
Lemma YbOW {F} (s t:state 64 F)q b pc ls sh v av bv:
number av q ->number bv b ->(q<Yhi \/b<Yhi) ->code s=Yi ->
lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(YbON _ _(YbOU _ _ A)(YbOU _ _ B)One)as Product.
destruct A as(a1&a2&a3&a4& -> & <-);destruct B as(b1&b2&b3&b4& -> & <-).
unfold lookup_code in L;rewrite C,YbOV in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
eapply(YbOJ entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem YbOX lead top inverse:YaUG lead inverse ->top<YBb ->lead<YBb ->
exists k,number inverse k/\k<Yhi/\bn_mul(bn_mul top k)lead=top mod Yhi/\
bn_mul(YbOQ top)k=0.
Proof.
intros(x& (X&Inv) &Value)T L;exists(bn_mul x Y09);split;[exact Value|].
assert(K:bn_mul x Y09<Yhi)by(exact(proj1(YaS7 x Y09 X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply YbOP;try assumption;rewrite N.mul_comm;exact Inv|]].
apply YbOT;[unfold YbOQ;lia|exact K|rewrite YbOR;apply N.Div0.mod_mul].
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
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa6 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9i Qa9h Qa9g.
Lemma YbOY {F} (s t:state 64 F)x y v:
code s=Yi ->YoC s(strlit "a")x ->YoC s(strlit "b")y ->
y<Yhi ->evaluate(Yh guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v(Y12 x y Yhi).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y)as[Less|Ge].
- apply(YaUz s t x y v C X Y ltac:(lia)B Run).
- unfold Y12;
replace(x<? y)with false by(symmetry;apply N.ltb_ge;exact Ge).
exact(YaSr s t x y v C X Y Ge Run).
Qed.
Theorem YbOZ {F} (s t:state 64 F)x y base shift i:
code s=Yi ->YoC s(strlit "ai")x ->YoC s(strlit "p")y ->y<Yhi ->
Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
shift+i<13 ->evaluate(YaTc,s)=(None,t) ->
Yvm t base(shift+i) (Y12 x y Yhi).
Proof.
intros C(av&A&An) (pv&P&Pn)Yb Base Sh Id Bound E.
destruct(Ya4 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMX _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "fq_sub")=Some([(strlit "a",Yg9);(strlit "b",Yg9)],(Yh guestFn_fq_sub,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y12 x y Yhi))by
(apply(YbOY entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTZ=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTd;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@Yf5 F _ Yg5 YaTb eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(Y0a z t);[exact(f_equal fst End)|exact(YaV0 mid z YaTZ(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YbOa {F} (s t:state 64 F)dst src shift i quotient lead top:
code s=Yi ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->
Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->
YoC s(strlit "q")quotient ->Yvm s src i lead ->Yvm s dst(shift+i)top ->
quotient<Yhi ->shift+i<13 ->
evaluate(snd YJE,s)=(None,t) ->
Yvm t dst(shift+i) (Y12 top(bn_mul quotient lead)Yhi).
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Bound Run.
destruct(YdU _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUJ s YaTR src i lead bi);[|exact Lead|exact Read].
unfold YaTR;rewrite(Yus _ _ _ _ _ 32 B I);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YbOW sb z quotient lead p ls sh prod q bi Qn Bi(or_introl Qb)C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yi)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(YdU _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUJ sp YaTZ dst(shift+i)top ai(YaTd sp dst shift i Da Ss Ii));[apply(Y0a s);assumption|exact Ai]. }
change(Yvm fin dst(shift+i) (Y12 top(bn_mul quotient lead)Yhi)).
apply(YbOZ sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact(proj1(YbOO quotient lead(YbOU _ _ Qn) (YbOU _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
End Qa9j.

Module Qa9k.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa6 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9i Qa9h Qa9g Qa9j Qa1c.
Import Logic.Classical_Pred_Type.
Lemma YbOb(xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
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
Lemma YbOc {F} (s t:state 64 F)base i x:
Yvm s base i x ->Yvm t base i x ->
forall k,k<4 ->Ytr t base i k=Ytr s base i k.
Proof.
intros(a&b&c&d&V&A&B&C&D)(e&f&g&h&U&E&G&H&I).
pose proof(YbOb[a;b;c;d] [e;f;g;h]eq_refl(eq_trans V(eq_sym U)))as L.
injection L as<- <- <- <-;intros k K;assert(Cases:k=0 \/k=1 \/k=2 \/k=3)by lia;destruct Cases as[->|[->|[->| ->]]];congruence.
Qed.
Lemma YbOd b:b<YBb ->bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<Yhi)by(vm_compute;reflexivity).
destruct(YbOO 0 b ltac:(vm_compute;reflexivity)B(or_introl Z))as(Bound&E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem YbOe {F} (s t:state 64 F)dst src shift i lead top:
division_args s dst src shift 0 ->Ya s(strlit "i") (n2w i) ->
Yvm s src i lead ->Yvm s dst(shift+i)top ->shift+i<13 ->
evaluate(snd YJE,s)=(None,t) ->memory t=memory s.
Proof.
intros(Code&A&B&Sh&Q)I Lead Top Cap Run.
assert(L:lead<YBb).
{ destruct Lead as(a&b&c&d& <- &_);exact(YaLZ[a;b;c;d]). }
pose proof(YbOa s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity)Cap Run)as Updated.
rewrite(YbOd _ L)in Updated;unfold Y12 in Updated.
replace(top<? 0)with false in Updated by(symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec(YaUN dst addr(shift+i)))as[Out|Inside].
- exact(YaUP s t dst shift i Code A Sh I Run addr Out).
- unfold YaUN in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as[k K].
assert(Kb:k<4)by(apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w)by(apply NNPP;intro N;apply K;auto).
subst addr;exact(YbOc s t dst(shift+i)top Top Updated k Kb).
Qed.
End Qa9k.

Module Qa9l.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa6 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9i Qa9h Qa9g Qa9j Qa1c.
Import Logic.Classical_Pred_Type.
Import Qa9k Qa2Z.
Definition YbOf {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=
division_args s dst src shift q/\ Yvm s src n lead/\
(if i<=?n then Yvm s dst(shift+n)top else
Yvm s dst(shift+n) (Y12 top(bn_mul q lead)Yhi)) /\
forall j k,shift+n<j<13 ->k<4 ->Ytr s dst j k=Ytr orig dst j k.
Lemma YbOg {F} (orig s t:state 64 F)dst src shift n q lead top i:
shift+n<13 ->Yz9 dst src ->q<Yhi ->
i<=n ->Ya s(strlit "i") (n2w i) ->YbOf orig dst src shift n q lead top i s ->
evaluate(snd YJE,dec_clock s)=(None,t) ->YbOf orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q Active I(Args&Src&Top&High)Run.
pose proof(YaUd _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C&A&B&Sh&Qn).
pose proof(YaUP(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YaUc s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+destruct(N.leb_spec(i+1)n)as[Earlier|Last].
*apply(YaUc s);[intros k K;apply Frame,YaUa;lia|exact Top].
*assert(i=n)by lia;subst i;exact(YbOa(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+intros j k J K;rewrite<- (High j k J K);apply Frame,YaUa;lia.
Qed.
Theorem YbOh {F} (s t:state 64 F)dst src shift n q lead top ret:
division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->
Yvm s src n lead ->Yvm s dst(shift+n)top ->shift+n<13 ->Yz9 dst src ->
q<Yhi ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
Yvm t dst(shift+n) (Y12 top(bn_mul q lead)Yhi) /\
(forall j k,shift+n<j<13 ->k<4 ->Ytr t dst j k=Ytr s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set(P:=YbOf s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YbOf;destruct Args as(C&A&B&Sh&v&V&Val).
split;[unfold division_args,Ya,YoC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YaUZ n P s t ret ltac:(lia)D Start
(fun i u v=>YbOg s u v dst src shift n q lead top i Cap Disjoint Q)E)as(last&Post&Mem).
destruct Post as(_&_&Zero&High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
split;[exact(Y0a last t _ _ _ Mem Zero)|unfold Ytr in*;rewrite Mem;exact High].
Qed.
End Qa9l.

Module Qa9m.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c.
Lemma YbOi {F} (s:state 64 F)base j x:
Yvm s base j x -> (YYU s base j<->x=0).
Proof.
intros(a&b&c&d&V&A&B&C&D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=YbOb[a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0]eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/k=1 \/k=2 \/k=3)by lia;destruct Cases as[->|[->|[->| ->]]];assumption.
Qed.
Lemma YbOj {F} (s t:state 64 F)base d v x:d<13 ->
Yvm s base d x ->YVv s base(d+1) ->YaVO s base v ->memory t=memory s ->
(x=0/\ YYM t base d v) \/ (x<>0/\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(YbOi s base d x Slot)as Empty.
destruct(N.eq_dec x 0)as[Z|NZ].
- left;split;[exact Z|apply(YaVS s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j)as[<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~YYU s base d)by(intro H;apply NZ;apply Empty;exact H).
destruct K as[(V&All)|(j&Bound& -> &Nonzero&Tail)].
+exfalso;apply Full;intros k Kb;apply All;lia.
+assert(j=d)by(destruct(N.lt_trichotomy j d)as[Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
Qed.
End Qa9m.

Module Qa9n.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m.
Theorem YbOk {F} (s t:state 64 F)dst src d n q lead top:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->
YoC s(strlit "cf")q ->Yvm s src n lead ->Yvm s dst d top ->
Yz9 dst src ->Yyz s dst ->q<Yhi ->bn_mul q lead=top mod Yhi ->
YVv s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s|+ (strlit "d0",v) /\Yvm t src n lead/\
Yvm t dst d(YbOQ top) /\ YVv t dst(d+1) /\
((YbOQ top=0/\YYM t dst d v) \/ (YbOQ top<>0/\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(Ya4 _ _ _ _ E)as(u&Sub&Deg).
destruct(YaVR s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent&fin&ret&Args&Db&Me&Run&Mu&Loc).
assert(Sum:d-n+n=d)by lia.
assert(Lead':Yvm ent src n lead)by(apply(Y0a s);assumption).
assert(Top':Yvm ent dst(d-n+n)top)by(rewrite Sum;apply(Y0a s);assumption).
destruct(YbOh ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q Run)as(Val&Above).
rewrite Sum,Product in Val;unfold Y12 in Val;replace(top<? top mod Yhi)with false in Val by(symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:YVv u dst(d+1)).
{ intros j k J K;unfold Ytr;rewrite Mu;change(Ytr fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold Ytr;rewrite Me;apply High;lia. }
assert(Lfin:Yvm fin src n lead).
{ apply(YaUc ent);[|exact Lead'];intros k K;apply(YaVM ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:Yyz u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold Yyz in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVP u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
assert(U:Yvm u dst d(YbOQ top))by(apply(Y0a fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(Y0a fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(Y0a u);assumption|split;[unfold YVv,Ytr in*;rewrite Mt;exact HighU|]].
exact(YbOj u t dst d v _(proj2 Bound)U HighU Know Mt).
Qed.
End Qa9n.

Module Qa9o.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ.
Theorem YbOl {F} (s t:state 64 F)dst src qbase d n lead top inverse:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse ->YaUG lead inverse ->
n<=d<13 ->Yvm s src n lead ->Yvm s dst d top ->
Yz9 dst src ->Yz9 qbase dst ->Yz9 qbase src ->
Yyz s dst ->YVv s dst(d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ Yvm t src n lead/\Yvm t dst d(YbOQ top) /\YVv t dst(d+1) /\
((YbOQ top=0/\YYM t dst d v) \/ (YbOQ top<>0/\v=ValWord(n2w d))) /\
exists k,number inverse k/\ bn_mul(YbOQ top)k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<YBb)by(destruct Lead as(a&b&c&e& <- &_);exact(YaLZ[a;b;c;e])).
assert(T:top<YBb)by(destruct Top as(a&b&c&e& <- &_);exact(YaLZ[a;b;c;e])).
destruct(YbOX lead top inverse Inv T L)as(x&X&Xb&Cancel&Stuck).
destruct(YdU _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUJ s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yus _ _ _ _ _ 32 D D0);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as<-.
pose proof(YbOW st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qbase/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Same:forall base,Yz9 qbase base ->YaVX s mid base).
{ intros base Ab j k J K;rewrite(YaVa sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold Ytr;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaK.Ybj _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:Yyz mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold Yyz in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ YoC mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,YoC;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
destruct(YbOk mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn
(YaUc s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead)
(YaUc s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)
Apart Ac(proj1(YbOO top x T(YbOU _ _ X) (or_intror Xb)))Cancel
(YaVZ s mid dst(d+1) (Same dst Qd)High)End)as(v&Loc&Lf&Vf&Hf&Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn[YcQ set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa9o.

Module Qa9p.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o.
Definition YbOm {F} (s:state 64 F)dst src qb d n lead top inverse:=
code s=Yi/\Ya s(strlit "r0")dst/\Ya s(strlit "r1")src/\
Ya s(strlit "q")qb/\Ya s(strlit "d0") (n2w d) /\Ya s(strlit "d1") (n2w n) /\
FLOOKUP(locals s)(strlit "linv")=Some inverse/\Yvm s src n lead/\Yvm s dst d top/\
Yyz s dst/\YVv s dst(d+1).
Theorem YbOn {F} (s t:state 64 F)dst src qb d n lead top inverse:
n<=d<13 ->YaUG lead inverse ->Yz9 dst src ->Yz9 qb dst ->Yz9 qb src ->
YbOQ top=top ->top<>0 ->YbOm s dst src qb d n lead top inverse ->
evaluate(While YQf division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s)as fuel eqn:Fuel;revert s Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Yaif s d n ltac:(lia)ltac:(lia)D0 D1)in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound))in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yio division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YbOl(dec_clock s)u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as(v&D0' &Lead' &Top' &High' &Cases&_).
rewrite Fixed in Top',Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u eq_refl);[|exact E].
unfold YbOm;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with|- Ya _(strlit "d0")_/\ _=>split;[exact D0'|]
| |- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybk key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybk(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold Yyz in*;rewrite Dom;exact Access.
Qed.
End Qa9p.

Module Qa9q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o Qa9p.
Theorem YbOo {F} (s t final:state 64 F)dst src qb d n lead top inverse:
n<=d<13 ->YaUG lead inverse ->Yz9 dst src ->Yz9 qb dst ->Yz9 qb src ->
YbOm s dst src qb d n lead top inverse ->
evaluate(division_iteration,dec_clock s)=(None,t) ->
evaluate(While YQf division_iteration,t)=(None,final) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\YYM t dst d v/\
Yvm t src n lead/\Yvm t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)Run Tail.
destruct(YbOl(dec_clock s)t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as(v&D0' &Lead' &Top' &High' &Cases&_).
destruct Cases as[[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(YbOn t final dst src qb d n lead(YbOQ top)inverse Bound Inv Apart Qd Qs(YbOS top)NZ);[|exact Tail].
unfold YbOm;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with|- Ya _(strlit "d0")_/\ _=>split;[exact D0'|]
| |- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybk key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybk(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold Yyz in*;rewrite Dom;exact Access.
Qed.
End Qa9q.

Module Qa9r.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o Qa9p Qa9q Qa2v Qa3Z QbW Qat QaE Qc9 QQ.


Definition YbOp {F} (s:state 64 F)dst src qb n lead inverse:=
mapped s/\ Ya s(strlit "r0")dst/\ Ya s(strlit "r1")src/\ Ya s(strlit "q")qb/\
Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse/\
Yvm s src n lead/\ Yyz s dst.
Lemma YbOq {F} (s:state 64 F)base d:exists top,Yvm s base d top.
Proof.
exists(limbs_value[YaV5 s base d 0;YaV5 s base d 1;YaV5 s base d 2;YaV5 s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply YaV9].
Qed.
End Qa9r.

Module Qa9s.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o Qa9p Qa9q Qa2v Qa3Z QbW Qat QaE Qc9 QQ Qa9r.
Theorem YbOr {F} (s t:state 64 F)dst src qb n lead inverse value:
n<13 ->YaUG lead inverse ->Yz9 dst src ->Yz9 qb dst ->Yz9 qb src ->
YbOp s dst src qb n lead inverse ->FLOOKUP(locals s)(strlit "d0")=Some value ->YYM s dst 13 value ->
evaluate(While YQf division_iteration,s)=(None,t) ->
YbOp t dst src qb n lead inverse/\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ YYM t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M&D&S&Q&D1&LX&Lead&Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> &Zero)|(d&Db& -> &NZ&High)].
- rewrite(Yaig s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite(Yaif s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yio division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YbOq s dst d)as(top&Top).
assert(Context:YbOm s dst src qb d n lead top inverse)by(unfold YbOm;repeat first[assumption|exact(proj1 M)|split]).
destruct(YbOo s u t dst src qb d n lead top inverse(conj Active Db)Inv Apart Qd Qs Context Run E)
as(v&V&Next&Lu&Cleared).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(Yaie u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YQ _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybk key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybk(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_);unfold Yyz;rewrite Dom;exact Ac.
Qed.
End Qa9s.

Module Qa9t.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa9r Qa9s.
Definition YbOs {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,
n<13/\YaUG lead inv/\Yz9 a b/\Yz9 qb a/\Yz9 qb b/\
YbOp s a b qb n lead inv/\FLOOKUP(locals s)(strlit "d0")=Some v/\YYM s a 13 v/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YKh tmp a.
Definition YbOt {F} (s:state 64 F)n:=exists a b qb x y tmp lead v,
mapped s/\Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\
Ya s(strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v/\YYM s a 13 v/\
n<13/\0<lead/\Yvm s b n lead/\
Yyz s a/\Yz9 a b/\Yz9 qb a/\Yz9 qb b/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YKh tmp a.
Lemma YbOu {F} (s u:state 64 F)n:
YbOt s n ->caller_path YazN YKa u Yb38 s ->YbOs u n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Path.
unfold Yb38 in Path;inversion Path;subst.
unfold Yb37 in H7;inversion H7;subst.
pose proof(Yb3A _ _ _ _ _ H14 eq_refl)as Same;subst u.
assert(Num:number v0 lead).
{ apply(YaUJ s(indexed_address(strlit "r1")(strlit "d1")32)b n lead v0);[rewrite(Yus _ _ _ _ _ 32 B D1);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
pose proof(proj1 M)as Code.
assert(Decl:FLOOKUP Yi(strlit "fq_inv")=Some([(strlit "a",Yg9)],(Yh guestFn_fq_inv,Yg9)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s))with(code s)in Look;rewrite Code,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set(entry:=st)in H11 end.
assert(Answer:YaUG lead v1)by(apply(YaUH entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s)by(exact(f_equal fst(@YSG F _(Yta 9)_ inverse_data entry mid _ Code H11))).
set(u:=set_var(strlit "linv")v1(set_locals(locals(set_var(strlit "lead")v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u)by exact(YQ _ _ _ _ H11(M:mapped entry)).
assert(Cells:forall base,YaVX s u base).
{ intros base j k J K;unfold Ytr;change(memory u)with(memory mid);rewrite Mem;reflexivity. }
assert(Degree':YYM u a 13 v).
{ unfold YYM,YVv,YYU,Ytr in Degree|-*;change(memory u)with(memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold YbOp;split;[exact UM|];unfold Ya;repeat first[solve[unfold Yyz;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact(Y0a s u b n lead Mem Slot)|apply(YaVY s u _(Cells _));assumption|unfold Yyz in*;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold Ya;repeat first[split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qa9t.

Module Qa9u.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa9t Qa9r Qa6Z.
Lemma YbOv {F} (s t:state 64 F)n:
YbOt s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YKh qb a/\YKh qb b) ->
evaluate(Yb3C,s)=(None,t) ->YbOt t n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Layout E.
destruct(Layout a b qb A B Q)as(Align&Room&Br&Sa&Sb).
destruct(Yb3E _ _ qb(proj1 M)Q Align Room E)as(Loc&Cells).
pose proof(Cells a Ar Sa)as Ca;pose proof(Cells b Br Sb)as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(YQ _ _ _ _ E M)|].
unfold Ya in*;rewrite Loc.
repeat first[assumption|exact(Yb3F s t a 13 v ltac:(lia)Ca Degree)|exact(YaUc s t b n lead(fun k K=>Cb n k N K)Slot)|
solve[unfold Yyz;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma YbOw {F} (s u:state 64 F)n:YbOt s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YKh qb a/\YKh qb b) ->
caller_path YazN YKa u Yb3D s ->YbOs u n.
Proof.
intros Data Layout Path;unfold Yb3D in Path;inversion Path;subst.
eapply YbOu;[eapply YbOv;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition YbOx {F} (s:state 64 F):=exists a b qb x y tmp,
Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
Yyz s a/\Yyz s b/\
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n a+416<dimword 64/\w2n b+416<dimword 64/\
w2n tmp+416<dimword 64/\YKh qb a/\YKh qb b/\YKh a b/\YKh tmp a.
Local Opaque YD6 YKa Yb3D Yb3L Yi evaluate.
Theorem YbOy {F} (s u:state 64 F):
mapped s ->YbOx s ->caller_path YazN YKa u YD6 s ->
exists n,YbOs u n.
Proof.
intros M(a&b&qb&x&y&tmp&A&B&Q&X&Y&T&Aa&Ab&Align&Rq&Ar&Br&Tr&Qa&Qb&Apart&Sep)Path.
rewrite pass_scan_shape in Path.
destruct(Yb3J _ _ _ _ _ b M B Ab Path)as(d1&s1&Guard&Deg1&Mem1&Dom1&Loc1&M1).
destruct(Yazf _ _ Guard)as(G&Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1)by(rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as[[Zero _]|(n&Small& -> &NZ&_)].
{ rewrite Zero in Have1;contradiction(Yb3M _ _ Have1 G). }
assert(A1:Ya s1(strlit "r0")a)by(unfold Ya;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:Yyz s1 a)by(unfold Yyz;rewrite Dom1;exact Aa).
destruct(Yb3J _ _ _ _ _ a M1 A1 Ac1 Tail)as(v&st&Rest&Degree&Mem&Dom&Loc&Map).
assert(Data:memory st=memory s)by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:Ya st(strlit "q")qb)by(unfold Ya;rewrite Keys by discriminate;exact Q).
assert(Ast:Ya st(strlit "r0")a)by(unfold Ya;rewrite Keys by discriminate;exact A).
assert(Bst:Ya st(strlit "r1")b)by(unfold Ya;rewrite Keys by discriminate;exact B).
exists n;eapply YbOw;[| |exact Rest].
- destruct(YbOq s b n)as(lead&Slot).
assert(Pos:0<lead)by(destruct(N.eq_dec lead 0);[exfalso;exact(NZ(proj2(YaVG _ _ _ _ Slot)e))|lia]).
assert(Cells:forall base,YaVX s st base)by(intros base j k J K;unfold Ytr;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(Yb3F s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold Ytr;rewrite Mem;reflexivity))Degree)|].
assert(Access:Yyz st a)by(unfold Yyz;rewrite Dom,Dom1;exact Aa).
repeat first[assumption|exact(Y0a s st b n lead Data Slot)|
solve[apply YaUb;unfold YKh in*;lia]|solve[unfold Ya;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold Ya in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as<-;injection B' as<-;injection Q' as<-;auto.
Qed.
End Qa9u.

Module Qa9v.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa6 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9i Qa9h Qa9g Qa9j Qa1c.
Import Logic.Classical_Pred_Type.
Import Qa9k.
Theorem YbOz {F} (s t:state 64 F)dst src shift n ret:
division_args s dst src shift 0 ->Ya s(strlit "db") (n2w n) ->shift+n<13 ->
(forall i,i<=n ->exists a b,Yvm s src i a/\ Yvm s dst(shift+i)b) ->
evaluate(Yh guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift 0/\ memory u=memory s).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ split;[|reflexivity];destruct Args as(C&A&B&Sh&v&V&Val).
unfold division_args,YoC,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->
evaluate(snd YJE,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I[Ar Mem]Body;split;[exact(YaUd _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active)as(a&b&Src&Dst).
transitivity(memory u);[|exact Mem].
exact(YbOe(dec_clock u)v dst src shift i a b Ar I
(Y0a s(dec_clock u)src i a Mem Src) (Y0a s(dec_clock u)dst(shift+i)b Mem Dst)ltac:(lia)Body). }
destruct(YaUZ n P s t ret ltac:(lia)Db Start Step Run)as(last& [_ Preserved] &End).
exact(eq_trans End Preserved).
Qed.
End Qa9v.

Module Qa9w.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o Qa9p Qa9q Qa2v Qa3Z QbW Qat QaE Qc9 QQ Qa9r Qa9v.
Lemma YbP0 {F} (s t:state 64 F)dst src d n:
code s=Yi ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->
Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->
YoC s(strlit "cf")0 ->Yyz s dst ->
~YYU s dst d ->YVv s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->
memory t=memory s/\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(Ya4 _ _ _ _ End)as(u&Sub&Deg).
destruct(YaVR s u dst src d n 0 C D S D0 D1(proj1 Bounds)Q Sub)as(ent&fin&ret&Args&Db&Me&R&Mu&Loc).
assert(P:memory fin=memory ent).
{ apply(YbOz ent fin dst src(d-n)n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(YbOq ent src j)as[a A];destruct(YbOq ent dst(d-n+j))as[b B];exists a,b;auto. }
assert(M:memory u=memory s)by(rewrite Mu,P,Me;reflexivity).
assert(Au:Yyz u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold Yyz in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVP u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(YbOq s dst d)as[x X];assert(Xu:Yvm u dst d x)by(apply(Y0a s);assumption).
assert(HighU:YVv u dst(d+1))by(unfold YVv,Ytr in*;rewrite M;exact High).
destruct(YbOj u t dst d v x(proj2 Bounds)Xu HighU Know Mt)as[[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(YaVG s dst d x X)Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qa9w.

Module Qa9x.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qag QcD.
Open Scope N_scope.
Import Qac.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition YbP1 {F} (p:prog 64):=forall(s t:state 64 F)r,code s=Yi ->
evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition YbP2 {F} f:=forall(vs:list(v 64))pc ls sh,lookup_code Yi f vs=Some(pc,(ls,sh)) ->@YbP1 F pc.
Definition YbP3 {F} allow:=forall f,allow f=true ->@YbP2 F f.
Definition YbP4(p:prog 64):=match p with
|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate Yi.
Lemma YbP5 {F} p:YbP4 p=true ->@YbP1 F p.
Proof.
destruct p;intro H;cbn[YbP4]in H;try discriminate H;
try match type of H with(match ?k with Local=>_|Global=>_ end)=_=>destruct k;try discriminate H end;
intros s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check(allow:mlstring->bool) (p:prog 64) :=
match p with
|panLang.Primitive _ _ _=>true
|panLang.Call(Some(None,None))f _|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f
|Seq p q|If _ p q=>ambient_check allow p&&ambient_check allow q
|Dec _ _ _ p|While _ p=>ambient_check allow p
|DecCall _ _ f _ p=>allow f&&ambient_check allow p
|_=>YbP4 p end.
Lemma YbP6 {F} allow(env:@YbP3 F allow)p:
ambient_check allow p=true -> @YbP1 F p.
Proof.
induction p;try solve[apply YbP5].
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
- exact(@Ya8h F _ ambient _ _(IHp A)_ _ _ C E).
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
Fixpoint ambient_routine(depth:nat)name:=
match depth with O=>false|S k=>match FLOOKUP Yi name with
|Some(_,(p,_))=>ambient_check(ambient_routine k)p|None=>false end end.
Theorem YbP7 {F} k: @YbP3 F(ambient_routine k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[ambient_routine]in Safe.
destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exact(YbP6 _ IH _ Safe).
Qed.
Import QTZ.
Lemma YbP8 {F}:@YbP1 F division_iteration.
Proof. apply(YbP6 _(YbP7 10));vm_compute;reflexivity. Qed.
End Qa9x.

Module Qa9y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o Qa9p Qa9q Qa2v Qa3Z QbW Qat QaE Qc9 QQ Qa9r Qa9v Qoe Qa9x.
Lemma YbP9 {F} (s t:state 64 F)qb d n cf:
Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->
n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->
evaluate(panLang.Store YaVW(Var Local(strlit "cf")),s)=(None,t) ->
Yvm t qb(d-n)0/\ (YYU s qb(d-n) ->memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVW=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn[YaVW YaVV eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(YaV0 s t YaVW(Var Local(strlit "cf"))qb(d-n)0 cf ltac:(lia)At V Num Store)|intro Empty].
destruct Num as(a&b&c&e& -> &Val);pose proof(YaMN a b c e Val)as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(YaSu s t YaVW(Var Local(strlit "cf"))qb _ _ _ _ _ At V Store addr).
set(slot:=d-n)in*;cbn[limb_writes written_value];repeat rewrite<-N.add_assoc.
pose proof(Empty 0 ltac:(lia))as A;pose proof(Empty 1 ltac:(lia))as B;pose proof(Empty 2 ltac:(lia))as C;pose proof(Empty 3 ltac:(lia))as H.
unfold Ytr in A,B,C,H;rewrite N.add_0_r in A;change(8*1)with 8 in B;change(8*2)with 16 in C;change(8*3)with 24 in H.
repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma YbPA {F} p(s t:state 64 F):@YbP1 F p ->code s=Yi ->
evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run)as Ambient;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&Sh&Be&E&Base&Struct&Code&_).
destruct s,t;unfold ambient in Ambient;cbn in*;injection Ambient;intros;subst;reflexivity.
Qed.
End Qa9y.

Module Qa9z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa9p Qa9r Qa9w Qa9y Qoe Qa9x.
Theorem YbPB {F} (s t:state 64 F)dst src qb d n lead top inverse:
YbOm s dst src qb d n lead top inverse ->n<=d<13 ->YaUG lead inverse ->
Yz9 qb dst ->YbOQ top=top ->top<>0 ->
evaluate(division_iteration,s)=(None,t) ->
YYU t qb(d-n) /\ (YYU s qb(d-n) ->t=set_clock(clock t)s).
Proof.
intros(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<YBb)by(destruct Lead as(a&b&c&e& <- &_);exact(YaLZ[a;b;c;e])).
assert(T:top<YBb)by(destruct Top as(a&b&c&e& <- &_);exact(YaLZ[a;b;c;e])).
destruct(YbOX lead top inverse Inv T L)as(x&X&Xb&Cancel&Stuck);rewrite Fixed in Stuck.
destruct(YdU _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUJ s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(Yus _ _ _ _ _ 32 D D0);unfold Ygp;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhk _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as<-.
pose proof(YbOW st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSx F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya4 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qb/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Saved:=YbP9 sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite<-Stuck;exact Cf)Store).
assert(Same:forall base,Yz9 qb base ->YaVX s mid base).
{ intros base Ab j k J K;rewrite(YaVa sc mid qb d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold Ytr;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaK.Ybj _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:Yyz mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold Yyz in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ YoC mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,YoC;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).

assert(Mn0:YoC mid(strlit "cf")0)by(rewrite<-Stuck;exact Mn).
assert(Tmid:Yvm mid dst d top)by(exact(YaUc s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)).
destruct(YbP0 mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac
ltac:(intro Z;apply NZ;apply(YaVG mid dst d top Tmid);exact Z)
(YaVZ s mid dst(d+1) (Same dst Qd)High)End)as[SameMem SameLoc].
destruct Saved as[Cleared Id];split.
- apply(proj2(YaVG _ _ _ _(Y0a mid fin qb(d-n)0 SameMem Cleared)));reflexivity.
- intro Empty;apply(YbPA division_iteration s _ YbP8 C Original).
+apply(YaXu(strlit "top")tv);apply(YaXu(strlit "cf")cf);rewrite SameLoc,Lm;reflexivity.
+change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold YYU,Ytr in*;cbn[sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
End Qa9z.

Module QaA0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b QeY Qa1f Qa2H QN QT Qig Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yi.
Import Ast.
Import QeY Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 Qh6 Qa2L Qa2N Qa20 Qa2O QnL Qa2K QdU Qa2Q QhL Qa2P QGw Qa0 Qa2R Qvk QfI Qag QaD Qa2U Qhm QcD Qa2V Qa2Z Qa2Y Qa2a Qa6 QdY QaZ Qa2b QaP QcK QfU Qa2c QZ QGc Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QTX QUe.

Import QTP Qay QTY QaK Qa9l Qa9k Qa9h Qa9i Qa9g Qa1c Qa9m Qa9n QTZ Qa3a Qa9o Qa9r Qa9p Qa9z QbW Qat QaE Qc9 QQ QfG Qa3Z Qa2v.
Lemma YbPC {F} (s u t:state 64 F)flag r:
eval s YQf=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->
evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While YQf division_iteration,s)=(r,t) ->
evaluate(While YQf division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:L;[apply N.eqb_eq in L;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma YbPD {F} (s u:state 64 F)dst src qb n lead inverse:
YbOp s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->
Yvm u src n lead ->YbOp u dst src qb n lead inverse.
Proof.
intros(M&D&S&Q&D1&Linv&L&Access)Run Lu;unfold YbOp;split;[exact(YQ _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybk key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybk(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold Yyz in*;rewrite Dom;exact Access.
Qed.
Definition YbPE {F} (s:state 64 F)dst qb n fuel:=
(exists j,YaX8 s dst j/\fuel=j+2) \/
exists d top,n<=d<13/\Ya s(strlit "d0")(n2w d) /\YVv s dst(d+1) /\
Yvm s dst d top/\YbOQ top=top/\top<>0/\
(fuel=2 \/ (fuel=1/\YYU s qb(d-n))).
Lemma YbPF {F} (s:state 64 F)dst src qb n lead inverse fuel body:
(forall st:state 64 F,mapped st ->Ya st(strlit "d1") (n2w n) ->Qc9.YbL st division_iteration body) ->
n<13 ->YaUG lead inverse ->Yz9 dst src ->Yz9 qb dst ->Yz9 qb src ->
YbOp s dst src qb n lead inverse ->YaX8 s dst fuel ->
Qc9.YbL s(While YQf division_iteration)
(let g:=YI(While YQf division_iteration)in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun(u:state 64 F)j=>YbOp u dst src qb n lead inverse/\YbPE u dst qb n j/\evaluate(While YQf division_iteration,u)=(r,t)).
assert(Max:fuel<=13)by(destruct Index as[[->_]|(d&D& -> &_)];lia).
eapply N.le_trans with(m:=YI(While YQf division_iteration)+(YI(While YQf division_iteration)+body)*(fuel+2)).
2:{ set(g:=YI(While YQf division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(Ynt YI YQf division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u(Ctx&Phase&Loop)G NZ Cl Run Nt.
destruct Ctx as(M&D&S&Q&D1&Linv&L&Acc).
assert(Ctx:YbOp st dst src qb n lead inverse)by(unfold YbOp;repeat first[assumption|split]).
split;[intros h H;exact(Paid(dec_clock st)M D1 res u h Run Nt H)|].
assert(Pos:0<j)by(destruct Phase as[(i&_& ->)|(d&a&_&_&_&_&_&_& [->|[->_]])];lia).
destruct res as[res|];[destruct res;try exact Pos;exfalso;exact(Yio division_iteration eq_refl(dec_clock st)u _ Run)|].
pose proof(YbPC st u t flag r G NZ Cl Run Loop)as Again.
destruct Phase as[(i&Index' & ->)|(d&top&Bound&D0&High&Top&Fixed&Nonzero&Reserve)].
- destruct(YaX9 st dst i n flag Ncap Index' D1 G NZ)as(d&Bound& -> &D0&High).
destruct(YbOq st dst d)as(top&Top).
destruct(YbOl(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as(v&Value&Lu&Tu&Hu&Cases&_).
pose proof(YbPD st u dst src qb n lead inverse Ctx Run Lu)as Stay.
destruct Cases as[[Z Cert]|[Ne ->]].
+destruct Cert as[(-> &_)|(nd&Less& -> &_&Above)].
*exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
*exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(YbOQ top);repeat first[assumption|exact(YbOS top)|left;reflexivity|split]|exact Again]]].
- assert(Context:YbOm(dec_clock st)dst src qb d n lead top inverse)by(unfold YbOm;repeat first[assumption|exact(proj1 M)|split]).
destruct(YbPB(dec_clock st)u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run)as[Cleared Same].
destruct Reserve as[->|[->Empty]].
+destruct(YbOl(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as(v&Value&Lu&Tu&Hu&Cases&_).
rewrite Fixed in Tu,Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(YbPD st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first[assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+exfalso;apply Ok;assert(U:u=set_clock(clock u)st)by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st)by(pose proof(evaluate_clock _ _ _ _ Run)as H;cbn[dec_clock set_clock clock]in H;lia).
apply(Ya4Q(While YQf division_iteration)st(clock u)r t Sm Loop);rewrite<-U;exact Again.
Qed.

Definition YbPG:=option_map(fun b=>let g:=YI(While YQf division_iteration)in g+(g+b)*15)Yaic.
Theorem YbPH {F} (s:state 64 F)dst src qb n lead inverse fuel price:
YbPG=Some price ->n<13 ->YaUG lead inverse ->Yz9 dst src ->Yz9 qb dst ->Yz9 qb src ->
YbOp s dst src qb n lead inverse ->YaX8 s dst fuel ->
Qc9.YbL s(While YQf division_iteration)price.
Proof.
unfold YbPG;destruct Yaic as[b|]eqn:B;[|discriminate];intros[= <-]Cap.
apply YbPF;[intros st M D;exact(Yaid st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:YbPG=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End QaA0.

Module QaA1.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QTZ Qa2v Qa3Z QTY QTP Qa2Z Qa2d Qa24 Qa2u QcV QkJ QbS Qat QbW QxH Qc9 QU.
Open Scope N_scope.
Import Qa9r QaA0 Qa3c QBO Qa3X Qa3W.
Definition YbPI:=match Yaij with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition YbPJ:=match YaXJ Yaii,Ymv(YaX YCP)2 YbPI with
|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:YbPJ=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma YbPK {F} price:YbPJ=Some price ->@Ycm F YI Yaij price.
Proof.
unfold YbPJ;destruct(YaXJ Yaii)as[a|]eqn:A;[|discriminate].
destruct(Ymv(YaX YCP)2 YbPI)as[b|]eqn:B;[|discriminate].
intros[= <-]s r t k M.
exact(YGU Yaii YbPI a b s M
(fun res u h=>YaXK Yaii a A s res u h M)
(@YaIb F(YaX YCP)2 YaX6 YbPI b B)r t k).
Qed.
Theorem YbPL {F} (s:state 64 F)a b qb n lead inv v:
n<13 ->YaUG lead inv ->Yz9 a b ->Yz9 qb a ->Yz9 qb b ->
YbOp s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->YYM s a 13 v ->
YbL s YKa 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(Yaip s a v Slot Cert)as[fuel Index].
apply(YGU(panLang.While YQf division_iteration)Yaij 913789 42786813772655 s(proj1 Ctx)).
- exact(YbPH s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YbPK F _ reflected_full_rotation).
Qed.
End QaA1.

Module QaA2.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qbr QbS Qa9u Qa9t QaA1 Qa9s Qa9r Qa6b.
Lemma YbPM {F} (s t:state 64 F)n:YbOs s n ->
evaluate(YKa,s)=(None,t) ->YVW t<=n.
Proof.
intros(a&b&qb&x&y&tmp&lead&inv&v&N&Inv&AB&QA&QB&C&D&V&X&Y&T&Rt&Ra&Sep)E.
destruct(Qa0.Ya4 _ _ _ _ E)as(u&Div&Rot).
destruct(YbOr _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)
as((M&A&B&_) &val&_&Rem).
assert(P:Ya u(strlit "s0")x/\Ya u(strlit "s1")y/\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;match goal with|-FLOOKUP _ ?key=_=>rewrite(Ybk key(While YQf division_iteration)eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as(Xu&Yu&Tu).
destruct(Yain u t a b x y tmp(proj1 M)A B Xu Yu Tu Rt Rot)
as(_&Next&_&_&_&Cells).
unfold YVW;rewrite Next;change(YaiK t a<=n).
rewrite(Yaim u t a(Cells a Ra Sep));exact(YaiN _ _ _ _ Rem).
Qed.
Theorem YbPN {F} (s t:state 64 F)r:
mapped s ->YbOx s ->evaluate(YD6,s)=(r,t) ->
(r=None \/r=Some panSem.Continue) ->YVW t<YVW s.
Proof.
intros M Arrays E[->| ->];[|exfalso;exact(Yb02 _ _ _ E)].
destruct(YazO _ _ _ _(reached_root YD6 s)E)as(u&last&Path&_&Rot&End).
destruct(YbOy _ _ M Arrays Path)as(n&Inputs).
pose proof(YbPM _ _ _ Inputs Rot)as Bound.
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&N&_&_&_&_& (_&_&_&_&D1&_) &_).
destruct Arrays as(a0&b0&qb0&x0&y0&tmp0&_&B&_&_&_&_&_&Acc&_).
pose proof(YazT s u b0 n(proj1 M)B Acc N D1 Path);lia.
Qed.
Import Qa6a Qa3c.
Local Opaque YD6 YKa YaX YCP source_work evaluate.
Lemma YbPO {F} (s t:state 64 F)r k:mapped s ->YbOx s ->
evaluate(YD6,s)=(r,t) ->r<>Some TimeOut ->source_work YI YD6 s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@Ye6 F _ YaX6 _ _ reflected_prefix)as Prefix.
destruct(Yb3Q _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold pass_cost,Yafw in*;lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaN YI YKa u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbOy _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YbPL u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold pass_cost,Yafw in*;lia.
Qed.
Import Qa6D.
End QaA2.

Module QaA3.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qab Qa6d Qa9u QaA2.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:Ya s(strlit "r0")a;workspace_r1:Ya s(strlit "r1")b;
workspace_q:Ya s(strlit "q")qb;workspace_s0:Ya s(strlit "s0")x;
workspace_s1:Ya s(strlit "s1")y;workspace_tmp:Ya s(strlit "tmp")tmp;
workspace_a_read:Yyz s a;workspace_b_read:Yyz s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:YKh qb a;workspace_q_b:YKh qb b;workspace_a_b:YKh a b;
workspace_s0_layout:Yb3V a b x;workspace_s1_layout:Yb3V a b y;workspace_tmp_layout:Yb3V a b tmp}.
Definition YbPP {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma YbPQ {F} (s:state 64 F):YbPP s ->YbOx s.
Proof.
intros(a&b&qb&x&y&tmp& [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy[Tr[Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque YD6 YKa evaluate Yi.
Lemma YbPR {F} (s t:state 64 F)a b qb x y tmp:
mapped s ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->
Ya s(strlit "q")qb ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->
w2n tmp+416<dimword 64 ->evaluate(YKa,s)=(None,t) ->
Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "q")qb/\
Ya t(strlit "s0")y/\Ya t(strlit "s1")tmp/\Ya t(strlit "tmp")x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(Qa0.Ya4 _ _ _ _ Run)as(mid&Div&Rot).
assert(Keep:forall key,framed key(While YQf division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)
by(intros;apply(Ybk _ _ H _ _ _ Div Logic.I)).
assert(Keys:Ya mid(strlit "r0")a/\Ya mid(strlit "r1")b/\Ya mid(strlit "s0")x/\Ya mid(strlit "s1")y/\Ya mid(strlit "tmp")tmp)
by(unfold Ya;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as(Am&Bm&Xm&Ym&Tm).
destruct(Yain mid t a b x y tmp(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))Am Bm Xm Ym Tm Tr Rot)as(At&Bt&Xt&Yt&Tt&_).
assert(Qt:Ya t(strlit "q")qb)by(unfold Ya;rewrite(Ybk(strlit "q")YKa eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem YbPS {F} (s t:state 64 F)a b qb x y tmp:
mapped s ->full_workspace s a b qb x y tmp ->evaluate(YD6,s)=(None,t) ->
full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as[A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(YazO _ _ _ _(reached_root YD6 s)Run)as(u&last&Path&Here&Rot&_).
assert(Registers:forall key,In key Yb3S ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key/\FLOOKUP(locals t)key=FLOOKUP(locals last)key/\memory t=memory last)
by(intros key In;exact(Yb3U s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key Yb3S ->Ya s key w ->Ya u key w)
by(intros key w In;unfold Ya;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key Yb3S ->Ya last key w ->Ya t key w)
by(intros key w In;unfold Ya;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac Yhq:=cbn[Yb3S List.map In];auto 7.
destruct(YbPR u last a b qb x y tmp(path_mapped _ _ _ _ M Here)
(Enter(strlit "r0")_ ltac:(Yhq)A) (Enter(strlit "r1")_ ltac:(Yhq)B) (Enter(strlit "q")_ ltac:(Yhq)Q)
(Enter(strlit "s0")_ ltac:(Yhq)X) (Enter(strlit "s1")_ ltac:(Yhq)Y) (Enter(strlit "tmp")_ ltac:(Yhq)T) (proj1 St)Rot)
as(At&Bt&Qt&Xt&Yt&Tt).
pose proof(proj2(proj2(Registers(strlit "r0")ltac:(Yhq))))as Mem.
assert(Cells:forall base,Yail last t base)by(intros base j k J K;unfold Ytr;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
constructor;try assumption;try solve[eapply Exit;[Yhq|assumption]].
- unfold Yyz;rewrite Dom;exact Ab.
- unfold Yyz;rewrite Dom;exact Aa.
- unfold YKh in*;tauto.
- apply Yb3W;exact Sy.
- apply Yb3W;exact St.
- apply Yb3W;exact Sx.
Qed.
End QaA3.

Module QaA4.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.
Import Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qa6e Qa6X QaK.
Local Opaque Yb3f.
Lemma YbPT {F} (target:prog 64) (s u:state 64 F)a b:Yb3e(Seq a b)=false ->
caller_path Yb3e target u(Seq a b)s ->
exists t,evaluate(a,s)=(None,t) /\ caller_path Yb3e target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End QaA4.

Module QtD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Open Scope N_scope.
Import Ast.
Import Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c.
Import alignment.
Import Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e Qa6g Qa6U QB7 Qav QSH.
Import Parameters SourceSemantics.

Import alignment.
Import Qit QaA4 Qa6V Qvk QaK.
Lemma YLF hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as(i&E&B).
change(i<3888119741)in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8)18446744073709551616)by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma YbPU {F} (s t:state 64 F)hp a b c d:
mapped s ->Ya s(strlit "r0")hp ->evaluate(Yb32 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold Yb32 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
change(eval s(Yb30 0))with(FLOOKUP(locals s)(strlit "r0"))in Run;rewrite Ptr in Run.
change(eval s(Yb31 a b c d))with(Some(quad(n2w a)(n2w b)(n2w c)(n2w d)))in Run.
cbn[ValWord]in Run;destruct(mem_stores hp _ _ _)as[m|]eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp[panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m)in Stores.
cbn[mem_stores]in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _)as[Dom|Miss];[rewrite<-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem YbPV {F} (s u:state 64 F)hp:
mapped s ->Ya s(strlit "r0")hp ->
caller_path Yb3e Yb3f u Yb2x s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(YbPT _ _ _ Yb35 _ eq_refl P)as(st&Clear&Path).
destruct(YbPT _ _ _(Yb32 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255)_ eq_refl Path)as(mid&Store&_).
apply(YbPU st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255(YQ _ _ _ _ Clear M));[|exact Store].
unfold Ya;rewrite(Ybk(strlit "r0")Yb35 eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End QtD.

Module QbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QT QU Qap QaG QaK Qow Qaw QaD QQ QaP QZ.
Open Scope N_scope.
Definition YbPW key off(p:prog 64):=match p with
|Store a(Const _)=>bool_decide(Yyi key a=Some off)|_=>false end.
Fixpoint constructor_writes key off(p:prog 64):=match p with
|Seq a b=>YaMb a&& (YbPW key off a|| (framed key a&&constructor_writes key off b))
|DecCall name _ _ _ b=>negb(bool_decide(name=key)) &&constructor_writes key off b
|_=>false end.
Local Opaque evaluate.
Lemma YbPX {F} key off p:constructor_writes key off p=true ->
forall(s t:state 64 F)base ret,mapped s ->Ya s key base ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn[constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A&H).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:Left.
{ injection Run as -> ->;exfalso;exact(Ymh _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite<-(proj2 M).
exact(proj1(YbH st u e(Const w)_ w(Yae5 _ _ _ _ _ Hit B)eq_refl Left)).
+apply andb_true_iff in Next as(Fr&Next);apply(IHp2 Next u t base ret(YQ _ _ _ _ Left M));[|exact Run].
unfold Ya;rewrite(Ybk _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff&H);apply Bool.negb_true_iff in Diff .
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&_&_&Call&Tail&_).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret(YQ _ _ _ _ Call M));[|exact Tail]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes(strlit "e")40 YaMc=true/\
constructor_writes(strlit "e")216 YaMc=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.

Import Parameters.
Import Qit QtD Qap QY.
Definition YdS(ev:word 64):=w2n ev+280<=dimword 64/\
forall i,40<=i<=216 ->i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma YkJ ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->YdS ev.
Proof.
intros First Last;destruct(YB5 _ First)as(Low&_);destruct(YB5 _ Last)as(_&High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(YB5 _ First)as(L&H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase)with 2701131776 in L;change(heapEnd)with 33806089704 in H.
change(dimword 64)with 18446744073709551616 in*;change(40 mod 18446744073709551616)with 40 in L,H.
pose proof(w2n_lt ev)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40)with((w2n ev+40-18446744073709551616)+1*18446744073709551616)in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;lia).
pose proof(YLF _ First)as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0)in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40)in Low;change(w2n ev+216+8<=33806089704)in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(ev+n2w i)%w)at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End QbZ.

Module Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QQ QbK Qdo Qim Qav QbJ Qa5s Qap QU.
Open Scope N_scope.
Definition Yd7 cap(gs:fmap mlstring(panSem.v 64)):=exists fp sp,
FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=cap.
Lemma YbPY cap gs key v:YaD5 Global key=true ->
Yd7 cap gs ->Yd7 cap(gs|+ (key,v)).
Proof.
intros H(fp&sp&Fp&Sp&Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Definition YbPZ f:=bool_decide(f=strlit "scratch_alloc" \/f=strlit "frame_mem_alloc").
Lemma YbPa {F} cap:@Yso(Yd7 cap)F YbPZ.
Proof.
intros f H vs p ls sh L s t v Map(fp&sp&Fp&Sp&Ord)Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yd1 _ _ _ _ _ _ _ _ YzF L)as(n&_&Arg& ->).
destruct(YyT n(set_locals ls s)t v(proj1 Map)Arg Run)as(old&low&S&Fp' &Low&Room&_&_&G).
cbn[globals set_locals]in S;cbn[globals set_locals]in Fp'.
rewrite Sp in S;injection S as<-;rewrite Fp in Fp';injection Fp' as<-;specialize(Room(proj1 Ord)).
exists fp,(Yp4 n sp);rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
destruct(YavQ(set_locals ls s)t v(proj1 Map)Run)as(old&q&_&_&_&G&high&S&Low).
cbn[globals set_locals]in S;rewrite Sp in S;injection S as<-.
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
Qed.
Definition YbPb:=List.fold_left Yqa
[strlit "memzero";strlit "compute_jumpdests";strlit "lst_new_scratch";strlit "htab_new_scratch";strlit "htab_count"]YbPZ.
Lemma YbPc {F} cap:@Yso(Yd7 cap)F YbPb.
Proof. exact(Yoz _ _(YCx _(YbPY cap)(F:=F))_ _(YbPa cap)). Qed.
Example constructor_order_checked:arena_check YbPb YaMc=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbPd {F} cap:@Y6T(Yd7 cap)F YaMc.
Proof. exact(YpB _(YbPY cap)_(YbPc cap)_ constructor_order_checked). Qed.
Import Qaw QaD QbZ.
Theorem YbPe {F} (s t:state 64 F)ret:mapped s ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\Yd7(w2n child) (globals t) /\ YdS child.
Proof.
intros Map Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&m&u&last&_&_&Mark&Next& ->).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Mark Map).
destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs' &pc' &ls' &rt' &m' &v&last' &_&_&Mark' &Next' & ->).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Mark' Mu).
destruct(Ya8 _ _ _ _ _ _ _ _ Next')as(args&b&locals' &sh&child&z&last'' &Args&Look&Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YzF in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(YQ _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(YyT(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p&low&_&Fl&Above&_& -> &_&G).
set(child:=Yp4(n2w 280)p)in*.
assert(Order:Yd7(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists child;split.
- eapply(YYc _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(YbPd(w2n child)en last'' _ Mz Order Rest Logic.I)|apply YkJ].
+exact(YbPX _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+exact(YbPX _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest).
Qed.
End Qda.

Module Qmp.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF.
Theorem YbPf {F} (s t:state 64 F)parent kind msg ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdS child.
Proof.
intros Map Ev Cont K Msg E.
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YbPe entry u val Map New)as(child& -> &Arena&Cells).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawi v z child parent kind msg ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
destruct Position as(ptr&Cur&Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|exact(conj Gap Cells)]]].
Qed.
Theorem YbPg {F} (s t:state 64 F)parent kind msg ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Proof. intros M E R K Msg Run;destruct(YbPf s t parent kind msg ret M E R K Msg Run)as(child&rec&Ret&Ev&Cur&Gap&_);exists child,rec;auto. Qed.
End Qmp.

Module QMH.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab.
Lemma YbPh {F}(s t:state 64 F)ev rec:Yy t=Yy s ->Ypx s ev rec ->Ypx t ev rec.
Proof. intros Eq R;apply YbMo;apply(YyR s t ev rec YT2 Eq),YbMo,R. Qed.
End QMH.

Module QaA5.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Theorem YbPi {F}(s t:state 64 F)ev rec cap amount r:
mapped s ->root_credit s ev rec cap ->Yjf ev rec[] ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(r,t) ->Yaf r ->root_credit t ev rec cap.
Proof.
intros M(Ch&Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YbNA s t ev rec[]amount ret M Ch Geo A Run)as(Ct&_);split;[exact Ct|].
destruct(Yj s ev 64)as[before]eqn:B;pose proof(proj1 Ch)as Ev.
destruct(Y2w s t ev before amount ret Ev A(YeI s ev 64 before Ev(Ycf s ev 64 M(proj1 Geo)ltac:(lia)eq_refl)B)Run)as(after&Cell&Debit).
destruct(YJV s t ev ret Ev Run)as(_&Keep);pose proof(proj1(Yayc _ _ _ Geo))as Room.
unfold spendable,Ybi,Yj in*;rewrite Cell,Keep by(intro E;apply(f_equal w2n)in E;rewrite !YvQ in E by lia;lia);rewrite B in Gas;lia.
- exact(YyR s t _ _ _(YbNC _ _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Lemma YbPj {F}(s:state 64 F)f xs p ls rt:
code s=Yi ->(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
QJ.entry_call s f xs p ls rt ->
exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs&Args&L&Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_charge_gas)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:K in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in K as(_&K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:_=shape_of ?arg|- _=>destruct(Ye9 arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.
Theorem YbPk {F} root(start:state 64 F)site args ev rec cap:
mapped start ->Yjf ev rec[] ->
YcE root start(fun s=>root_credit s ev rec cap)site(strlit "charge_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Body End.
assert(Ms:mapped s)by(split;[exact(YP _ _(proj1 M)_ _ At)|rewrite(YbD _ _ _ _ At);exact(proj2 M)]).
destruct(YbPj s _ args p ls rt(proj1 Ms) (or_introl eq_refl)Enter)as(w&A).
destruct Enter as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
exact(YbPi(set_locals ls(dec_clock s))t ev rec cap w r Ms(YyR s(set_locals ls(dec_clock s))ev rec cap eq_refl Credit)Geo A Body End).
Qed.
End QaA5.

Module QaA6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QaD QY QdU Qap QxI Qam QxO Qgu Qag QbI.
Import list.
Import QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QCI QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag Qac QaD.

Import QaU Qce Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY.
Import lemmas.
Import QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.
Import Qd3 Qwj QF9 QFR.
Theorem YbPl {F}(s t:state 64 F)ev rec tail offsets:
YaK s ev rec tail ->Yjf ev rec tail ->globals t=globals s ->
(forall i,List.In i offsets ->i<280/\i<>104) ->
(forall addr,(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
spendable t ev<=spendable s ev ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch)Geo Gl R Writes Bound;destruct(Yayc _ _ _ Geo)as(Room&Head&Older).
assert(Keep:forall a,YaxR ev a ->memory t a=memory s a).
{ intros a H;apply Writes;intros i I;apply YTL;try assumption;exact(proj1(R i I)). }
assert(Flag:Ybi t ev 104=Ybi s ev 104).
{ unfold Ybi,Yj;rewrite Writes;[reflexivity|intros i I Eq;destruct(R i I)as(L&N);apply(f_equal w2n)in Eq;rewrite !YvQ in Eq by lia;lia]. }
assert(Bits:Yhd t ev rec=Yhd s ev rec).
{ unfold Yhd;rewrite Flag;unfold Ybi,Yj;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split;[split;[rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|]]|].
- apply(Yaxa s t ev rec _(YaxR ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YGA t(ev,rec)+Ygz t tail<=YGA s(ev,rec)+Ygz s tail).
rewrite(Y6o s t tail _ Older Keep);unfold YGA;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End QaA6.

Module QaA7.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QaA5 Q2t Qa9d Q3O QFR QaA6 QmG Qap QaK QaG Qii.
Theorem YbPm {F}(s t:state 64 F)ev rec cap amount r:
mapped s ->root_credit s ev rec cap ->Yjf ev rec[] ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_state_gas,s)=(r,t) ->Yaf r ->root_credit t ev rec cap.
Proof.
intros M(Ch&Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YbNz s t ev rec[]amount ret M Ch Geo A Run)as(Ct&_);split;[exact Ct|].
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 72)as[bank]eqn:B;destruct(Yj s ev 192)as[spill]eqn:S.
exact(N.le_trans _ _ _(YbNw s t ev reg bank spill amount ret(proj1 M) (proj1 Ch)A(YaMg s ev M(proj1 Geo)) (conj R(conj B S))Run)Gas).
- change(tag=strlit "EvmErr")in End;subst tag;exact(YyR s t _ _ _(YbO8 _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Theorem YbPn {F} root(start:state 64 F)site args ev rec cap:
mapped start ->Yjf ev rec[] ->
YcE root start(fun s=>root_credit s ev rec cap)site(strlit "charge_state_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Run End.
assert(Ms:mapped s)by(split;[exact(YP _ _(proj1 M)_ _ At)|rewrite(YbD _ _ _ _ At);exact(proj2 M)]).
destruct(YbPj s _ args p ls rt(proj1 Ms) (or_intror eq_refl)Enter)as(w&A).
destruct Enter as(vs&_&L&_);pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms) (gas_fee_lookup true)L)as ->.
set(en:=set_locals ls(dec_clock s))in*;exact(YbPm en t ev rec cap w r Ms(YyR s en _ _ _ eq_refl Credit)Geo A Run End).
Qed.
Definition YbPo:=panLang.Store(Yfn(strlit "ev")192)(panLang.Const(n2w 0)).
Lemma YbPp {F} root(start:state 64 F)ev rec cap:Yjf ev rec[] ->
YdW root start(fun s=>root_credit s ev rec cap)YbPo.
Proof.
intros Geo s r t At(Ch&Gas)Run Flow.
assert(N:r=None).
{ destruct r as[[| | | |v|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(Ymh YbPo eq_refl _ _ _ Run)|exact(YbNB _ _ _ _ _ _ Run)]. }
subst r;destruct(Ybj _ _ _ _ Run)as(_&G).
destruct(YbH _ _ _ _ _ _(Ydx s _ ev 192(proj1 Ch)) (eq_refl:eval s(panLang.Const(n2w 0))=_)Run)as(_&Zero&Keep).
pose proof(proj1(Yayc _ _ _ Geo))as Room.
assert(Other:memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w)by(apply Keep;intro E;apply(f_equal w2n)in E;rewrite !YvQ in E by lia;lia).
assert(S:spendable t ev<=spendable s ev)by(unfold spendable,Ybi,Yj;rewrite Other,Zero;cbn;lia).
split;[|lia];apply(proj1(YbPl s t ev rec[] [192]Ch Geo G ltac:(intros i[<-|[]];split;lia)ltac:(intros a Away;apply Keep;apply Away;left;reflexivity)S)).
Qed.
End QaA7.

Module QAv.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbw QDT Qag QJ Qaf Qao QN QT QdP Qds Qip.
Fixpoint invariant_sites(leaf:prog 64->bool)(p:prog 64):list(prog 64):=
if leaf p then[p]else match p with
|Seq a b|If _ a b=>invariant_sites leaf a++invariant_sites leaf b
|Dec _ _ _ b|While _ b=>invariant_sites leaf b
|DecCall _ _ _ _ b=>p::invariant_sites leaf b
|Call _ _ _=>[p]
|_=>[]end.
Theorem YbPq {F} root(start:state 64 F) (P:state 64 F->Prop)
(same:forall s t,Yy t=Yy s ->P s ->P t)leaf callee p:
YeR leaf callee p=true ->
(forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->YdW root start P q) ->
(forall q f args,List.In q(invariant_sites leaf p) ->callee f=true ->YN q f args ->YcE root start P q f args) ->
YdW root start P p.
Proof.
induction p;cbn[YeR invariant_sites];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ L _;exact(L q(or_introl eq_refl)H)|]end;try discriminate.
- intros Q L C;apply YbMd;[exact same|auto].
- rewrite andb_true_iff;intros(A&B)L C;apply YbMb;[apply IHp1|apply IHp2];try assumption;
intros;eapply L||eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(A&B)L C;apply YbMc;[apply IHp1|apply IHp2];try assumption;
intros;eapply L||eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(K&Q)L C;apply YbMi;[exact same|exact K|auto].
- destruct o as[[dst[h|]]|];try discriminate;rewrite andb_true_iff;intros(D&K)L C.
apply YbMf;[exact same|exact D|apply C;[left;reflexivity|exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q)L C;apply YbMe;[exact same|apply C;[left;reflexivity|exact K|split;reflexivity]|].
apply IHp;[exact Q|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End QAv.

Module QgI.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QdP Qax Qah Qce Qbu Qag QcD QAv Qbg.
Definition YbPr f:=bool_decide(f=strlit "charge_gas").
Definition YbPs:=excludes_site(fun _=>false)(fun f=>negb(YbPr f)).
Definition YbPt(p:prog 64):=YbPs p&&Ypk p&&
keeps_key(strlit "ev")YmA p&&keeps_key(strlit "cur_cont")YmA p.
Definition YbPu:=YeR YbPt YmA.
Definition YbPv f:=match FLOOKUP Yi f with
|Some(_,(p,_))=>YbPu p|None=>false end.
Definition Yg8:=Yh guestFn_run_precompile.
Definition Ylh:=arithmetic_read_only no_reads.
Definition YbPw:=YeR Ylh YbPv Yg8.
Example complete_precompile_funding_plan:YbPw=true.
Proof. vm_compute;reflexivity. Qed.
End QgI.

Module Q8L.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QgI QdP QAv Qbg QcD QaA5 Qbq.
Definition YbPx {F}(p:prog 64)(s:state 64 F)ev rec:=
forall a,List.In a(YbOD ev rec) ->YeW p s a.


Lemma YbPy {F} root(start:state 64 F)p ev rec cap:code start=Yi ->
Ylh p=true ->YdW root start(fun s=>root_credit s ev rec cap)p.
Proof.
intros C Q s r t At Fund E _;apply(YyR s t _ _ _);[|exact Fund].
exact(Ydk _(@Yg5 F)p Q s t r(YP _ _ C _ _ At)E).
Qed.






Local Opaque Yi guestAst Yg8 YbPu.


Local Opaque YbPv.
End Q8L.

Module QnP.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QdP Qax Qah Qce Qbu Qag QcD QAv Qbg.
Import words.
Import asm.
Import panLang.
Import Qdk Qak.
Open Scope N_scope.
Definition YbPz(p:prog 64):=match p with panLang.Store(Op Add[Var Global name;Const i])(Const w)=>
bool_decide(name=strlit "ev") &&bool_decide(i=n2w 192) &&bool_decide(w=n2w 0)|_=>false end.
Definition YC6 f:=bool_decide(f=strlit "set_delegation") ||bool_decide(f=strlit "prepare_dispatch").
Definition YbQ0 f:=bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas").
Definition YbQ1 f:=negb(YC6 f||YbQ0 f).
Definition YbQ2 p:=excludes_site YbPz YbQ1 p&&Ypk p&&
keeps_key(strlit "ev")YmA p&&keeps_key(strlit "cur_cont")YmA p.
Definition YbQ3 p:=YbPz p||YbQ2 p.
Definition YbQ4:=YeR YbQ3 YmA.
Definition YbQ5(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))f:=match FLOOKUP tab f with Some(_,(p,_))=>YbQ4 p|None=>false end.
Definition depth_call f:=if YC6 f then YbQ5 Yi f else YmA f.
End QnP.

Module QaA8.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QdU Qay.
Local Opaque evaluate.
Import QbL QaD Qhm Qa6 Qa2P Qa3R QjK Qi0 QQi QZ QaG Qak QaK Qaw Qag QcD QcK Qa3S Qa5r Qa5u QQ Qap.
Import Parameters.
Theorem YbQ6 {F}(s t:state 64 F)pc len r:
mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->
evaluate(YagT,s)=(r,t) ->
(r=None ->w2n len<=w2n pc+33*Yagj s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s)as k eqn:K;revert s K.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->pc t r M P N Run.
change(evaluate(While Yagn YQy,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Yagn)as[[[flag]| | ]|]eqn:G;try solve[injection Run as<- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ injection Run as<- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn[Yagn eval]in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0)eqn:Zero;[injection Run as<- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(YQy,dec_clock s))as[[exit|]u]eqn:Step.
{ pose proof(Yio YQy eq_refl _ _ _ Step)as Fall;destruct exit;try contradiction;injection Run as<- <-;split;discriminate. }
destruct(YavK(dec_clock s)u pc P Step)as(d&Width&Next).
pose proof(YoX(strlit "n")YQy 0 eq_refl(dec_clock s)len N)as Nu;rewrite Step,(proj1 WORD_ADD_0)in Nu.
assert(Lt:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Step)as C;cbn[clock dec_clock set_clock]in C;lia).
destruct(IH _ Lt u eq_refl(pc+d)%w t r(YQ _ _ _ _ Step M)Next Nu Run)as(Done&NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(Yagk(dec_clock s)u M Step)as Drop;change(Yagj(dec_clock s))with(Yagj s)in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le(w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qa5t QaZ Qaw Qdt.
Theorem YbQ7 {F}(s t:state 64 F)len ret:
mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite Yavb in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&u&last&Args&Look&Alloc&Body&End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact(YQ _ _ _ _ Alloc M).
assert(Le:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Yql _ _ _ _ _ _ Body)as(vs2&p&local&sh&val&z&A&L&Clear&Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init&v& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(P:Ya st0(strlit "pc")(n2w 0) /\Ya st0(strlit "n")len)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0)by exact(YQ _ _ _ _ Clear Me).
change(evaluate(Seq YagT YavZ,st0)=(Some(panSem.Return ret),v))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(YagT,st0))as[r mid]eqn:ScanLoop.
destruct(YbQ6 st0 mid(n2w 0)len r M0(proj1 P)(proj2 P)ScanLoop)as(Bound&NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*Yagj st0)in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold Yagj;destruct(eval st0 Yagi)as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary YbQ8 {F}(s t:state 64 F)len ret:
mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(YbQ7 s t len ret M L E)as Bound.
let bound:=eval vm_compute in(33*(heapEnd-sourceBase))in change(w2n len<=bound)in Bound.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaA8.

Module QiT.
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
Import QNk Qll QFo QvU Qa5u Qa5r Qa5t QaA8 QQ Q0P QX0 Qgp Qnu Qk4 Qba.
Lemma YbQ9 {F}(s t:state 64 F)msg len ret:
mapped s ->Ya s(strlit "msg")msg ->Yj s msg 120=panSem.Word len ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybd s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
exact(YbQ8 entry z len rv Map eq_refl Call).
Qed.
Theorem YbQA {F}(s t:state 64 F)msg fp sp len ret:
mapped s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(Yj s msg 40)as[gas]eqn:G;destruct(Yj s msg 48)as[bank]eqn:B.
destruct(YawO s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u&last&e&_&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yj u msg 120=panSem.Word len).
{ unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len. }
exact(YbQ9 u last msg len ret(MapU Map)Mu Lu Run).
Qed.
Theorem YGi {F}(s t:state 64 F)ev msg fp sp len ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
exact(YbQA entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End QiT.

Module QdN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QsP Qag Qaw Qay Qa7 Qc5.
Import extra.
Import option.
Import Qe5 QmW QaL QaN Qe6 Qa7 QJ Qam Qat QaE Qc7 Qbr QD1 Qfu Qaa QQ QaP Qhu Qbv QaZ Qaw Qae Qap Qav QZ.
Import Parameters.
Fixpoint YbQB(key:mlstring) (p:prog 64):bool:=match p with
|panLang.Return(Var Local k)=>bool_decide(k=key)
|Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&YbQB key b
|Seq p q=>framed key p&&YbQB key p&&YbQB key q
|If _ a b=>YbQB key a&&YbQB key b
|_=>all_returns(fun _=>false)p end.
Lemma YbQC {F} key p:YbQB key p=true ->forall(s t:state 64 F)ret out,
Ya s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn[YbQB];intro Q;intros st t ret out Ptr E;
try solve[exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@YL3 F(fun _=>false) (fun _=>False)ltac:(intros expr Impossible;discriminate Impossible)p Q st t ret E)end].
- apply Bool.andb_true_iff in Q as(D&B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&Tail&_);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr.
- apply Bool.andb_true_iff in Q as(A&B);apply Bool.andb_true_iff in A as(K&A).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold Ya;rewrite(Ybk key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as(A&B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as(D&B);apply bool_decide_spec in D.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&x&z&u&_&_&_&Tail&_);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Ptr in E;destruct(_<=?_)in E;[injection E as<- _;reflexivity|discriminate E].
Qed.

Definition Y2o:=match Ybf with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:Ybf=Seq panLang.Skip(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y2o) /\
YbQB(strlit "out")Y2o=true.
Proof. vm_compute;auto. Qed.
Theorem YAJ {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Ybf,s)=(Some(panSem.Return ret),t) ->
exists out,ret=ValWord out/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\
(w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&value&mid&u&Args&Look&Call&Tail&_).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(YdT entry mid(n2w 96)value C N Call)as(out&Heap&Room&Hi& -> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:Ya st(strlit "out")out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
pose proof(YbQC _ _(proj2 wrapper_allocation)_ _ _ out Ptr Tail)as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(Yab out(n2w 96)))in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End QdN.

Module Qfc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QsP Qag Qaw Qay Qa7 Qc5.
Import extra.
Import option.
Import Qe5 QmW QaL QaN Qe6 Qa7 QJ Qam Qat QaE Qc7 Qbr QD1 Qfu Qaa QQ QaP Qhu Qbv QaZ Qaw Qae Qap Qav QZ.
Import Parameters.
Import QdN.
Definition YbQD {F} key(p:prog 64):=forall(s t:state 64 F)r w,Ya s key w ->
evaluate(p,s)=(r,t) ->match r with None=>Ya t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.

Lemma YbQE {F} key tag name h f args:key<>name ->@YbQD F key h ->
@YbQD F key(Call(Some(None,Some(tag,(name,h))))f args).
Proof.
intros D IH s t r w P E;destruct r as[res|];[destruct res;try exact Logic.I|].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
all:destruct(extra.OPT_MMAP _ _);[|discriminate E].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
all:destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(pc,_))as[[out|]z]eqn:B;[destruct out|];try discriminate E.
all:try solve[destruct(negb _)in E;try discriminate E;injection E as<-;exact P].
all:destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
all:lazymatch type of E with evaluate(_,?st)=(?r,_)=>apply(IH st t r w);[|exact E]end;
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
Qed.
Fixpoint checked_return depth key(p:prog 64):bool:=
if YbQB key p&&framed key p then true else
match depth with O=>false|S d=>match p with
|Seq a b|If _ a b=>checked_return d key a&&checked_return d key b
|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q
|Call(Some(None,Some(_,(k,q))))_ _=>bool_decide(key<>k)&&checked_return d key q
|_=>false end end.
Lemma YbQF {F} depth key p:checked_return depth key p=true ->@YbQD F key p.
Proof.
revert p;induction depth as[|d IH];intros p;cbn[checked_return];destruct(YbQB key p&&framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as(A&B);destruct r as[res|];[destruct res;try exact Logic.I;eapply YbQC;eassumption|unfold Ya;rewrite(Ybk _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+intros Q;apply Bool.andb_true_iff in Q as(D&Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as[res|];[destruct res;try exact Logic.I|].
*destruct(returned_decl _ _ _ _ _ _ _ Run)as(newval&u&_&R&_);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
*destruct(YdU _ _ _ _ _ _ Run)as(newval&u&_&R& ->);apply YcJ;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
+intros Q;apply Bool.andb_true_iff in Q as(A&B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection Run as<- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _(IH _ A _ _ None _ P L)Run)].
+intros Q;apply Bool.andb_true_iff in Q as(A&B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[b]| |]|];try solve[injection Run as<- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+destruct o as[[[dst|][[tag[name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as(D&Q);apply YbQE;[apply bool_decide_spec in D;exact D|apply IH,Q].
+intro Q;apply Bool.andb_true_iff in Q as(D&Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as[res|];[destruct res;try exact Logic.I|].
*destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&newval&z&u&_&_&_&R&_);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
*destruct(Yhk _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&newval&z&u&_&_&_&R& ->);apply YcJ;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
Qed.

Definition YbQG:=match Yh guestFn_frame_open with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yax:=match Ych with Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12(strlit "child")YbQG=true/\checked_return 12(strlit "child")Yax=true.
Proof. vm_compute;auto. Qed.
Definition YbQH {F} (s:state 64 F):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp/\w2n fp<=w2n sp/\w2n sp<=scratchEnd.
Lemma YbQI {F} (s t:state 64 F)ret:
code s=Yi ->YbQH s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists frame,ret=ValWord frame/\YH frame.
Proof.
intros C(fp&sp&Fp&Sp&Low&Order&High)E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&_&Bind&_).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&v&mid&u&_&Look&Call&Tail&_).
assert(D:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yai st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YaMf en mid fp sp v C Fp Sp Low Order High Call)as(frame& -> &Record&_).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YbQF 12(strlit "child")YbQG
(proj1 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.

Theorem YbQJ {F} (s t:state 64 F)ret:code s=Yi ->YbQH s ->
evaluate(Ych,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame/\YH frame.
Proof.
intros C Arena E;cbv[Ych Yh guestFn_process_message body]in E;lazymatch type of E with evaluate(Seq ?p _,_) =_=>set(gate:=p)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s))as[[r|]a]eqn:Guard.
{ injection E as -> ->;exfalso;exact(@YL3 F(fun _=>false) (fun _=>False)ltac:(intros expr Bad;discriminate Bad)gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try discriminate Guard end.
destruct(negb _)in Guard.
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip)in Guard;injection Guard as<-.
rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(pv&z&_&B&_).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cv&z' &_&Bind&_).
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&v&mid&u&_&Look&Call&Tail&_).
assert(D:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yai st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YbQI en mid v C Arena Call)as(frame& -> &Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YbQF 12(strlit "child")Yax
(proj2 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.
End Qfc.

Module QlR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QbE.
Definition YbQK:=Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))root_open.
Definition YbQL:=Dec(strlit "parent")One(Var Global(strlit "ev"))YbQK.
Definition YbQM:=Seq panLang.Skip YbQL.
Definition YbQN:=Cmp asm.Lower(Const(n2w 1024))(panLang.Load One(Op asm.Add[loc "msg";Const(n2w 128)])).
Definition YbQO:=If YbQN(Raise(strlit "EvmErr")(Const(n2w 7)))panLang.Skip.
Definition YbQP(p:prog 64):=match p with DecCall _ _ f[_;Const w]_=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition YbQQ(p:prog 64):=match p with Dec _ _ _ b=>YbQP b|_=>false end.
Definition YbQR(p:prog 64):=match p with Dec _ _ _ b=>YbQQ b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>YbQR b|_=>false end.
Example root_parent_chain:
YpH YbQP YbQK/\YpH YbQQ YbQL/\
YpH YbQR YbQM/\YpH guard_header Ych.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque root_open.
Lemma YbQS {F}(s t:state 64 F):evaluate(YbQO,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[YbQO evaluate_body];destruct(eval s YbQN)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End QlR.

Module Qoz.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QbE QgN QI2 QaL Qdk Qat QaE Qaa QlR.
Definition YbQT {F}(s:state 64 F)msg:=Y8 s/\w2n msg+176<=scratchStart/\Ybi s msg 40<=200000000.
Lemma YbQU {F}(s t:state 64 F)msg:Yy t=Yy s ->YbQT s msg ->YbQT t msg.
Proof.
intros Eq((hp&fp&sp&Ptr&Ord) &Range&Gas);unfold Yy in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold YaL;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold Ybi,Yj in*;rewrite Mem;exact Gas]].
Qed.
End Qoz.

Module QaA9.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QgI QdP QAv Qbg QcD QaA5 Qbq Qdk QnP QaA7 Q8L Qds QgN Qoz.
Lemma YbQV p:YbPz p=true ->p=YbPo.
Proof.
intro H;unfold YbPz in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K&I) &W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
















Local Opaque Yi YaY YbQ4.
End QaA9.

Module QPY.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab Qmp QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ.
Definition YbQW:prog 64:=Store(Yfn(strlit "ev")200)(Var Local(strlit "used")).
Definition YbQX:prog 64:=Store(increment(strlit "msg")(n2w 48))(Yba(strlit "ev")72).
Import asm.
Import panLang.
Definition YbQY(p:prog 64):=match p with Store(Op Add[Var Global e;Const i])(Var Local used)=>
bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition YbQZ(p:prog 64):=match p with Store(Op Add[Var Local m;Const i])(panLang.Load One(Op Add[Var Global e;Const j]))=>
bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition YYO p:=Ylh p||(YbQY p||YbPz p||YbQZ p).
Import QaA9.
Lemma YbQa p:(YbQY p||YbPz p||YbQZ p)%bool=true ->
p=YbQW \/p=YbPo \/p=YbQX.
Proof.
intros Q;apply orb_true_iff in Q as[Q|Q].
- apply orb_true_iff in Q as[Q|Q];[left|right;left;exact(YbQV p Q)].
unfold YbQY in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as((A&B) &C);
apply bool_decide_spec in A,B,C;subst;reflexivity.
- right;right;unfold YbQZ in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as(((A&B) &C) &D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition YbQb f:=YC6 f||bool_decide(f=strlit "frame_state_gas_used").
Example direct_prepare_plan:YeR YYO YbQb YaY=true.
Proof. vm_compute;reflexivity. Qed.


Definition YbQc {F}(en:state 64 F)ev rec:=forall s msg,reached YaY en YbQX s ->
Ypx s ev rec ->Ya s(strlit "msg")msg ->(rec+n2w 16)%w<>(msg+n2w 48)%w.
Lemma YJ5 {F} a v(s t:state 64 F)r:evaluate(Store a v,s)=(r,t) ->YaW r ->r=None.
Proof. intros Run Flow;destruct r as[[| | | |x|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(Ymh(Store a v)eq_refl _ _ _ Run)|exact(YbNB _ _ _ _ _ _ Run)]. Qed.
Lemma YbQd {F} off value(s t:state 64 F)ev rec:mapped s ->Ypx s ev rec ->
w2n rec+104<=w2n ev ->YdS ev ->off<=216 ->
evaluate(Store(Yfn(strlit "ev")off)value,s)=(None,t) ->Ypx t ev rec.
Proof.
intros M(E&R&Tag)Gap(Room&Cells)Small Run;destruct(Ybj _ _ _ _ Run)as(_&G).
unfold Ypx;rewrite G;split;[exact E|split;[exact R|unfold Yj]].
assert(L:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by lia;lia).
rewrite(YrW s t _ _ _(w2n ev)M(Ydx s _ ev off E)L Run);[exact Tag|rewrite Yq by lia;lia].
Qed.
Lemma YbQe {F}(en s t:state 64 F)ev rec:mapped s ->Ypx s ev rec ->YdS ev ->
YbQc en ev rec ->reached YaY en YbQX s ->evaluate(YbQX,s)=(None,t) ->Ypx t ev rec.
Proof.
intros M Root(_&Cells)Layout At Run;destruct Root as(E&R&Tag).
destruct(Yj s ev 72)as[w]eqn:V.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(YeI s ev 72 w E D V)as Read.
assert(Arg:exists msg,Ya s(strlit "msg")msg).
{ pose proof Run as A;unfold YbQX in A;rewrite evaluate_eqn in A;cbn[evaluate_body increment eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "msg"))as[[[m]| |]|]eqn:L;try discriminate A;exists m;exact L. }
destruct Arg as(msg&Msg);destruct(Ybj _ _ _ _ Run)as(_&G).
destruct(YbH s t _ _ _ _(Ybd s _ msg(n2w 48)Msg)Read Run)as(_&_&Keep).
unfold Ypx;rewrite G;split;[exact E|split;[exact R|unfold Yj;rewrite Keep;[exact Tag|exact(Layout s msg At(conj E(conj R Tag))Msg)]]].
Qed.
End QPY.

Module QaY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QbE.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend(d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with
|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a
|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint YNH(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with
|[]=>mark p|d::rest=>match descend d p with Some q=>YNH rest mark q|None=>false end end.
Fixpoint unique_route(ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with
|[]=>p=goal/\mark goal=true
|d::rest=>match descend d p with Some q=>YpH(YNH rest mark)p/\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with
|[]=>p=q/\ entry=last
|d::rest=>exists b u,descend d p=Some b/\child_run p entry b u/\follows_route rest b u q last end.
Lemma YbQf ds mark p goal:unique_route ds mark p goal ->YNH ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn[unique_route YNH]in*;[destruct H as[->M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem YeF {F} ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->code start=Yi ->reached QG.entry_call start goal last ->
exists entry,reached QG.entry_call start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail).
destruct(IH b Tail C R)as(u&At&Steps).
destruct(Yki _ _ _ _ _ Parents C At(YbQf _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End QaY.

Module Qbx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QbE QaY QaP.
Fixpoint slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a&&slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b
|_,_=>false end.
Lemma Yl4 {F} rest mark key sh f args b target(s u:state 64 F):
unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=Yi ->
child_run(DecCall key sh f args b)s b u ->
exists body ls rt val z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var key val(set_locals(locals s)z).
Proof.
intros(((Decl&_) &_) &Tail)C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yb2W(YNH rest mark)Ymj Decl _ _ _ _ _ _ C E(YbQf _ _ _ _ Tail))as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma Yfb {F} p(s:state 64 F)b u:code s=Yi ->child_run p s b u ->code u=Yi.
Proof. intros C Edge;exact(YP p s C _ _(reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque Yi guestAst evaluate.
Lemma Y1X(key name:mlstring) (v0:panSem.v 64)tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab|+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem Yl6 {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(Yfb _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;apply andb_true_iff in Frame as(Safe&Next);
rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(Ybk _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y1X;exact Safe.
+destruct(Yl4 _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y1X;exact Safe.
Qed.
End Qbx.

Module QaAA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx.
Section LocalReach.
Variable key:mlstring.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint scoped_slot(p:prog 64):bool:=match p with
|Seq a b=>framed key a&&scoped_slot a&&scoped_slot b
|If _ a b=>scoped_slot a&&scoped_slot b
|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_slot b
|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k)) &&scoped_slot b
|Store _ _=>true
|_=>excludes_site mark allow p end.
Local Opaque Yi evaluate.
Theorem YbQg {F} p:scoped_slot p=true ->forall(s t:state 64 F)q,
code s=Yi ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Check At);congruence];
destruct(Ya2 _ _ _ _ At)as[(_& ->)|(a&u&Step&More)];try reflexivity;
pose proof(Yfb _ _ _ _ C Step)as Cu;cbn[scoped_slot]in Check;
repeat rewrite andb_true_iff in Check.
- destruct Check as(D&Ok);inversion Step;subst.
rewrite(IHp Ok _ _ _ Cu More Q);apply Y1X,D.
- inversion Step.
- destruct Check as((Fr&L) &R);inversion Step;subst.
+exact(IHp1 L _ _ _ Cu More Q).
+rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybk;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Allowed&D) &Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yeq mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _ Cu Safe More);congruence.
+rewrite(IHp Ok _ _ _ Cu More Q);apply Y1X,D.
Qed.
End LocalReach.
End QaAA.

Module QjD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qax Qdk.
Open Scope N_scope.

Definition YbQh(p:prog 64):bool:=
match p with
|Raise tag e=>bool_decide(tag=strlit "EvmErr") &&
match e with Const w=>bool_decide(w=n2w 1)|_=>true end
|_=>false end.

Fixpoint source_callees(p:prog 64):list funname:=
match p with Seq a b|If _ a b=>source_callees a++source_callees b
|While _ b|Dec _ _ _ b=>source_callees b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::source_callees b
|Call _ f _=>[f]|_=>[]end.
Definition YbQi names:=
let kept f:=existsb(fun g=>bool_decide(f=g))names in
let calls:=flat_map(fun d=>if kept(fst d)then source_callees(fst(snd(snd d)))else[])(functions guestAst)in
filter(fun f=>kept f||existsb(fun g=>bool_decide(f=g))calls)(map fst(functions guestAst)).
Fixpoint grow_preparation k names:=match k with O=>names|S n=>grow_preparation n(YbQi names)end.
Definition YbQj:=Eval vm_compute in grow_preparation 30[strlit "depth0_prepare"].
Definition YbQk(f:funname):=existsb(fun g=>bool_decide(f=g))YbQj.
Example closed_preparation_members:forallb(YaG YbQh YbQk)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example preparation_revert_source_check:excludes_site YbQh YbQk YaY=true.
Proof. vm_compute;reflexivity. Qed.
End QjD.

Module QaAB.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 QQ Qnu QFo QQt Qk4 Qdt Qda Qgp QbF QbK QbJ QV7 Qa5s QnG.
Lemma YbQl {F}:@YN3 F YbPZ.
Proof.
intros f H vs pc ls sh L s t ret M A Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yd1 _ _ _ _ _ _ _ _ YzF L)as(n&_&Arg& ->).
exact(YaBk(set_locals ls s)t n ret A(proj1 M)Arg Run).
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
exact(YazG(set_locals ls s)t ret(proj1 M)A Run).
Qed.
Definition YbQm:=List.fold_left Yqa[strlit "scratch_mark";strlit "frame_mem_mark"]YbPb.
Lemma YbQn {F}:@YN3 F YbQm.
Proof. apply YaDA;apply YaDA;apply YbQl. Qed.
Example frame_new_arenas_checked:arena_check YbQm(Yh guestFn_frame_new)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbQo {F}:@YaD3 F(Yh guestFn_frame_new).
Proof. exact(YvZ _ YbQn _ frame_new_arenas_checked). Qed.
Theorem YbQp {F} (s t:state 64 F)child parent kind msg ret:
code s=Yi ->Y8 s ->child_arena s child ->Yqb s ->
Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(YaMh,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ scratchStart<=w2n rec.
Proof.
intros C(hp&f&high& (_&Fb&Sb) &_&_&Floor&_) (fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=Yp4(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y4L v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(Yawh entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
exists rec;split;[exact Cur|];rewrite Fp in Fb;injection Fb as<-;exact(N.le_trans _ _ _ Floor Above).
Qed.
End QaAB.

Module QaAC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qag QcD Qrg QlH Qow QU Qhm QbK.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qtw.
Fixpoint template_ceiling(limits:mlstring->option N) (p:template):option N:=
match p with
|literal n=>Some n|local k=>limits k
|plus l r=>match template_ceiling limits l,template_ceiling limits r with
|Some a,Some b=>Some(a+b)|_,_=>None end
|product l r=>match template_ceiling limits l,template_ceiling limits r with
|Some a,Some b=>Some(a*b)|_,_=>None end
|lower _ _=>None end.
Definition YbQq {F} (s:state 64 F)limits:=forall k n w,
limits k=Some n ->Ya s k w ->w2n w<=n.
Lemma YbQr {F} (s:state 64 F)limits:
YbQq s limits ->forall pat n w,template_ceiling limits pat=Some n ->
eval s(expression pat)=Some(ValWord w) ->w2n w<=n.
Proof.
intros Holds pat;induction pat;intros bound w C E;cbn[template_ceiling]in C;try discriminate.
- injection C as<-;injection E as<-;rewrite w2n_n2w;apply N.Div0.mod_le.
- exact(Holds _ _ _ C E).
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];
destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as<-.
change(eval s(Op Add[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X,
(eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord w))in E;injection E as<-.
rewrite(proj1 WORD_ADD_0);change(w2n(n2w(w2n x+w2n y):word 64)<=a+b).
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];
destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as<-.
change(eval s(Panop Mul[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X,
(eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x*y)%w)=Some(ValWord w))in E;injection E as<-.
change(w2n(n2w(w2n x*w2n y):word 64)<=a*b);rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.mul_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
Qed.

Definition YbQs(k:mlstring):option(bool*N):=
if decide(k=strlit "q")then Some(true,216)else if decide(k=strlit "r")then Some(true,352)
else if decide(k=strlit "vn")then Some(true,144)else if decide(k=strlit "un")then Some(true,0)
else if decide(k=strlit "n")then Some(false,8)
else if existsb(fun x=>bool_decide(k=strlit x)) ["i";"j";"m"]then Some(false,16)else None.
Definition YbQt(ws:N) (v:bool*N):=if fst v then ws+snd v else snd v.
Definition YbQu ws k:=option_map(YbQt ws)(YbQs k).
Fixpoint relative_ceiling(p:template):option(bool*N):=match p with
|literal n=>Some(false,n)|local k=>YbQs k
|plus l r=>match relative_ceiling l,relative_ceiling r with
|Some(false,x),Some(b,y)|Some(b,x),Some(false,y)=>Some(b,x+y)|_,_=>None end
|product l r=>match relative_ceiling l,relative_ceiling r with
|Some(false,x),Some(false,y)=>Some(false,x*y)|_,_=>None end
|lower _ _=>None end.
Lemma YbQv p b n ws:relative_ceiling p=Some(b,n) ->
template_ceiling(YbQu ws)p=Some(YbQt ws(b,n)).
Proof.
revert b n;induction p;intros flag cap H;cbn[relative_ceiling]in H;try discriminate.
- injection H as<- <-;reflexivity.
- cbn[template_ceiling];unfold YbQu;rewrite H;reflexivity.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;
destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;
injection H as<- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);
cbn[YbQt fst snd];f_equal;lia.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;
destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;
injection H as<- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);reflexivity.
Qed.
Definition YbQw pat:=match relative_ceiling pat with
|Some(true,n)=>n+8<=?640|_=>false end.
Example division_addresses_fit:forallb YbQw YaeH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbQx {F} (s:state 64 F)ws pat dst:
YbQq s(YbQu ws) ->List.In pat YaeH ->
eval s(expression pat)=Some(ValWord dst) ->w2n dst+8<=ws+640.
Proof.
intros Bounds Member Addr;pose proof division_addresses_fit as Checked.
apply forallb_forall with(x:=pat)in Checked;[|exact Member].
unfold YbQw in Checked;destruct(relative_ceiling pat)as[[[]n]|]eqn:Cap;try discriminate.
apply N.leb_le in Checked.
pose proof(YbQr s _ Bounds pat _ dst(YbQv _ _ _ ws Cap)Addr)as Hi.
cbn[YbQt fst snd]in Hi;lia.
Qed.
End QaAC.

Module QaAD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qag QcD Qrg QlH Qow QU Qhm QbK.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qtw.
Import panProps.
Import Qpr QaP QbD QaAC QQ.
Definition YbQy:=fmap mlstring shape.
Definition YbQz {F} (G:YbQy) (s:state 64 F):=forall k sh,
FLOOKUP G k=Some sh ->YIQ s k=Some sh.
Lemma YbR0 {F} G(s u:state 64 F)k v sh:YbQz G s ->shape_of v=sh ->
YbQz(G|+ (k,sh))(set_var k v(set_locals(locals s)u)).
Proof.
intros Env Shape x h;unfold YIQ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[intros[= <-];cbn;congruence|apply Env].
Qed.
Lemma lexical_after {F} G p(s t:state 64 F)r:YbQz G s ->shape_checked p=true ->
evaluate(p,s)=(r,t) ->resumes r ->YbQz G t.
Proof. intros Env Q E Ok k sh B;rewrite(YbFQ k p Q _ _ _ E Ok);apply Env,B. Qed.

Definition YbR1(G:YbQy) (e:exp 64):bool:=
if Yae6 e then true else match e with
|Var Local k=>match FLOOKUP G k with Some One=>true|_=>false end
|RField i(Var Local k)=>match FLOOKUP G k with Some(Comb[One;One])=>i<?2|_=>false end
|_=>false end.
Lemma YbR2 {F} G e(s:state 64 F)v:YbQz G s ->YbR1 G e=true ->
eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YbR1;destruct(Yae6 e)eqn:Pure;[intros _;apply Yae7,Pure|].
destruct e;try discriminate.
- destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YIQ in Env;change(FLOOKUP(locals s)m=Some v)in E;rewrite E in Env;injection Env as S;apply Ye9,S.
- destruct e;try discriminate;destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate.
destruct sh as[|xs| ];try discriminate;destruct xs as[|x xs];try discriminate;destruct x;try discriminate;destruct xs as[|y xs];try discriminate;destruct y;try discriminate;destruct xs;try discriminate.
intros Small E;apply N.ltb_lt in Small;specialize(Env _ _ K);unfold YIQ in Env.
destruct(FLOOKUP(locals s)m)as[v0|]eqn:V;[|discriminate];injection Env as Shape.
destruct(YH2 _ Shape)as(a&b& ->).
cbn[eval]in E;rewrite V in E;assert(n=0 \/n=1)by lia;destruct H as[->| ->];injection E as<-;eauto.
Qed.

Fixpoint typed_writes(G:YbQy) (p:prog 64):bool:=
if arithmetic_body(arithmetic_function 4)p then true else match p with
|Store a e=>YbR1 G e&&YaeI a e
|Seq a b=>shape_checked a&&typed_writes G a&&typed_writes G b
|If _ a b=>typed_writes G a&&typed_writes G b
|While _ b=>shape_checked b&&typed_writes G b
|Dec k sh _ b=>typed_writes(G|+ (k,sh))b
|DecCall k sh f _ b=>arithmetic_function 4 f&&typed_writes(G|+ (k,sh))b
|_=>false end.
Example division_stores_typed:typed_writes FEMPTY(Yh guestFn_divmnu)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yh evaluate Yi arithmetic_function arithmetic_body.
Section Soundness.
Context {F:Type} (root:prog 64) (start:state 64 F) (cell:word 64).
Definition YbR3 G p:=forall s t r,reached root start p s ->YbQz G s ->
evaluate(p,s)=(r,t) ->memory t cell=memory s cell.
Lemma YbR4 G test body:shape_checked body=true ->YbR3 G body ->YbR3 G(While test body).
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
all:refine(eq_trans(IH(clock mid)ltac:(lia)mid eq_refl t r _(lexical_after G body(dec_clock s)mid _ Env Fr H Logic.I)E)Mem);
eapply reached_child;[exact Site|eapply while_next_run;eassumption||auto].
Qed.
Hypothesis Code:code start=Yi.
Hypothesis Region:forall pat e s dst,List.In pat YaeH ->
reached root start(Store(expression pat)e)s ->eval s(expression pat)=Some(ValWord dst) ->cell<>dst.

Lemma YbR5 p:forall G,typed_writes G p=true ->YbR3 G p.
Proof.
induction p;intros G Q.
all:cbn[typed_writes]in Q.
all:
match type of Q with context[if arithmetic_body _ ?cmd then _ else _] =>
destruct(arithmetic_body(arithmetic_function 4)cmd)eqn:Pure;
[intros st t r Site Env E;exact(f_equal(fun x=>fst x cell)(YSG _(@Yta F 4)_ Pure _ _ _(YP _ _ Code _ _ Site)E))|]end.
all:try lazymatch type of Q with false=true=>discriminate Q end.
all:try match goal with|- YbR3 _(While _ _) =>apply andb_true_iff in Q as(Fr&Ok);apply YbR4;[exact Fr|apply IHp,Ok]end.
all:intros st t r Site Env E;pose proof(YP _ _ Code _ _ Site)as C;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
exact(IHp _ Q _ _ _(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ V S)) (YbR0 G st st _ _ _ Env(eq_sym S))B).
- apply andb_true_iff in Q as(Scalar&Addr);apply existsb_exists in Addr as(pat&Member&Match);apply YaeB in Match;subst e.
destruct(eval st(expression pat))as[[[dst]| | ]|]eqn:A;try solve[injection E as<- <-;reflexivity].
destruct(eval st e0)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(YbR2 _ _ _ _ Env Scalar V)as(w& ->).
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
pose proof(f_equal(fun x=>fst x cell)(Yta 4 _ A _ _ _ _ L(set_locals ls(dec_clock st))u o C H))as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
destruct(_&&_)%bool eqn:Shapes;[|injection E as<- <-;exact Mem].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:U;injection E as<- <-.
exact(eq_trans(IHp _ B _ _ _(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry H S T)) (YbR0 G st u _ _ _ Env S)U)Mem).
Qed.
End Soundness.
Theorem YbR6 {F} (s t:state 64 F)ws cell r:
code s=Yi ->ws+640<=w2n cell ->
(forall pat e u dst,List.In pat YaeH ->
reached(Yh guestFn_divmnu)s(Store(expression pat)e)u ->
eval u(expression pat)=Some(ValWord dst) ->YbQq u(YbQu ws)) ->
evaluate(Yh guestFn_divmnu,s)=(r,t) ->memory t cell=memory s cell.
Proof.
intros C Bound Loc Run.
eapply(YbR5 _ _ _ C _ _ _ division_stores_typed _ _ _(reached_root _ s)_ Run).
Unshelve.
- intros pat e u dst In R A;pose proof(YbQx _ _ _ _(Loc _ _ _ _ In R A)In A);intro Eq;subst;lia.
- intros key sh;rewrite FLOOKUP_EMPTY;discriminate.
Qed.
End QaAD.

Module QUx.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qpr QU QbD.
Open Scope N_scope.
Import QaAD.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint scalar_store_scope(known:YbQy)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a&&scalar_store_scope known a&&scalar_store_scope known b
|If _ a b=>scalar_store_scope known a&&scalar_store_scope known b
|Dec k sh _ b=>scalar_store_scope(known|+ (k,sh))b
|DecCall k sh f _ b=>allow f&&scalar_store_scope(known|+ (k,sh))b
|Store a e=>negb(mark p) ||YbR1 known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YKg {F} p:forall known,scalar_store_scope known p=true ->forall(s t:state 64 F)a e,
code s=Yi ->YbQz known s ->reached p s(Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Q At);congruence];
destruct(Ya2 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;
cbn[scalar_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Yfb;eassumption|apply(YbR0 _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YbR2 _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply Yfb;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yeq mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _(Yfb _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply Yfb;eassumption|eapply YbR0;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End CheckedStores.
End QUx.

Module Qf8.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Definition YVT(p:prog 64):=match p with
|Store(Op Add[Var Local m;Const i])_=>bool_decide(m=strlit "msg") &&
existsb(fun n=>bool_decide(i=n2w n))[104;112;120;168]
|_=>false end.
Definition YaI:=Yh guestFn_prepare_dispatch.
Definition YbR7:=match YaI with Dec _ _ _ b=>b|_=>Skip end.
Example dispatch_reads_message:YaI=Dec(strlit "msg")One(Ygk 112)YbR7.
Proof. reflexivity. Qed.
Definition YbR8:=Eval vm_compute in grow_preparation 12(source_callees YaI).
Definition Yn3 f:=existsb(fun g=>bool_decide(f=g))YbR8.
Example dispatch_writer_exclusion:forallb(YaG YVT Yn3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_stores_scoped:scoped_slot(strlit "msg")YVT Yn3 YbR7=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbR7.
Theorem YbR9 {F}(en s:state 64 F)ev msg q:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
reached YaI en q s ->YVT q=true ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At Mark;rewrite dispatch_reads_message in At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(b&v&Step&Tail)];[discriminate Mark|].
inversion Step;subst;pose proof(YeI en ev 112 msg E D Cell)as Read.
match goal with H:eval en _=Some _|- _=>rewrite Read in H;injection H as<- end.
unfold Ya;rewrite(YbQg(strlit "msg")YVT Yn3 dispatch_writer_exclusion
YbR7 dispatch_stores_scoped(set_var(strlit "msg")(ValWord msg)en)s q C Tail Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Import QUx.
Import Parameters.
Example dispatch_message_shapes:scalar_store_scope YVT Yn3 FEMPTY YaI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRA a e:YVT(Store a e)=true ->
exists i,List.In i[104;112;120;168] /\ a=increment(strlit "msg")(n2w i).
Proof.
intro Q;unfold YVT in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem YbRB {F}(en s:state 64 F)ev msg addr a e dst value:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
reached YaI en(Store a e)s ->YVT(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Extent Floor At Mark Dest Value.
pose proof(YbR9 en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRA a e Mark)as(i&In& ->).
rewrite(Ybd s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(unfold scratchStart in Extent;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qf8.

Module Q0D.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qao QbX QT.
Import alignment.
Section WriterRegions.
Variable word_ok:exp 64->exp 64->bool.
Variable byte_ok:exp 64->exp 64->bool.
Variable called:prog 64->funname->bool.
Fixpoint site_writer_check(p:prog 64):bool:=match p with
|Store a e=>word_ok a e|StoreByte a e=>byte_ok a e
|Seq a b|If _ a b=>site_writer_check a&&site_writer_check b
|While _ b|Dec _ _ _ b=>site_writer_check b
|Call(Some(_,Some(_,(_,h))))f _=>called p f&&site_writer_check h
|Call _ f _=>called p f
|DecCall _ _ f _ b=>called p f&&site_writer_check b
|_=>true end.
Context {F:Type} (root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Root:site_writer_check root=true.
Hypothesis Calls:forall p s f args b ls rt,reached root start p s ->YN p f args ->
called p f=true ->QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Lemma YbRC p s:reached root start p s ->site_writer_check p=true \/
exists b en,YeW b en addr/\reached b en p s.
Proof.
intro R;induction R as[|p s q u At IH Step];[left;exact Root|].
destruct IH as[Q|(b&en&Safe&Inside)];[|right;exists b,en;split;[exact Safe|eapply reached_child;eassumption]].
destruct Step;cbn[site_writer_check]in Q;repeat rewrite Bool.andb_true_iff in Q;try solve[left;intuition].
- destruct(negb _);left;tauto.
- assert(K:called(Call kind f args)f=true)by(destruct kind as[[dst[[tag[key h]]|]]|];cbn[site_writer_check]in Q;tauto|| (apply Bool.andb_true_iff in Q;tauto)).
right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|exact K|eassumption]|apply reached_root].
- right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|tauto|eassumption]|apply reached_root].
Qed.
Theorem YbRD:
(forall a e s dst v,reached root start(Store a e)s ->word_ok a e=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)) ->
(forall a e s dst,reached root start(StoreByte a e)s ->byte_ok a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst) ->
YeW root start addr.
Proof.
intros Words Bytes;split.
- intros a e s dst v At;destruct(YbRC _ _ At)as[Direct|(b&en& (Child&_) &Site)];[apply(Words _ _ _ _ _ At Direct)|apply(Child _ _ _ _ _ Site)].
- intros a e s dst At;destruct(YbRC _ _ At)as[Direct|(b&en& (_&Child) &Site)];[apply(Bytes _ _ _ _ At Direct)|apply(Child _ _ _ _ Site)].
Qed.
End WriterRegions.

Definition YbRE word_ok byte_ok(called:funname->bool):=
site_writer_check word_ok byte_ok(fun _=>called).
Definition YbRF {F} word_ok byte_ok(called:funname->bool):=
@YbRD word_ok byte_ok(fun _=>called)F.
End Q0D.

Module QAN.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Definition Y2L(p:prog 64):=match p with
|Store(Op Add[Var Global key;Const i])_=>bool_decide(key=strlit "ev") &&existsb(fun n=>bool_decide(i=n2w n))[48;56;80]
|_=>false end.
Example dispatch_frame_shapes:scalar_store_scope Y2L Yn3 FEMPTY YaI=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_frame_nested:forallb(YaG Y2L Yn3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRG a e:Y2L(Store a e)=true ->
exists i,List.In i[48;56;80] /\a=Op Add[Var Global(strlit "ev");Const(n2w i)].
Proof.
intro Q;unfold Y2L in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Definition YbRH f:=existsb(fun g=>bool_decide(f=g))
(List.map strlit["charge_gas";"charge_state_gas";"compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Definition YbRI:=Eval vm_compute in grow_preparation 12(List.map strlit["acct_is_empty";"alloc";"get_delegated_code_address";"is_warm_address";"u256_is_zero"]).
Definition YbRJ f:=existsb(fun g=>bool_decide(f=g))YbRI.
Definition Y0x(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example dispatch_readers_closed:forallb(YaG Y0x YbRJ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbRK a e:=YVT(Store a e)||Y2L(Store a e).




Example dispatch_keeps_ev:keeps_key(strlit "ev")YmA YaI=true.
Proof. vm_compute;reflexivity. Qed.
End QAN.

Module Qrq.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow.
Definition YoY f:=bool_decide(f=strlit "charge_gas")||bool_decide(f=strlit "charge_state_gas").
Definition fee_member f:=YoY f||bool_decide(f=strlit "add_sat").
Definition YbRL(a e:exp 64):=match a with
|Op Add[Var Global k;Const i]=>bool_decide(k=strlit "ev")&&
existsb(fun n=>bool_decide(i=n2w n))[64;72;184;192]&&Yae6 e
|_=>false end.
Definition YbRM(p:prog 64):=match p with Store a e=>negb(YbRL a e)|StoreByte _ _=>true|_=>false end.
Example fee_store_table:forallb(YaG YbRM fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRN(a e:exp 64):YbRL a e=true ->
exists i,List.In i[64;72;184;192] /\a=Yfn(strlit "ev")i/\Yae6 e=true.
Proof.
intro Q;unfold YbRL in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Head&Sc);apply Bool.andb_true_iff in Head as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Lemma YbRO {F}(s:state 64 F)f args b ls rt ev addr:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YdS ev ->w2n addr<w2n ev ->YoY f=true ->
QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yeq YbRM fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")YmA b=true).
{ apply(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold YoY in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRL a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRN a e Check)as(i&I& -> &Sc);destruct(Yae7 _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(Ydx q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
assert(B:i<=192)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
- intros a e q dst At;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.

Import QAN.
Definition YxH f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma YbRP f:YbRH f=true ->YoY f=true \/YxH f=true.
Proof.
unfold YbRH,YoY,YxH;cbn[List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End Qrq.

Module QaAE.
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
Import Qa5o Qa5n Qhq Qav QT QN QQ Qay Qdt QQt QU QY QJ QaN Qam Qb0 QcK Qa7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbv QeS Qae Qaw QaN QcK.
Lemma YbRQ {F} root(start s t:state 64 F)key sh fn args q ret vs pc ls rt val mid:
reached root start(DecCall key sh fn args q)s ->
evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(Yyr _ _ _ _ _ _ _ _ _ _ R E)as(vs2&p2&ls2&rt2&v2&z&last&A2&L2&_&B2&Site&_).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-;exact Site.
Qed.
Lemma YbRR {F} root(start s t:state 64 F)fn args q ret vs pc ls rt value mid:
reached root start(Seq(Call(Some(None,None))fn args)q)s ->
evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args)in*;destruct(evaluate(call,s))as[[r|]u]eqn:Run.
{ injection E as -> <-;exfalso;exact(Yio call eq_refl _ _ _ Run). }
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs2&pc2&ls2&sh2&v2&z&A2&L2&B2&_& ->).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End QaAE.

Module Qsh.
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
Import Qa5o Qa5n Qhq Qav QT QN QQ Qay Qdt QQt QU QY QJ QaN Qam Qb0 QcK Qa7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbv QaN QeS Qae Qaw.
Definition YbRS:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition YbRT:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]
(Seq YbRS(Dec(strlit "frame")One(Const(n2w 0))YdI)).
Example message_setup_shape:Ybf=Seq Skip YbRT.
Proof. reflexivity. Qed.
Local Opaque YdI guestAst Yi evaluate.
Lemma YbRU {F} (s z:state 64 F)base pc ls sh value:
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+96<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,YWj in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros j J;refine(Yaug 96 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room Clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import QaAE.
Theorem YbRV {F} (s t:state 64 F)base ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yz ->aligned 3 base ->
evaluate(Ybf,s)=(Some(panSem.Return ret),t) ->
exists(route last:state 64 F),reached Ybf s YdI route/\Ya route(strlit "out")base/\Yj route base 80=panSem.Word(n2w 0) /\
Yj route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n Yz/\
code route=Yi/\evaluate(YdI,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached Ybf s YbRT s)by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&p&ls&rt&val&u&v&Args&Look&Body&Rest& ->).
pose proof(YbRQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body)as AllocReach.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body)as Cu.
apply(YdT _ _(n2w 96)_)in Body;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as(hp&At&Reserve&Ceiling& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in At;rewrite Hp in At;injection At as<-.
pose proof(Reserve Lim)as Fits;change(w2n(n2w 96:word 64))with 96 in Fits.
assert(Room:w2n base+96<=dimword 64)by(pose proof(w2n_lt Yz);lia).
set(nd:=set_var _ _ _)in Rest;destruct(Yql _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&value&z&Args&L&Clear&Tail).
pose proof(YbRR _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear)as BeforeFrame.
cbn[extra.OPT_MMAP eval]in Args;unfold nd in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(YbRU nd z base pc ls sh value Cn L Align Room Clear)as Words.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval shape_of]in Tail.
lazymatch type of Tail with context[evaluate(YdI,?st)]=>set(route:=st)in*end.
destruct(evaluate(YdI,route))as[r last]eqn:R;destruct(bool_decide _)in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=Yi);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cn).
Qed.
End Qsh.

Module QZy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QsP Qag Qaw Qay Qa7 Qc5 QmW QjW.
Definition YbRW:=copy_fields[(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).


Lemma YbRX {F} (s t:state 64 F)di si tail out frame value ret:
Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame si=panSem.Word value ->
evaluate(copy_fields[(di,si)]tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\Yj u out di=panSem.Word value/\
forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(YcO _ _ _ _ _ _ R)as(u&Store&Tail).
destruct(YtD _ _ _ _ Store)as(v&Read);pose proof(YbCr s frame si v value Frame Cell Read)as ->.
destruct(YbH _ _ _ _ _ _(Ybd s _ out(n2w di)O)Read Store)as(_&V&Keep).
exists u;exact(conj Tail(conj(proj1(Ybj _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem YbRY {F} (s t:state 64 F)out frame scratch saved ret:
Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->YWC scratch saved ->
evaluate(YbRW,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out/\Yj t out 80=panSem.Word scratch/\
exists published,Yj t out 88=panSem.Word published/\YWC scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(YbRX s t 80 208 _ out frame scratch ret O Frame S Run)as(u&Tail&L&SS&Keep).
assert(U:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact O).
assert(B:Ya u(strlit "frame")frame)by(unfold Ya;rewrite L;exact Frame).
assert(V:exists word,Yj u frame 224=panSem.Word word/\YWC scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w))as[E|D].
- exists scratch;split;[unfold Yj;rewrite E;exact SS|].
destruct Safe as(Lo&Hi&_);unfold YWC;repeat split;try assumption;lia.
- exists saved;unfold Yj;rewrite Keep by exact D;auto. }
destruct V as(word&Cell&Valid).
destruct(YbRX u t 88 224 _ out frame word ret U B Cell Tail)as(last&End&Loc&Mem&Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Loc,U in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(Ydn out 80 88 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End QZy.

Module QZK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qag Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP.
Definition YbRZ:=match YbCp with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)YbRZ=true/\YbCf(strlit "out")[72;16;24;8]YbRZ=true/\
framed(strlit "frame")YbRZ=true/\framed(strlit "out")YbRZ=true.
Proof. vm_compute;auto. Qed.
Lemma YbRa {F} (s t:state 64 F)ret:evaluate(YbCp,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(YbRZ,s)=(None,u) /\ evaluate(YbRW,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as(Flow&_);unfold YbRZ in Flow.
lazymatch eval hnf in YbCp with Seq ?a(Seq ?b ?q)=>
change(all_returns(fun _=>false)(Seq a b)=true)in Flow;cbn[all_returns]in Flow;apply andb_true_iff in Flow as[Fa Fb];
intro E;change(evaluate(Seq a(Seq b YbRW),s)=(Some(panSem.Return ret),t))in E;
destruct(Ydq a _ s t ret(YL3(fun _=>false)(fun _=>False)ltac:(intros;discriminate)a Fa)E)as(v&A&Last);
destruct(Ydq b _ v t ret(YL3(fun _=>false)(fun _=>False)ltac:(intros;discriminate)b Fb)Last)as(u&B&Tail);
exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail]end.
Qed.
Lemma YbRb {F} (s t:state 64 F)out frame scratch saved ret:
Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YWC scratch saved ->
evaluate(YbCp,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out/\Yj t out 80=panSem.Word scratch/\
exists published,Yj t out 88=panSem.Word published/\YWC scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(YbRa _ _ _ Run)as(u&Prefix&End).
destruct mark_prefix_checked as(_&Foot&Frame&Out).
assert(Keep:forall i,List.In i[208;224] ->Yj u frame i=Yj s frame i).
{ intros i In;exact(proj2(YbCm _ _ _ Foot s u None out _ O(fun j J=>Sep i j In J) (or_introl eq_refl)Prefix)). }
apply(YbRY u t out frame scratch saved ret).
- unfold Ya;rewrite(Ybk _ _ Out _ _ _ Prefix I);exact O.
- unfold Ya;rewrite(Ybk _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by(left;reflexivity);exact V.
- rewrite Keep by(right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End QZK.

Module Qzo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD.
Definition YbRc {F} (s:state 64 F)out scratch ret:=
ret=ValWord out/\Yj s out 80=panSem.Word scratch/\exists published,Yj s out 88=panSem.Word published/\YWC scratch published.
Lemma YbRd {F} (s t:state 64 F)out frame scratch saved ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YWC scratch saved ->
evaluate(YbCo,s)=(Some(panSem.Return ret),t) ->YbRc t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape))in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&value&mid&u&_&Look&Body&Tail& ->).
assert(D:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(M:memory mid=memory s).
{ pose proof(@Yf5 F(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_frame_state_gas_used)eq_refl
(set_locals ls(dec_clock s))mid _ C Body)as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(U:Ya entry(strlit "out")out/\Ya entry(strlit "frame")frame)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,Yj entry frame i=Yj s frame i)by(intro i;unfold Yj;change(memory mid(frame+n2w i)%w=memory s(frame+n2w i)%w);rewrite M;reflexivity).
exact(YbRb entry u out frame scratch saved ret(proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A)Sep Align Safe Tail).
Qed.
Lemma YbRe {F} rows q(s t:state 64 F)out ret:Ya s(strlit "out")out ->
evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s/\locals u=locals s/\
forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as[|[d i]rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(YcO _ _ _ _ _ _ Run)as(mid&W&T).
destruct(YtD _ _ _ _ W)as(x&Read);destruct(Yg0 s _ x Read)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ out(n2w d)O)Read W)as(_&_&Keep).
pose proof(proj1(Ybj _ _ _ _ W))as L.
assert(Out:Ya mid(strlit "out")out)by(unfold Ya;rewrite L;exact O).
destruct(IH mid Out T)as(u&Q&C&Loc&Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i(or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem YbRf {F} (s t:state 64 F)out frame scratch saved ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->
Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->YWC scratch saved ->
evaluate(YkP,s)=(Some(panSem.Return ret),t) ->YbRc t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape)in R.
destruct(YbRe _ _ _ _ _ _ O R)as(u&Tail&Cu&Lu&Kept).
assert(Keep:forall i,List.In i[208;224] ->Yj u frame i=Yj s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn[YbCn List.In]in In;repeat destruct In as[E|In];try contradiction;injection E as<- <-;lia. }
apply(YbRd u t out frame scratch saved ret(eq_trans Cu C));try(unfold Ya;rewrite Lu;assumption).
- rewrite Keep by(left;reflexivity);exact S.
- rewrite Keep by(right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn[List.In]in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End Qzo.

Module Qzr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv QbF QZ.
Definition YsT:=match create_branch with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>Skip end.
Fixpoint write_output(rows:list(N*exp 64)) :prog 64:=match rows with
|[]=>panLang.Return(Var Local(strlit "out"))
|(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest)end.
Definition YVI:list(N*exp 64):=[
(32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48)));
(64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:YsT=write_output YVI.
Proof. reflexivity. Qed.
Lemma YbRg {F} rows(s t:state 64 F)base ret:
Ya s(strlit "out")base ->Ybh s ->
(forall d e,List.In(d,e)rows ->scalar_field[]e) ->
evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base/\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as[|[d e]rest IH];intros s Out Empty Fields Run.
- cbn[write_output]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Out in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate].
- destruct(YcO _ _ _ _ _ _ Run)as(mid&W&Tail).
destruct(YtD _ _ _ _ W)as(v&V).
destruct(YawW[]s e v ltac:(intros k H;contradiction)Empty(Fields d e(or_introl eq_refl))V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _(n2w d)Out)V W)as(_&_&Other).
destruct(Ybj _ _ _ _ W)as(L&G).
destruct(IH mid ltac:(unfold Ya;rewrite L;exact Out)ltac:(unfold Ybh;rewrite G;exact Empty)
ltac:(intros j x H;apply(Fields j x(or_intror H)))Tail)as(Ret&Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem YbRh {F} (s t:state 64 F)base ret:
Ya s(strlit "out")base ->Ybh s ->w2n base+96<=dimword 64 ->
evaluate(YsT,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base/\forall i,List.In i[80;88] ->Yj t base i=Yj s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YVI ->scalar_field[]e).
{ intros d e H;cbn[YVI List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRg _ _ _ _ _ Out Empty Flds Run)as(Ret&Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YVI List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as<- <-;auto. }
apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
Qed.
End Qzr.

Module QcI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK Qfc QbD Qap.
Definition Yn0(name:mlstring)(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=Yh guestFn_process_create_message.
Definition YbRi name root:=match prefix_target(Yn0 name)[]root with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yjk:=YbRi(strlit "process_message")creation_body.
Example creation_child_site:prefix_target(Yn0(strlit "process_message"))[]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjk).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child")Yjk=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yo1 {F} key fn es q(s t:state 64 F)ret vs pc ls rt v z:
evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as(X&Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma YbRj {F} k sh fn args q(s t:state 64 F)ret vs b ls rt val mid last:
evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs2&b2&l2&r2&v2&m2&u&A2&L2&B2&Q2& ->).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-;rewrite Q in Q2;injection Q2 as<-;reflexivity.
Qed.
Theorem YbRk {F} root(start s t:state 64 F)p name args ps callee tail ret:
code s=Yi ->reached root start p s ->
prefix_target(Yn0 name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP Yi name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists child entry mid body_start last,ret=ValWord child/\reached root start callee entry/\
evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start/\
memory body_start=memory mid/\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(YgF _ _ _ _ Prefix _ _ _ _ _ Site Run)as(b&end_&P&At&_&E).
destruct(Yrs _ _ _ _ _ P _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
assert(Cb:code b=Yi)by(rewrite(Yll _ _ _ _ At),<-(Yll _ _ _ _ Site);exact C).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(Ye9 v(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(child& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st)in*end.
pose proof(YbQF 12(strlit "child")tail Check body_start last(Some(panSem.Return ret))child ltac:(unfold body_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Exec)as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory end_)in M;rewrite M.
exact(YbRj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End QcI.

Module Qdn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QlR QcS Qa7.
Definition invokes_name fn(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition YbRl fn(f:funname):=bool_decide(f=fn).
Definition YbRm(p:prog 64):=match p with Seq(If(Cmp asm.Lower(Const w)_) (Raise _ _)_) (Seq panLang.Skip(Dec k _ _ _))=>
bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition YbRn(p:prog 64):=match p with DecCall k _ f[] (Dec d _ _(Seq(Call _ g _)_))=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition YbRo(p:prog 64):=match p with Seq panLang.Skip(DecCall k _ f[Const n] (Seq(Call _ g _) (Dec d _ _ _)))=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition YqY f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition Ye1:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]Yjk.
Definition Yhe:=match prefix_target Ym0[] (Yh guestFn_process_unchecked_system_transaction)with Some q=>q|None=>panLang.Skip end.
Definition YTH fn:=YeZ(invokes_name fn)QG.entry_call.
Definition YbRp mark fn body(arg:mlstring) (sites:list(prog 64)):=
YBf mark Ymj(YbRl fn) /\mark body=true/\mark QG.entry_call=false/\
excludes_site(YhU mark Ymj)(fun _=>true)QG.entry_call=true/\
FLOOKUP Yi fn=Some([(strlit "msg",One)],(body,One)) /\YTH fn=sites/\
List.Forall(fun site=>YN site fn[Var Local arg])sites.
Example process_callers:YbRp YbRm(strlit "process_message")Ych(strlit "msg") [Ye1;YqY(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:YbRp YbRn(strlit "process_create_message")creation_body(strlit "msg") [YqY(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:YbRp YbRo(strlit "process_message_call") (Yh guestFn_process_message_call) (strlit "m") [Yhe;YcS].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque Yi guestAst.
Theorem YbRq {F} mark fn body arg sites(start en:state 64 F)msg:
YbRp mark fn body arg sites ->code start=Yi ->reached QG.entry_call start body en ->Ya en(strlit "msg")msg ->
exists p s,List.In p sites/\reached QG.entry_call start p s/\Ya s arg msg/\Yy en=Yy s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R Ptr.
destruct(Yf8 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRl in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc5 _ _ _ _ _ C At Marked)as Member;change(List.In p(YTH fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate].
unfold Ya in Ptr;cbn[set_locals locals]in Ptr;change(Some v=Some(ValWord msg))in Ptr;injection Ptr as ->.
exists p,s;auto.
Qed.
End Qdn.

Module Qfk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QlR QcS Qa7 Qdn QaY.
Definition YbRr f(p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition YbRs(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition YbRt:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition YYr:=YbRt++[conditional_no].
Definition YbRu:=YbRt++[conditional_yes;binding_tail;seq_second].
Definition YbRv:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition Yhm:=Yh guestFn_process_message_call.
Example ordinary_route_checked:unique_route YYr(YbRr(strlit "process_message"))Yhm(YqY(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route YbRu(YbRr(strlit "process_create_message"))Yhm(YqY(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route YbRv YbRs creation_body Ye1.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qfk.

Module QaAF.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qo0 QaG.
Definition YbRw byte k:prog 64:=if byte:bool then StoreByte(YaXN k)(panLang.Const(n2w 0))else Store(YaXN k)(panLang.Const(n2w 0)).
Inductive clear_block(d:N):prog 64->Prop:=
|clear_advance:clear_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
|clear_write byte k tail:k<d ->clear_block d tail ->clear_block d(Seq(YbRw byte k)tail).
Lemma YbRx {F} d p:clear_block d p ->forall(s t:state 64 F)dst x size,
Ya s(strlit "dst")dst ->Ya s(strlit "i") (n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 ->evaluate(p,s)=(None,t) ->YdH s t(w2n dst)size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct(YcX _ _ _ _ E)as(? &_& ->);intros a R;reflexivity.
- destruct(Ya4 _ _ _ _ E)as(u&Put&Tail).
pose proof(YaXO s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
assert(Post:locals u=locals s/\ YdH s u(w2n dst)size).
{ destruct byte;cbn[YbRw]in Put.
- destruct(YEE _ _ _ _ _ _ _ A Inside Put)as(L&_&O);auto.
- split;[exact(proj1(Ybj _ _ _ _ Put))|intros a R].
destruct(YbH _ _ _(panLang.Const(n2w 0))_(n2w 0)A eq_refl Put)as(_&_&Other);apply Other;intros ->;lia. }
destruct Post as(L&O);assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite L;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite L;exact X).
intros a Range;rewrite(IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first[apply clear_advance|
lazymatch goal with|-clear_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ true k)
| |-clear_block _(Seq(StoreByte _ _)_)=>apply(clear_write _ true 0)
| |-clear_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ false k)
| |-clear_block _(Seq(Store _ _)_)=>apply(clear_write _ false 0)end;[lia|check_clear_block]].
Lemma YbRy {F} dst size full d p:
clear_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d -> (full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->
@YaXQ F dst size(While(chunk_guard(strlit "i") (strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t(x&Bound&Cur&D).
remember(size-x)as rem;revert x Heqrem s t Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YYF _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as<-;split;[exists x;auto|intros a R;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Ya3b p(dec_clock s)Ordinary)as R;rewrite B in R;destruct r;contradiction||discriminate E. }
destruct Cur as[I Narg];pose proof(YbRx d p Shape(dec_clock s)u dst x size D I Go Cap B)as Mem.
pose proof(YoX _ _ _ Step(dec_clock s)_ I)as I';rewrite B in I';cbn[YuV]in I';rewrite word_add_n2w in I'.
pose proof(YoX _ _ _ Out(dec_clock s)_ D)as D';rewrite B in D';cbn[YuV]in D';rewrite(proj1 WORD_ADD_0)in D'.
pose proof(YoX _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B in N';cbn[YuV]in N';rewrite(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(C&M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma YbRz {F} (s t:state 64 F)dst size ret:
Ya s(strlit "dst")dst ->Ya s(strlit "n") (n2w size) ->
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->
evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return ret),t) ->
YdH s t(w2n dst)size.
Proof.
intros D Len Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Run& ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
assert(C:Y4O start dst size)by(exists 0;split;[lia|];unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(YdH start last(w2n dst)size).
eapply(YaXW dst size);[| |exact C|exact Run].
2:{ apply YaXW;[|apply YaXW;[|intros st en v _ R;rewrite(Ypb _ _ _ R);intros a H;reflexivity]].
all:split;[apply YaXT;reflexivity|].
all:first[apply(YbRy dst size true 8)|apply(YbRy dst size false 1)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room]. }
apply YaXV,YaXU.
all:split;[apply YaXT;reflexivity|].
all:first[apply(YbRy dst size true 32)|apply(YbRy dst size true 8)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End QaAF.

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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qo0 QaG QaAF Qdt QdI QiZ Qgv Qac.
Lemma YbS0 {F}:@QiZ.global_frame F(Yh guestFn_memzero).
Proof. apply Yabk;repeat first[apply Yabi|apply Yabj|apply(@Ya8h F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition YFg dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma YPd {F} (s t:state 64 F)dst len base size:
code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(YFg dst len,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n base)size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn[YFg evaluate_body extra.OPT_MMAP]in E;rewrite D,N in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,YWj in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_memzero,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
split;[reflexivity|split].
- exact(YbS0 entry u _ C R).
- exact(YbRz entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qm2.

Module QmI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Definition YWV {F}(s:state 64 F)msg:=exists hp fp sp,YaL s hp fp sp/\YbI hp fp sp/\w2n msg+176<=w2n hp/\Ybi s msg 40<=200000000.
Lemma YbS1 {F}(s:state 64 F)msg:YWV s msg ->YbQT s msg.
Proof. intros(hp&fp&sp&Ptr&Ord&End&Cap);split;[exists hp,fp,sp;auto|split;[unfold YbI in Ord;lia|exact Cap]]. Qed.
Definition YoZ:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition YbS2:=YFg(loc "out")(Const(n2w 96)).
Definition YbS3:=Dec(strlit "frame")One(Const(n2w 0))YdI.
Definition YbS4:=Seq YbS2 YbS3.
Definition YbS5:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]YbS4.
Lemma YbS6:Yhm=Seq panLang.Skip YbS5.
Proof. reflexivity. Qed.
Lemma YGz {F} ds rest p(s:state 64 F)q t:
follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u/\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b&u&D&E&R);destruct(IH _ _ R)as(c&v&L&S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque YdI evaluate Yi guestAst.
Lemma YbS7 {F} (s t:state 64 F)q msg:
code s=Yi ->Ya s(strlit "msg")msg ->YWV s msg ->
follows_route YoZ Yhm s q t ->q=YdI/\Ya t(strlit "msg")msg/\YWV t msg.
Proof.
intros C Msg(hp&fp&sp&P&O&End&Gas)H;rewrite YbS6 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS5 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;
destruct(YAw _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS4 in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS2,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YPd st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS3 in Decl;inversion Decl;subst;split;[reflexivity|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+exists(Yab hp(n2w 96)),fp,sp;split;[unfold YaL;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold Ybi,Yj in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
*cbn[set_var set_locals memory]in*;rewrite Mem;exact Gas.
*left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma YbS8 {F}(s t:state 64 F):
follows_route[seq_first;conditional_no]YdI s(YqY(strlit "process_message"))t ->t=s.
Proof.
intros H;rewrite(proj2 YqO)in H.
destruct H as(p&u& [= <-] &First&q&last& [= <-] &Branch&_& <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma YUP {F} (entry u:state 64 F)p:code entry=Yi ->
follows_route YoZ Yhm entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=YdI.
Proof.
intros C Prefix;rewrite YbS6 in Prefix.
destruct Prefix as(o&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&tail& [= <-] &Decl&Q&T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS5 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- unfold YbS4 in Clear;inversion Clear;subst;unfold YbS3 in Decl;inversion Decl;subst.
match goal with E:evaluate(YbS2,_)=(None,_) |- _=>pose proof(QaP.Ybk(strlit "msg")YbS2 eq_refl _ _ _ E Logic.I)as Keep end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QmI.

Module Qi1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU.
Definition Ypq {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,YaL s hp fp sp/\YbI hp fp sp/\w2n msg+176<=w2n hp.
Lemma YZP {F}(s t:state 64 F)msg:globals t=globals s ->Ypq s msg ->Ypq t msg.
Proof. intros G(hp&fp&sp&Ptr&Ord&Range);exists hp,fp,sp;split;[unfold YaL;rewrite G;exact Ptr|auto]. Qed.
Lemma YbS9 {F}(s:state 64 F)msg:Ypq s msg ->Ybi s msg 40<=200000000 ->YWV s msg.
Proof. intros(hp&fp&sp&Ptr&Ord&Range)Gas;exists hp,fp,sp;auto. Qed.
Theorem YbSA {F}(s t:state 64 F)ret:code s=Yi ->Y8 s ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg/\Ypq t msg.
Proof.
intros C(hp&fp&sp&Ptr&Ord)E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;rewrite C in L;destruct(YAw _ _ _ _(dec_clock s)u hp fp sp _ C Ptr Ord L B)as(-> &Room&New&Order&Mem).
change(w2n hp+176<=w2n(Yab hp(n2w 176)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
destruct(YaGn entry z hp _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)L2 ltac:(unfold YbI in Ord;tauto)ltac:(pose proof(w2n_lt(Yab hp(n2w 176)));lia)Clear)as(G&_).
pose proof(YtR _ _ _ _ End)as V;change(Ya entry(strlit "m")hp)in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YK1 in End;subst last;exists hp;split;[reflexivity|].
exists(Yab hp(n2w 176)),fp,sp;split;[unfold YaL;change(YaL z(Yab hp(n2w 176))fp sp);unfold YaL;rewrite G;exact New|auto].
Qed.
End Qi1.

Module QaAG.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qat Qa4 QaE Qc2.
Open Scope N_scope.

Section Analysis.
Variable charge:prog 64 ->N.
Variable allowance:mlstring ->N.
Definition YbSB(p:prog 64) :=match p with
|Call _ _ _|DecCall _ _ _ _ _|Store _ _=>charge p|_=>0 end.
 
Fixpoint event_quote(p:prog 64) :option N:=
match p with
|Seq x y=>Yp7(event_quote x) (event_quote y)
|If _ x y=>YAz N.max(event_quote x) (event_quote y)
|Dec _ _ _ b=>event_quote b
|While _ b=>match event_quote b with Some 0=>Some 0|_=>None end
|Call(Some(_,Some(_,(_,h))))f _|DecCall _ _ f _ h=>
YjB(YbSB p+allowance f) (event_quote h)
|Call _ f _=>Some(YbSB p+allowance f)
|_=>Some(YbSB p)end.
Definition YbSC(f:mlstring) (p:prog 64) :=
match event_quote p with Some n=>n<=?allowance f|None=>false end.
Definition table_ok(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) :=forall f args p sh,
FLOOKUP tab f=Some(args,(p,sh)) ->YbSC f p=true.
Lemma YbSD rows tab:
forallb(fun row=>YbSC(fst row) (fst(snd(snd row))))rows=true ->
table_ok tab ->table_ok(FUPDATE_LIST tab rows).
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
End QaAG.

Module QaAH.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qat Qa4 QaE Qc2.
Open Scope N_scope.

Import QaAG.

Definition system_entry:=strlit "process_unchecked_system_transaction".
Definition YbSE(p:prog 64) :N:=
match p with
|Call _ f _|DecCall _ _ f _ _=>if decide(f=system_entry)then 1 else 0
|_=>0 end.
Definition body_allowance(f:mlstring) :N:=
if decide(f=strlit "process_checked_system_transaction")then 1 else
if decide(f=strlit "process_general_purpose_requests")then 4 else
if existsb(fun n=>bool_decide(f=n))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";
strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";
strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]
then 6 else 0.

Definition YbSF:table_ok YbSE body_allowance Yi.
Proof. apply YbSD;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End QaAH.

Module QeB.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QaAH QaAG QaE QT QN Qa3D.
Open Scope N_scope.

Definition YbSG(bank:bool) :N:=if bank then 97920*16 else 30000000.
Definition YbSH(bank:bool) :exp 64:=if bank then
Panop Mul[Const(n2w 97920);Const(n2w 16)]else Const(n2w 30000000).
Definition YbSI(bank:bool) :prog 64:=
Store(Op Add[Var Local(strlit "m");Const(n2w(if bank then 48 else 40))]) (YbSH bank).












Lemma YbSJ {F} bank(s:state 64 F) :
eval s(YbSH bank)=Some(ValWord(n2w(YbSG bank))).
Proof. destruct bank;reflexivity. Qed.
End QeB.

Module Qdi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QlR QcS Qa7 Qdn QaY QeB.
Fixpoint spine_route(mark:prog 64->bool)(p:prog 64):list lexical_edge:=
if mark p then[]else match p with
|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b
|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[]end.
Definition YLS(p:prog 64):=match p with DecCall _ _ f _(Seq panLang.Skip(Seq(Call _ g _)_))=>
bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition YNY(p:prog 64):=match p with DecCall _ _ f _(Dec k _ _ _)=>
bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition YbSK:=match find_binding(strlit "m")(Yh guestFn_process_unchecked_system_transaction)with Some p=>p|None=>panLang.Skip end.
Definition YYs:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition YbSL:=spine_route YLS YbSK.
Definition YbSM:=spine_route YNY YYs.
Example system_constructor_route:unique_route YbSL YLS YbSK Yhe.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route YbSM YNY YYs YcS.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdi.

Module Qqw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl.
Definition YbSN {F}(paid:bool)(s:state 64 F)msg:=mapped s/\Ya s(strlit "m")msg/\Ypq s msg/\
(paid=true ->Yj s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F)msg,YbSN paid s msg ->
follows_route ds p s Yhe last ->YbSN true last msg.
Definition YbSO {F} paid next p:=forall(s t:state 64 F)msg,YbSN paid s msg ->evaluate(p,s)=(None,t) ->YbSN next t msg.
Lemma YbSP {F} paid next a b ds:a<>b ->@YbSO F paid next a ->
@system_phase F next ds b ->@system_phase F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q&u& [= <-] &Edge&Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma YbSQ {F} paid next s t msg off rhs:
YbSN paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 40=panSem.Word(n2w 30000000)) ->YbSN next t msg.
Proof.
intros(Map&M&Region&_)W Keep;destruct(Ybj _ _ _ _ W)as(L&G).
split;[eapply YQ;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(YZP s t msg G Region)|exact Keep]]].
Qed.
Lemma YbSR {F} off rhs:@YbSO F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply YbSQ;[exact H|exact W|discriminate]. Qed.
Lemma YbSS {F}:@YbSO F false true(YbSI false).
Proof.
intros s t msg H W;eapply YbSQ;[exact H|exact W|intro _H].
exact(proj1(proj2(YbH _ _ _ _ _ _(Ybd _ _ _ _(proj1(proj2 H))) (YbSJ false s)W))).
Qed.
Lemma YbST {F} off e:40<off<176 ->@YbSO F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply YbSQ;[exact H|exact W|intro _H].
destruct H as(Map&M& (hp&fp&sp&Ptr&Ord&End) &Gas).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite<-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YrW s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybd _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma YbSU {F}:@YbSO F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as<-;exact H. Qed.
Lemma YbSV {F}:@system_phase F true[]Yhe.
Proof. intros s last msg H(_& <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->
@system_phase F true ds b ->@system_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg(Map&M& (hp&fp&sp&Ptr&Ord&End) &Paid) (q&u& [= <-] &Edge&Steps).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);
pose proof(proj1(YbDE _ _ _ _ _ _ _(msg+n2w 40)%w L Map B))as Frame;
pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End Qqw.

Module Qpy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.
Definition system_fields:=match YbSK with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YLS system_fields.
Lemma YbSW:YbSK=DecCall(strlit "m")One(strlit "msg_new")[]system_fields/\YbSL=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma YbSX {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first[exact YbSV|
eapply YbSP;[discriminate|first[apply YbSS|apply YbSR|apply YbST;split;reflexivity|apply YbSU]|]|
apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps Yhe Yi.
End Qpy.

Module QaAI.
Import Base Classical.
Import words.
Import string.
Import finite_map.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qag QQ.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect(p:prog 64):bool:=match p with
|Seq a b=>(Ylx allow a&&single_effect b)||(single_effect a&&Ylx allow b)
|If _ a b=>single_effect a&&single_effect b
|Dec _ _ _ b=>single_effect b
|DecCall _ _ f _ b=>allow f&&single_effect b
|Call(Some(None,None))f _=>allow f||bool_decide(f=writer)
|_=>Ylx allow p end.
Context {F:Type} (env:@read_env F allow).




Local Opaque Yi evaluate Ylx.


End SingleEffect.
End QaAI.

Module QaAJ.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN Qag QcD Qa2f Qig QQ QT.

Lemma YbSY {F}:@Y3z F(Yh guestFn_precompile_index).
Proof.
apply(@Yf5 F(grant(strlit "is_zero_bytes")no_reads)).
- apply Ya8k;[apply Yg5|].
apply(Ya8j no_reads _ _ _ _ YaUm Yg5);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma YbSZ:FLOOKUP Yi(strlit "precompile_index")=
Some([(strlit "addr",One)],(Yh guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End QaAJ.

Module QaAK.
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
Import QNk Qll Qag Qgp QQ Qnu Qgu Qc0 QdG Qa6r QbF QaAJ.
Lemma frame_values_preserved {F} (s t:state 64 F):
Yy t=Yy s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yy in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in*;rewrite Mem,Gl;auto 8.
Qed.
End QaAK.

Module QaAL.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import QJ QQ Qag QcD QN.
Open Scope N_scope.

 
Fixpoint needs_call_data(p:prog 64):bool:=match p with
|panLang.Skip|panLang.Return _=>false
|Seq a b=>needs_call_data a||needs_call_data b
|_=>true end.




Section Context.
Context {F:Type} (P:state 64 F->Prop)
(keep:forall s t,Yy t=Yy s ->P s ->P t)
(allow:mlstring->bool) (env:@read_env F allow).





End Context.
End QaAL.

Module QV8.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaAK QaAL QaAJ QdG Qa2j QJ QcV Q7k QT QN Qa6r QQ Qc9 QbS QUJ Qag QcD Qa6D Qat.
Open Scope N_scope.

Local Opaque Yi.
Definition YbSa:=grant(strlit "precompile_index")no_reads.
Lemma YbSb {F} f ps b sh:
FLOOKUP Yi f=Some(ps,(b,sh)) -> @Y3z F b -> @Y1y F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_&&_)%bool;[injection L as<- _ _;exact B|discriminate L].
Qed.
Lemma YbSc {F}:@read_env F YbSa.
Proof.
apply Ya8k;[exact Yg5|].
exact(YbSb _ _ _ _ YbSZ YbSY).
Qed.








Import Qnn.



Local Opaque Yagw Yi Ykh.
End QV8.

Module QaAM.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QZ Qii QVz QaK Qap QjK QbF Qt7 QaG Qag Qaw.
Lemma YbSd {F} (s t:state 64 F)ev rec tail offset:
YaK s ev rec tail ->Yjf ev rec tail ->offset<280 ->~List.In offset YaxW ->
globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Chain)Place Bound Unused G Write;destruct(Yayc _ _ _ Place)as(Room&Head&Stack).
assert(Outer:forall a,YaxR ev a ->a<>(ev+n2w offset)%w)by(intros a Far;exact(YTL _ _ _ Far Room Bound)).
assert(Cells:YVG((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f[<-|In].
- split.
+intros i I Eq;apply(f_equal w2n)in Eq;assert(i<280)by(cbn[YaxW List.In]in I;intuition lia).
cbn[fst]in Eq;rewrite !Yq in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+intros i I;apply Outer;exact(Head i I).
- exact(Yayb tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(Yaxa _ _ _ _ _ _ Chain(fun f I=>proj2(Cells f I))Write).
- exact(Y6o _ _ _ _ Cells Write).
Qed.
Lemma YbSe {F} (s t:state 64 F)ev rec tail offset e r:
YaK s ev rec tail ->Yjf ev rec tail ->offset<280 ->~List.In offset YaxW ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
evaluate(Store(Yfn(strlit "ev")offset)e,s)=(r,t) ->
locals t=locals s/\YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ydx s _ ev offset(proj1 Ch))in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as _<-;auto].
destruct(Scalar v V)as(w& ->);cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec _)in E;injection E as _<-;[|auto].
split;[reflexivity|];lazymatch goal with|-YaK ?u _ _ _/\ _=>apply(YbSd s u ev rec tail offset Ch Place Bound Unused eq_refl)end.
intros a Apart;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QaAM.

Module QaAN.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QZ Qii QVz QaK Qap QjK QbF QaG Qag Qaw QaAM QcX Qgs QcD QeZ Qt7 Qa9U.
Definition YbSf {F} ev rec tail cap(s:state 64 F):=YaK s ev rec tail/\Ygz s((ev,rec)::tail)<=cap.
Definition YbSg {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Lemma YbSh {F} key keys(s t:state 64 F)w:
YbSg keys s ->YbSg(key::keys) (set_var key(ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key))as[->|Dif].
- exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as[Eq|In];[congruence|];destruct(K x In)as(v&W);exists v;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys(e:exp 64):bool:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))keys
|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma YbSi {F} keys(s:state 64 F)e:
YbSg keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn[word_value]in Check;try discriminate Check.
- injection Read as<-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as(x&In&Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In)as(w&W);cbn[eval]in Read;rewrite W in Read;injection Read as<-;eauto.
- destruct s0;try discriminate Check;exact(Yg0 _ _ _ Read).
- exact(Yw9 _ _ _ _ Read).
Qed.

Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@YbSf F ev rec tail cap.
Lemma YbSj(s t:state 64 F):Yy t=Yy s ->ok s ->ok t.
Proof. intros Eq[Ch B];destruct(Yr7 s t _ _ _ Eq Ch)as(Ct&W);split;[exact Ct|lia]. Qed.
Hypothesis Place:Yjf ev rec tail.
Definition YbSk(allow:mlstring->bool):=forall f vs b ls sh(s t:state 64 F)r,allow f=true ->
lookup_code Yi f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma YbSl {f} : @Y1y F f ->forall vs b ls sh(s t:state 64 F)r,
lookup_code Yi f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M[Ch B]Run.
pose proof(Pure vs b ls sh L(set_locals ls(dec_clock s))t r(proj1 M)Run)as Same.
destruct(Yr7 s t _ _ _ Same Ch)as(Ct&W);split;[exact Ct|lia].
Qed.
Lemma YbSm vs b ls sh(s t:state 64 F)r:
lookup_code Yi(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M[Ch B]Run;unfold lookup_code in L.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:A in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v])by(inversion T as[|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as[v ->];destruct(YayN _ _ T)as(amount& ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(Yr7 s st _ _ _ eq_refl Ch)as(Ch' &Same);destruct(YbNF st t ev rec tail amount r M Ch' Place eq_refl Run)as(Ct&W);
change(Ygz st((ev,rec)::tail))with(Ygz s((ev,rec)::tail))in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End QaAN.

Module QaAO.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QZ Qii QVz QaK Qap QjK QbF QaG Qag Qaw QaAM QcX Qgs QcD QeZ Qt7 Qa9U QaAN QbU.
Definition write_field keys offsets(a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets&&word_value keys e|None=>false end.
Definition YbSn calls keys offsets(p:prog 64):=match p with
|Store a e=>write_field keys offsets a e
|Call(Some(None,None))f _=>calls f
|_=>false end.
Fixpoint cap_check calls keys offsets(p:prog 64):bool:=match p with
|Dec k One _ b=>cap_check calls(k::keys)offsets b
|DecCall k One f _ b=>calls f&&cap_check calls(k::keys)offsets b
|Seq a b=>YbSn calls keys offsets a&&cap_check calls keys offsets b
|If _ a b=>cap_check calls keys offsets a&&cap_check calls keys offsets b
|panLang.Return _|panLang.Skip|Raise _ _=>true
|_=>YbSn calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=Yfn(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>
destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|
match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold Yfn;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@YbSf F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:Yjf ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280/\~List.In i YaxW.
Hypothesis Env:@YbSk F ev rec tail cap calls.
Ltac YbSo st H:=eapply(YbSj ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:YbSn calls keys offsets p=true ->forall(s t:state 64 F)r,
mapped s ->YbSg keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t/\(r=None ->locals t=locals s).
Proof.
destruct p;cbn[YbSn];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr)as[off|]eqn:Addr in Q;[pose proof(field_address _ _ Addr)as Eq;subst addr|discriminate Q]end;apply Bool.andb_true_iff in Q as[A S];apply existsb_exists in A as(i&In&Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off)in*.
destruct(Off i In)as(B&Unused);destruct Ch as(Chain&Limit).
destruct(YbSe start fin ev rec tail i _ r Chain Place B Unused(YbSi keys start _ K S)E)as(Loc&Ct&Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as[[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;split;[YbSo start Ch|discriminate]].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;split;[YbSo start Ch|discriminate]].
destruct(clock start=?0);[injection E as<- <-;split;[YbSo start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as<- <-;split;[YbSo u Cu|discriminate]].
destruct(negb _)in E;injection E as<- <-;split;try(YbSo u Cu);auto;discriminate.
Qed.
Theorem YbSp p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F)r,
mapped s ->YbSg keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(Yf5 _ Yg5 pc eq_refl start fin r(proj1 M)E)as Same;exact(YbSj ev rec tail cap start fin Same Ch)end].
- destruct s;cbn[cap_check YbSn]in Q;try discriminate;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[v|];[|injection E as _<-;exact Ch];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as _<-;exact Ch].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[out u]eqn:B;injection E as<- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st)by(YbSo start Ch);
pose proof(IHp _ Q st u out M(YbSh _ _ start start w K)Cs B)as Cu;YbSo u Cu end.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start))as[out u]eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B)as(Cu&Loc).
destruct out;[injection E as _<-;exact Cu|];refine(IHp2 keys D u fin r(YQ _ _ _ _ B M)_ Cu E).
intros k In;destruct(K k In)as(w&W);exists w;unfold Ya;rewrite Loc;auto.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[[[w]| | ]|];try solve[injection E as _<-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn[cap_check YbSn]in Q;try discriminate;apply Bool.andb_true_iff in Q as[A D].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _<-;exact Ch].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as _<-;exact Ch].
destruct(clock start=?0);[injection E as _<-;YbSo start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;YbSo u Cu].
destruct(_&&_)%bool eqn:S;[apply Bool.andb_true_iff in S as[S _];apply bool_decide_spec in S|injection E as _<-;YbSo u Cu].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[o y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st)by(YbSo u Cu);
pose proof(IHp _ D st y o(YQ _ _ _ _ B M) (YbSh _ _ start u w K)Cs Y)as Cy;YbSo y Cy end.
Qed.
End Check.
End QaAO.

Module Q8V.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QZ Qii QVz QaK Qap QjK QbF QaG Qag Qaw QaAM QcX Qgs QcD QeZ Qt7 Qa9U QaAN.
Definition arithmetic_reads:=grant(strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma YbSq {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@Y1y F(strlit "add_sat")).
{ apply(Ya8j no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_add_sat)One);[vm_compute;reflexivity|exact Yg5|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads))by(apply Ya8k;[exact Yg5|exact A]).
assert(B:@Y1y F(strlit "ceil32")).
{ apply(Ya8j(grant(strlit "add_sat")no_reads)_[(strlit "v",One)] (Yh guestFn_ceil32)One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)))by(apply Ya8k;assumption).
unfold arithmetic_reads;apply Ya8k;[exact E2|].
apply(Ya8j(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))_[(strlit "n",One)] (Yh guestFn_words_of)One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition YbSr:=grant(strlit "charge_gas")arithmetic_reads.
Lemma YbSs {F} ev rec tail cap:Yjf ev rec tail ->
@YbSk F ev rec tail cap YbSr.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold YbSr,grant in A.
destruct(decide _)as[<-|Other].
- exact(YbSm ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(YbSl ev rec tail cap(YbSq f A)vs b ls sh s t r L M Ch Run).
Qed.
End Q8V.

Module QaAP.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ Qa2j QcD.
Fixpoint precompile_target p(plan:pre_plan p)idx:option mlstring:=match plan with
|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p(plan:pre_plan p):bool:=match plan with Last q=>Ylx no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End QaAP.

Module QaAQ.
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
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Import asm.
Import Qx3 Qa1N Qa1O QaP Qa0I QbL Qa1P Qjm Qab Qc9 QtP Qa0Y QpD.
Definition outer_step(p:prog 64):=match p with Seq(Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit(p:prog 64) :option(prog 64) :=match p with
|While _ b=>if outer_step b then Some p else outer_visit b
|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit(Yh guestFn_divmnu)with Some p=>p|_=>panLang.Skip end.
Definition YbSt:=match outer_loop with While _(Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape:outer_loop=While(positive_guard(strlit "j")) (Seq(YwU(strlit "j"))YbSt).
Proof. reflexivity. Qed.


Definition YbSu n:=1+(YI(YwU(strlit "j"))+declaration_work YbSt n).
Lemma YbSv {F} n:Yb4g=Some n ->
@Ycm F YI(Seq(YwU(strlit "j"))YbSt) (YbSu n).
Proof.
intros Price s r t k M E ok W.
refine(YsB s _ _(YI(YwU(strlit "j")))_ _ _ r t k E ok W).
- intros out fin v;apply(Ye6 _ YaIt(YwU(strlit "j"))_ eq_refl s out fin v M).
- intros u Run;apply YVP.
pose proof(YQ _ _ _ _ Run M)as U.
cbn[YbSt outer_loop outer_visit outer_step Yh guestFn_divmnu body after_declarations];
intros a _ b _ c _ q _ rh _.
intros out fin v;apply(Yb4i n Price(set_var(strlit "rhat")rh(set_var(strlit "qhat")q(set_var(strlit "ujn2")c(set_var(strlit "ujn1")b(set_var(strlit "ujn")a u)))))out fin v U).
Qed.
Definition YbSw g p:=if outer_step p then option_map(fun n=>
(YI(While g p)+YbSu n)*YaIu)Yb4g
else division_loop_extra 2 g p.
Definition YbSx:=normal_quote_using YbSw YaIs(Yh guestFn_divmnu).
Lemma YbSy {F} extra:
YbSw(positive_guard(strlit "j")) (Seq(YwU(strlit "j"))YbSt)=Some extra ->
@Ycm F YI outer_loop(YI outer_loop+extra).
Proof.
unfold YbSw;change(outer_step(Seq(YwU(strlit "j"))YbSt))with true.
destruct Yb4g as[n|]eqn:Price;[intros[= <-]|discriminate].
rewrite outer_shape;apply YaIw;[reflexivity|apply YbSv,Price].
Qed.
Lemma YbSz {F}:@loop_obligations YbSw F(Yh guestFn_divmnu).
Proof.
cbv[Yh guestFn_divmnu body];cbn[loop_obligations];repeat split.
all:first[exact(@YbSy F)|unfold YbSw;apply YaIx;[division_obligations|division_iterations]].
Qed.
Theorem YbT0 {F} n:YbSx=Some n ->
@Ycm F YI(Yh guestFn_divmnu)n.
Proof. apply YBe;[apply YaIt|apply YbSz]. Qed.
Example revised_divider_checked:
YbSx=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.



Import QcV Qqt QoW Qbm.
Definition YbT1:Yox:=FEMPTY|+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma YbT2 {F}:@Yds F(YaX YbT1).
Proof.
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
refine(@YmM F _ _ _ _ _ _ _ D(YbT0 _ revised_divider_checked)).
intros f args p sh n L Q;apply(YaK2 _ _ _ _ _ L);unfold YaX in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition YbT3:=map strlit["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition YbT4:=List.fold_left YaK6 YbT3 YbT1.
Lemma YbT5 {F}:@Yds F(YaX YbT4).
Proof.
unfold YbT4;generalize(@YbT2 F);generalize YbT1;induction YbT3 as[|f rest IH];intros m S;[exact S|apply IH,YaK8,S].
Qed.
End QaAQ.

Module QaAR.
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
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Import asm.
Import Qx3 Qa1N Qa1O QaP Qa0I QbL Qa1P Qjm Qab Qc9 QtP Qa0Y QpD QaAQ QB0 Qa5t.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add[Op Sub[local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition YbT6:prog 64:=Assign Local(strlit "j")count_expr.
Definition YbT7 {F} (s:state 64 F) (m n:word 64):=
mapped s/\ Ya s(strlit "m")m/\ Ya s(strlit "n")n.
Definition YbT8 {F} (p:prog 64)m n price:=forall s:state 64 F,YbT7 s m n ->Qc9.YbL s p price.

Lemma YbT9 {F} (s t:state 64 F)m n:
Ya s(strlit "m")m ->Ya s(strlit "n")n ->
evaluate(YbT6,s)=(None,t) ->Ya t(strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct(YcX _ _ _ _ E)as(x&X& ->).
cbn[count_expr local_arg eval extra.OPT_MMAP]in X;rewrite M,Nw in X.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x)in X;rewrite(proj1 WORD_ADD_0)in X;injection X as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value(m n:word 64):w2n n<=w2n m ->w2n m+1<dimword 64 ->
w2n((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616)in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by(apply WORD_LS;exact A).
change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[reflexivity|change(w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition YbTA m n:=YI outer_loop+
(YI outer_loop+YbSu 1752440687144141325498)*(m-n+1).
Lemma YbTB {F} (s t:state 64 F)m n:
YbT7 s m n ->w2n n<=w2n m ->w2n m+1<dimword 64 ->evaluate(YbT6,s)=(None,t) ->
Qc9.YbL t outer_loop(YbTA(w2n m) (w2n n)).
Proof.
intros(Map&M&Nw)A B Init;pose proof(YbT9 s t m n M Nw Init)as J.
intros r z k Run NT W;unfold YbTA;rewrite outer_shape in*.
rewrite<-(count_value m n A B),<-(Yv9 w2n _ _ _ J).
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=Yuv w2n st(strlit "j")) (YbSu 1752440687144141325498));
[|exact(conj(YQ _ _ _ _ Init Map)eq_refl)|exact Run|exact NT|exact W].
intros st j v res u[S ->]G nz clk Step ok;split.
- intros h H;exact(YbSv _ region_price_checked(dec_clock st)res u h S Step ok H).
- destruct(Ya7Z _ _ _ G nz)as(w&Slot&Pos).
rewrite(Yv9 _ _ _ _ Slot);destruct res as[res|];[destruct res|];try exact Pos.
all:pose proof(Ya7e(strlit "j")YbSt(dec_clock st)u w _ eq_refl Slot Step ltac:(auto))as After;
exists(Yuv w2n u(strlit "j"));split;
[rewrite(Yv9 _ _ _ _ After),word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]
|split;[exact(YQ _ _ _ _ Step S)|reflexivity]].
Qed.

Definition YbTC:=normal_quote_using(division_loop_extra 2)YaIs.
Definition YbTD(p:prog 64):=match p with Seq _(Seq(While _ b)_)=>outer_step b|_=>false end.
Definition YbTE:=match Yh guestFn_divmnu with
|Dec _ _ _(Dec _ _ _(Seq _ long))=>
let fix tail(p:prog 64):=if YbTD p then match p with Seq _(Seq _ b)=>b|_=>panLang.Skip end
else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long
|_=>panLang.Skip end.
Definition YbTF:=Seq YbT6(Seq outer_loop YbTE).
Definition start_price m n tail:=1+(YI YbT6+(1+(YbTA m n+tail))).
Lemma YbTG {F} m n tail:w2n n<=w2n m ->w2n m+1<dimword 64 ->
@Ycm F YI YbTE tail -> @YbT8 F YbTF m n(start_price(w2n m) (w2n n)tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as(M&A&B);apply YsB.
- intros r t k;apply(Ye6 _ YaIt YbT6 _ eq_refl s r t k M).
- intros u E;apply YsB.
+exact(YbTB s u m n(conj M(conj A B))Le Cap E).
+intros z L r t k;apply(Tail z r t k(YQ _ _ _ _ L(YQ _ _ _ _ E M))).
Qed.
Definition YbTH k:=negb(bool_decide(k=strlit "m") ||bool_decide(k=strlit "n")).
Lemma YbTI {F} (s t:state 64 F)k v m n:YbTH k=true ->YbT7 s m n ->mapped t ->
YbT7(set_var k v(set_locals(locals s)t))m n.
Proof.
intros Good(Map&A&B)Mt;split;[exact Mt|].
unfold YbTH in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[Km Kn].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct(decide _)as[Same|Diff];try assumption;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in*;discriminate.
Qed.
Lemma YbTJ {F} p tail m n a b:
framed(strlit "m")p=true ->framed(strlit "n")p=true ->
@Ycm F YI p a -> @YbT8 F tail m n b ->
@YbT8 F(Seq p tail)m n(1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s(M&A&B);apply YsB.
- intros r t k;exact(Paid s r t k M).
- intros u E;apply Tail;split;[exact(YQ _ _ _ _ E M)|].
unfold Ya;rewrite(Ybk _ _ Mfr _ _ _ E Logic.I),(Ybk _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma YbTK {F} k sh e tail m n b:
YbTH k=true -> @YbT8 F tail m n b ->
@YbT8 F(Dec k sh e tail)m n(YI(Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine(YqP _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact(YbTI s s k v m n Fresh Inputs(proj1 Inputs)).
Qed.
Lemma YbTL {F} k sh f args tail m n a b:
YbTH k=true ->YaIs f=Some a -> @YbT8 F tail m n b ->
@YbT8 F(DecCall k sh f args tail)m n(YI(DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply(YavW _ _ _ _ _ a b s(fun _=>True));[exact(proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact(YaIt _ _ _ _ _ L Price(set_locals ls(dec_clock s))r t h(proj1 Inputs)).
- intros u v Map _;apply Tail;exact(YbTI s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n(p:prog 64):option N:=
if YbTD p then option_map(start_price m n) (YbTC YbTE)else
match p with
|Seq a b=>YjB 1(Yp7(YbTC a) (packed_quote m n b))
|Dec _ _ _ b=>YjB(YI p) (packed_quote m n b)
|DecCall _ _ f _ b=>YjB(YI p) (Yp7(YaIs f) (packed_quote m n b))
|_=>None end.

Fixpoint spine_checks {F} (p:prog 64) :Prop:=
if YbTD p then p=YbTF/\ @loop_obligations(division_loop_extra 2)F YbTE else
match p with
|Seq a b=>framed(strlit "m")a=true/\ framed(strlit "n")a=true/\
@loop_obligations(division_loop_extra 2)F a/\ @spine_checks F b
|Dec k _ _ b|DecCall k _ _ _ b=>YbTH k=true/\ @spine_checks F b
|_=>False end.
Lemma YbTM {F} m n p price:w2n n<=w2n m ->w2n m+1<dimword 64 ->
@spine_checks F p ->packed_quote(w2n m) (w2n n)p=Some price -> @YbT8 F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn[spine_checks]in C;cbn[packed_quote]in Q;
match type of C with context[if YbTD ?cmd then _ else _]=>destruct(YbTD cmd)eqn:Mark end;
try solve[destruct C as(Eq&Checks);rewrite Eq;
destruct(YbTC YbTE)as[b|]eqn:T;[injection Q as<-|discriminate];
apply YbTG;[exact Le|exact Cap|exact(YBe _ _ YaIt _ _ Checks T)]];try contradiction.
- destruct C as(Fresh&Chk);destruct(packed_quote _ _ p)as[b|]eqn:B;[injection Q as<-|discriminate].
apply YbTK;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as(M&Nw&Chk&Rest);destruct(YbTC p1)as[a|]eqn:A,(packed_quote _ _ p2)as[b|]eqn:B;try discriminate.
injection Q as<-;apply YbTJ;[exact M|exact Nw|exact(YBe _ _ YaIt _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as(Fresh&Rest);match type of Q with context[YaIs ?f]=>destruct(YaIs f)as[a|]eqn:A end;destruct(packed_quote _ _ p)as[b|]eqn:B;try discriminate.
injection Q as<-;apply YbTL;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma YbTN {F}:@spine_checks F(Yh guestFn_divmnu).
Proof.
cbv[Yh guestFn_divmnu body];cbn[spine_checks YbTD outer_step];repeat split;
first[reflexivity|division_obligations|unfold YbTE;cbn[Yh guestFn_divmnu body YbTD outer_step];division_obligations].
Qed.

Definition YbTO:list N:=[0;1;2;3;4;5;6;7;8].
Lemma YbTP n:n<=8 ->List.In n YbTO.
Proof. cbn[YbTO List.In];lia. Qed.
Definition YbTQ:=39660499759751141272831.
Definition YbTR:=forallb(fun m=>forallb(fun n=>if n<=?m then
match packed_quote m n(Yh guestFn_divmnu)with Some price=>price<=?YbTQ|_=>false end
else true)YbTO)YbTO.
Example packed_prices_checked:YbTR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbTS {F} (s:state 64 F)m n:
YbT7 s m n ->w2n n<=w2n m ->w2n m<=8 ->
Qc9.YbL s(Yh guestFn_divmnu)YbTQ.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold YbTR in Check.
apply forallb_forall with(x:=w2n m)in Check;[|apply YbTP;lia].
apply forallb_forall with(x:=w2n n)in Check;[|apply YbTP;lia].
rewrite(proj2(N.leb_le _ _)Le)in Check.
destruct(packed_quote _ _ _)as[p|]eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof(YbTM m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia)YbTN Price s Inputs r t k E NT W);lia.
Qed.

Import QJ.
End QaAR.

Module QGg.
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
Import QnN Qdl QU QN QBt QA7 Qa1M QbS Qc2 QbW Qat QT QQ QfG Qnn QaE.
Open Scope N_scope.

Import asm.
Import Qx3 Qa1N Qa1O QaP Qa0I QbL Qa1P Qjm Qab Qc9 QtP Qa0Y QpD QaAQ QB0 Qa5t QaAR Qyo QJ QHb Qc7 QcV.
Local Opaque evaluate Yi.
Lemma YbTT {F} (s:state 64 F)key sh f args tail a b:
(forall p ls rt,entry_call s f args p ls rt ->
let entry:=set_locals ls(dec_clock s)in
Qc9.YbL entry p a/\
forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->
Qc9.YbL(set_var key value(set_locals(locals s)mid))tail b) ->
Qc9.YbL s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite Ybb in W;cbn[work_layer]in W;unfold Yih in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args pc ls rt)by(exists vs;auto).
destruct(Paid pc ls rt Entry)as(Body&Tail).
set(st:=set_locals ls(dec_clock s))in*;destruct(evaluate(pc,st))as[out u]eqn:R.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI pc st)as(j&J);rewrite J in W.
pose proof(Body _ _ _ R Ok J)as BP;destruct out as[exit|];[destruct exit|];try solve[injection W as<-;lia].
destruct(_&&_)%bool;[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry]=>set(next:=entry)in*end.
destruct(YaN YI tail next)as(h&H);rewrite H in W.
destruct(evaluate(tail,next))as[res z]eqn:T;injection E as<- _.
pose proof(Tail _ _ eq_refl _ _ _ T Nt H);injection W as<-;lia.
Qed.
Definition YbTU k ptr len p a b:=YI(Yaza k ptr len p)+(a+b).
Lemma YbTV {F} (s:state 64 F)key ptr len p(count:word 64)b:
mapped s ->eval s len=Some(ValWord count) ->w2n count<=8 ->
(forall(mid:state 64 F)w,mapped mid ->w2n w<=w2n count ->
Qc9.YbL(set_var(strlit key)(ValWord w)(set_locals(locals s)mid))p b) ->
Qc9.YbL s(Yaza key ptr len p) (YbTU key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply YbTT;intros pc ls rt Entry st.
destruct(YazZ s _ _ _ _ _ _(proj1 M)Read Entry)as(-> &Slot).
split;[intros r t k E ok W;pose proof(YazY st t count r k Slot E ok W);lia|].
intros v u E;destruct(YazX st u count v Slot E)as(w& -> &B);apply Tail;[exact(YQ _ st u _ E M)|exact B].
Qed.
Definition YbTW {F} (s:state 64 F) (mm n:word 64):=mapped s/\ Ya s(strlit "mm")mm/\ Ya s(strlit "n")n.
Lemma YbTX {F} (s:state 64 F)mm n:
YbTW s mm n ->w2n n<=w2n mm ->w2n mm<=8 ->
Qc9.YbL s YXd(YI YXd+YbTQ).
Proof.
intros(Map&MM&Nw)Le Cap;apply YaXD;intros vs pc ls rt A L.
destruct(Yazi s n mm vs Nw MM A)as(q&r&u&v& ->).
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yazh,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ D L)as(-> &DM&DN).
exact(YbTS(set_locals ls(dec_clock s))mm n(conj Map(conj DM DN))Le Cap).
Qed.

Definition wrapper_quote:=YdJ(YaX YbT4).
Definition YbTY:=match scan_suffix with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition YbTZ:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition YbTa:=match division_tail with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Example YaO1:scan_suffix=Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq YbTY(Seq shorter(Seq YbTZ(Seq YbTa(Seq YXd Yazg))))).
Proof. reflexivity. Qed.
Lemma YbTb {F} p(s t:state 64 F)mm n:framed(strlit "mm")p=true ->framed(strlit "n")p=true ->
YbTW s mm n ->evaluate(p,s)=(None,t) ->YbTW t mm n.
Proof.
intros A B(Map&M&Nw)E;split;[exact(YQ _ _ _ _ E Map)|].
unfold Ya;rewrite(Ybk _ _ A _ _ _ E Logic.I),(Ybk _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma YbTc {F} (s:state 64 F)p k:wrapper_quote p=Some k ->mapped s ->Qc9.YbL s p k.
Proof. intros Q M r t h;exact(Ye6 _ YbT5 _ _ Q s r t h M). Qed.
Lemma YbTd {F} (s t:state 64 F)mm n:YbTW s mm n ->
evaluate(shorter,s)=(None,t) ->t=s/\ w2n n<=w2n mm.
Proof.
intros(_&M&Nw)E;rewrite evaluate_eqn in E;cbn[shorter evaluate_body below local_arg eval]in E;rewrite M,Nw in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n mm) (w2n n)).
- change(evaluate(panLang.Call None(strlit "digits_to_u256") [local_arg "u"],s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[o|]z];[destruct o|];try discriminate;destruct(negb _)in E;discriminate.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto.
Qed.
Definition YbTe:=1+((YI YXd+YbTQ)+46).
Definition YbTf:=1+(2+(1+(132+YbTe))).
Definition YbTg:=2+(1+(260+(1+(50+YbTf)))).
Local Opaque YbTQ YbT4.
Lemma YbTh {F} (s:state 64 F)mm n:
YbTW s mm n ->w2n mm<=8 ->Qc9.YbL s scan_suffix YbTg.
Proof.
intros(Map&M&Nw)Cap;rewrite YaO1;intros r t k E NT W;refine(YqP _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set(u:=set_var(strlit "i")v s).
assert(U:YbTW u mm n)by(split;[exact Map|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine(YsB u _ _ 260 _(YbTc u YbTY 260 eq_refl Map)_ out rstate cost).
intros z Q;pose proof(YbTb YbTY u z mm n eq_refl eq_refl U Q)as Z.
apply(YsB z _ _ 50 YbTf(YbTc z shorter 50 eq_refl(proj1 Z))).
intros zz Fall;destruct(YbTd z zz mm n Z Fall)as(-> &Le).
apply(YsB z _ _ 2 _(YbTc z YbTZ 2 eq_refl(proj1 Z))).
intros y Reset;pose proof(YbTb YbTZ z y mm n eq_refl eq_refl Z Reset)as Y.
apply(YsB y _ _ 132 YbTe(YbTc y YbTa 132 eq_refl(proj1 Y))).
intros w Clear;pose proof(YbTb YbTa y w mm n eq_refl eq_refl Y Clear)as I.
apply(YsB w _ _ _ 46(YbTX w mm n I Le Cap)).
intros fin Divide;exact(YbTc fin Yazg 46 eq_refl(YQ _ _ _ _ Divide(proj1 I))).
Qed.
Definition pair_price:=YbTU "n" "v" (panLang.Const(n2w 8))
(Yaza "mm" "u" (local_arg "m")scan_suffix)183
(YbTU "mm" "u" (local_arg "m")scan_suffix 183 YbTg).
Lemma YbTi {F} (s:state 64 F)m:mapped s ->Ya s(strlit "m")m ->w2n m<=8 ->
Qc9.YbL s Yazb pair_price.
Proof.
intros Map M Cap;apply(YbTV s _ _ _ _(n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set(u:=set_var(strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert(Read:eval u(local_arg "m")=Some(ValWord m))by
(unfold u,local_arg;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply(YbTV u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply(YbTh _ mm n);[|lia].
split;[exact Mz|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition YbTj:prog 64:=panLang.Call(Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].


Definition YbTk:=declaration_work scan_body(1+(75+pair_price)).
Lemma YbTl {F} (s:state 64 F)m:mapped s ->Ya s(strlit "m")m ->w2n m<=8 ->
Qc9.YbL s scan_body YbTk.
Proof.
intros Map M Cap;apply YVP.
cbn[scan_body Yh guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set(u:=set_var(strlit "v")v(set_var(strlit "r")r(set_var(strlit "q")q s))).
apply(YsB u YbTj Yazb 75 pair_price(YbTc u YbTj 75 eq_refl Map)).
intros z Run;apply(YbTi z m(YQ _ _ _ _ Run(Map:mapped u)));[|exact Cap].
unfold Ya;rewrite(Ybk(strlit "m")YbTj eq_refl _ _ _ Run Logic.I).
unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.

Import Qqt Qbm.
Definition YbTm(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote(p:prog 64) :option N:=
match p with
|Seq a b=>YjB 1(Yp7(wrapper_quote a) (u256_quote b))
|Dec _ _ _ b=>YjB(YI p) (u256_quote b)
|DecCall _ _ f _ b=>YjB(YI p)
(if YbTm p then Yp7(Some YbTk) (wrapper_quote b)
else Yp7(YaX YbT4 f) (u256_quote b))
|_=>wrapper_quote p end.

Definition YbTn:FLOOKUP Yi(strlit "digits_divmod")=
Some(Yazj,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YbTo {F} key sh p b:wrapper_quote p=Some b ->
@Ycm F YI(DecCall key sh(strlit "digits_divmod")Yazl p)
(YI(DecCall key sh(strlit "digits_divmod")Yazl p)+(YbTk+b)).
Proof.
intros Tail s r t k M;refine(YbTT s _ _ _ _ _ _ _ _ r t k);intros pc ls rt(args&A&L&_)st.
destruct(Yazm s args A)as(u&d& ->);rewrite(proj1 M)in L.
destruct(Yazk _ _ _ _ _ _ _ _ YbTn L)as(-> &Len).
split;[exact(YbTl st(n2w 8)M Len ltac:(reflexivity))|].
intros v z E;apply YbTc;[exact Tail|exact(YQ _ st z _ E M)].
Qed.
Fixpoint literal_sites(p:prog 64):Prop:=match p with
|Seq _ b|Dec _ _ _ b=>literal_sites b
|DecCall _ _ f args b=>if YbTm p then f=strlit "digits_divmod" /\ args=Yazl else literal_sites b
|_=>True end.
Lemma YbTp {F} p n:literal_sites p ->u256_quote p=Some n -> @Ycm F YI p n.
Proof.
revert n;induction p;intros price Check Q;cbn[u256_quote]in Q;
try solve[apply Ye6 with(callee:=YaX YbT4);[exact YbT5|exact Q]].
- destruct(u256_quote p)as[n|]eqn:N;[injection Q as<-|discriminate].
intros st r t k M E NT W;refine(YqP _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact(IHp n Check eq_refl(set_var m v st)o u h M).
- destruct(wrapper_quote p1)as[a|]eqn:A,(u256_quote p2)as[b|]eqn:B;try discriminate.
injection Q as<-;intros st r t k M;refine(YsB st _ _ _ _(YbTc st p1 a A M)_ r t k).
intros u Run o fin h;exact(IHp2 b Check eq_refl u o fin h(YQ _ _ _ _ Run M)).
- cbn[literal_sites]in Check;destruct(YbTm _)eqn:Is in Check,Q.
+destruct Check as(-> & ->);destruct(wrapper_quote p)as[b|]eqn:B;[injection Q as<-|discriminate].
apply YbTo,B.
+destruct(YaX YbT4 m0)as[a|]eqn:A,(u256_quote p)as[b|]eqn:B;try discriminate Q.
injection Q as<-;intros st r t k M;refine(YavW _ _ _ _ _ a b st(fun _=>True)M _ _ r t k).
*intros ps pc rt ls D;split;[|auto];intros o u h;exact(YbT5 _ _ _ _ _ D A(set_locals ls(dec_clock st))o u h M).
*intros u v Map _ o fin h;exact(IHp b Check eq_refl(set_var m v(set_locals(locals st)u))o fin h Map).
Qed.
Definition YbTq:=u256_quote(Yh guestFn_u256_divmod).
Example u256_sites_checked:literal_sites(Yh guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition YbTr:Yox:=FEMPTY|+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:YbTq=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition YbTs:=List.fold_left YaK6 YbT3 YbTr.
Lemma YbTt {F}:@Yds F(YaX YbTs).
Proof.
assert(D:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
assert(Seed:@Yds F(YaX YbTr)).
{ refine(@YmM F _ _ _ _ _ _ _ D(YbTp _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply(YaK2 _ _ _ _ _ L);unfold YaX in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold YbTs;generalize Seed;generalize YbTr;induction YbT3 as[|f rest IH];intros table Env;[exact Env|apply IH,YaK8,Env].
Qed.
End QGg.

Module QD8.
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
Import Qgw QeV QY QiG QaZ Qak Qa6 Qc0 QU QN QT QxS Qaw Qsg Qbm QcV QGg QaAQ QaE Qat QQ Qtw QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.



Definition YbTu:=Comb[One;One;One;One].
Lemma YE2:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,YbTu)).
Proof. vm_compute;reflexivity. Qed.

Definition YbTv(p:prog 64):=match YaTE p with Some(exist _(w,_)_)=>Some w|None=>None end.


Fixpoint stack_debit(p:prog 64) :option(word 64):=match p with
|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then stack_debit q else None
|Seq _ _=>YbTv p|_=>None end.














Definition YbTw(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=
match YaTC leaf with Some(exist _ f _)=>
match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end|_=>None end.




Local Opaque Ygc dispatcher YbTw.
End QD8.

Module Qqi.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba Qjv QBW QBX Qbe QFt QGd QjQ Qye QJ QQ QiN QQa Qa63 QTw QCC QUl QbF QGx.
Import alignment.

Import Parameters SourceSemantics.
Import QZ Qap QbY Qd3 Qbn.
Lemma YbTx parent prev rest floor:
Yjf parent prev rest ->floor<=w2n prev ->
YVG((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros((Lo&Hi&Al) &Below&Tail)Low;change(w2n parent+280<=2965299200)in Hi.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros f[<-|In].
- split;cbn[fst snd];intros i I.
+assert(i<=192)by(cbn[YaxW List.In]in I;intuition lia);rewrite Yq by lia;lia.
+assert(i<=40)by(cbn[YaxV List.In]in I;intuition lia);rewrite Yq by lia;lia.
- refine(Yayb _ _ _ _ Tail f In);intros a[_ H];lia.
Qed.
End Qqi.

Module QdL.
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
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QZ Qii QVz QaK Qap QjK QbF Qt7 QaG Qag Qaw.

Import Qqi Qdd.
Definition Ylw(lo size:N) (a:word 64):=w2n a<lo \/lo+size<=w2n a.
Lemma YbTy(ws:list(word_lab 64))addr dom m m':
w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->
forall a,Ylw(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m Room E a Out;cbn[mem_stores]in E;[injection E as<-;reflexivity|].
cbn[List.length]in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8)by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply Yq;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia)E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[unfold Ylw in Out;lia|reflexivity]|unfold Ylw in*;rewrite Next;lia].
Qed.
Lemma YLh {F} a e(s t:state 64 F)r dst size:
eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 ->
(forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->
evaluate(Store a e,s)=(r,t) ->globals t=globals s/\
(forall x,Ylw(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s e)as[v|]eqn:V in E;[|injection E as _<-;auto].
cbn[ValWord]in E;destruct(mem_stores _ _ _ _)as[mem|]eqn:Write in E;injection E as _<-;[|auto].
split;[reflexivity|intros x Out];apply(YbTy(flatten v)dst(memaddrs s) (memory s)mem ltac:(pose proof(Width v V);lia)Write);unfold Ylw in*;pose proof(Width v V);lia.
Qed.
Definition YbTz ev rec tail(base:word 64)count:=
w2n base+32*count<dimword 64/\YVG((ev,rec)::tail) (Ylw(w2n base)(32*count)).
Lemma YbU0 {F} (s t:state 64 F)ev rec tail(base dst:word 64)count i a e r:
YaK s ev rec tail ->YbTz ev rec tail base count ->
i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Store a e,s)=(r,t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch) (Room&Cells)Range Addr A Width E.
destruct(YLh a e s t r dst 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)E)as(G&Write).
assert(Safe:forall x,Ylw(w2n base)(32*count)x ->memory t x=memory s x)by(intros x H;apply Write;unfold Ylw in*;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(Y6o _ _ _ _ Cells Safe)].
exact(Yaxa _ _ _ _ _ _ Ch(fun f I=>proj2(Cells f I))Safe).
Qed.
End QdL.

Module QaAS.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0.
Definition YbU1:list N:=[0;16;120;128].
Lemma YbU2 i:List.In i YbU1 ->i<280/\~List.In i YaxW.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];split;cbn[YaxW List.In];intuition lia. Qed.
Definition YbU3:=grant(strlit "pc_add")YbSr.
Lemma YbU4 {F} ev rec tail cap:Yjf ev rec tail ->@YbSk F ev rec tail cap YbU3.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold YbU3,grant in A;destruct(decide _)as[<-|Other].
- assert(Fn:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Q:cap_check YbSr[]YbU1(Yh guestFn_pc_add)=true)by(vm_compute;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>exact(YbSp ev rec tail cap YbSr YbU1 Place YbU2(YbSs _ _ _ _ Place)_[]Q st t r M(fun k In=>False_rect _ In) (YbSj _ _ _ _ s st eq_refl Ch)Run)end.
- exact(YbSs _ _ _ _ Place _ _ _ _ _ _ _ _ A L M Ch Run).
Qed.
Lemma YbU5 {F} (s t:state 64 F)ev rec tail ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place Run;destruct(Yj s ev 16)as[sp]eqn:Cell.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycf _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YEq s t ev sp ret(proj1 Ch) (YeI s ev 16 sp(proj1 Ch)D Cell)Run)as(G&_&Writes).
exact(YbSd s t ev rec tail 16 Ch Place ltac:(lia)ltac:(cbn[YaxW List.In];intuition lia)G Writes).
Qed.
Definition YbU6 p:=match YaTE p with
|Some(exist _(w,q)_)=>if cap_check YbU3[]YbU1 q then Some w else None|None=>None end.
Fixpoint paid_body(p:prog 64):option(word 64):=match p with
|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then paid_body q else None
|Seq _ _=>YbU6 p|_=>None end.
Theorem YbU7 {F} p w:paid_body p=Some w ->forall(s t:state 64 F)ev rec tail ret,
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->YaK t ev rec tail/\
Ygz t((ev,rec)::tail)+w2n w<=Ygz s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Run;try discriminate Q.
- change(YbU6(Seq p1 p2)=Some w)in Q;unfold YbU6 in Q.
destruct(YaTE(Seq p1 p2))as[[[amount q]Shape]|]eqn:S in Q;[|discriminate Q].
destruct(cap_check YbU3[]YbU1 q)eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;destruct(YaSy _ _ _ _ _ q start fin ret(proj1 M) (YaTF w)Run)as(val&paid&Pay&Rest).
lazymatch type of Pay with evaluate(_,?st)=_=>destruct(Yr7 start st _ _ _ eq_refl Ch)as(Ce&Before);
destruct(YbNA st paid ev rec tail w val M Ce Place eq_refl Pay)as(Cp&Debit)end.
set(cap:=Ygz paid((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(YbSp ev rec tail cap YbU3 YbU1 Place YbU2(YbU4 _ _ _ _ Place)_[]Check st fin _(YQ _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (YbSj _ _ _ _ paid st eq_refl(conj Cp(N.le_refl cap)))Rest)as(Cf&End)end.
unfold cap in End;split;[exact Cf|lia].
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then paid_body p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&L&Pop&End& ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YE2 L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Yr7 start st _ _ _ eq_refl Ch)as(Cs&Initial);
destruct(YbU5 st z ev rec tail _ M Cs Place Pop)as(Cz&After)end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(Yr7 z st _ _ _ eq_refl Cz)as(Ce&Enter);
destruct(IHp Q st u ev rec tail _(YQ _ _ _ _ Pop M)Ce Place End)as(Cu&Paid)end.
lazymatch goal with|-YaK ?last _ _ _/\ _=>destruct(Yr7 u last _ _ _ eq_refl Cu)as(Cf&Final);split;[exact Cf|lia]end.
Qed.
End QaAS.
