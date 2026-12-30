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
Module Qa9S.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QZ Qih QWG QaG QaL Qah Qap QjU QbD.
Lemma YbNE {F} a e(s:state 64 F)p w:eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Addr,V;cbn[ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _)as[In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem YbNF {F} (s t:state 64 F)ev amount r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->evaluate(Yi guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/Yy t=Yy s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i[64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycg _ _ _ M Frame);destruct I as[<-|[<-|[]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeI s ev 64 reg Ev(D _(or_introl eq_refl))R)as Read.
rewrite evaluate_eqn in E;cbn[Yi guestFn_charge_gas body evaluate_body]in E;change(eval s(Ya9(strlit "ev")64)=Some(ValWord reg))in Read;unfold Ya9,Yfs in Read;rewrite Read in E.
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
destruct(YbNE _ _ entry _ _(YdC entry _ ev 64 Ev)Diff(D _(or_introl eq_refl)))as(u&Put).
unfold Yfs in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(Ybl _ _ _ _ Put)as(Loc&Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Glob;exact Ev).
assert(Au:Ya u(strlit "amount")amount)by(unfold Ya;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(YbK _ _ _ _ _ _(YdC entry _ ev 64 Ev)Diff Put)as(_&_&Other).
assert(Pu:Yj u ev 184=panSem.Word spent)by(unfold Yj;rewrite Other by frame_offsets;exact P).
pose proof(YaL6 u _ _ _ _(YeI u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount)))as Sum.
destruct(YbNE _ _ u _ _(YdC u _ ev 184 Eu)Sum Du)as(v&Add).
unfold QhO.Ygp,Ya9,Yfs in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true)by reflexivity;rewrite B in E end;injection E as<- _;eauto.
Qed.
Import Qui.
Theorem YbNG {F} (s t:state 64 F)ev rec tail amount r:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Ya s(strlit "amount")amount ->evaluate(Yi guestFn_charge_gas,s)=(r,t) ->YaM t ev rec tail/\
Ygt t((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(YbNF s t ev amount r M(proj1 Place) (proj1 Ch)Amt Run)as[(v& ->)|[(tag&err& ->)|Same]].
- exact(YbNB s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(YbND _ _ _ _(proj1 M)Run)as Same.
destruct(Ysm _ _ _ _ _ Same Ch)as(Ct&Eq);split;[exact Ct|lia].
- destruct r as[res|];[destruct res|];try solve[destruct(Ysm _ _ _ _ _ Same Ch)as(Ct&Eq);split;[exact Ct|lia]].
exact(YbNB s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qa9S.
Module Qa9T.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU.
Definition YbNH(p:prog 64):=keeps_key(strlit "cur_cont")Ymw p&&Ypt p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached QG.entry_call start p s ->YbMB start s ->YbMX p=false ->YbMa start s p.
Definition YbNI {F}(start:state 64 F)site f args:=forall s p ls rt,reached QG.entry_call start site s ->YbMB start s ->QJ.entry_call s f args p ls rt ->YbMX p=false ->YbMa start(set_locals ls(dec_clock s))p.
End Qa9T.
Module Qa9U.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T.
Inductive launch_plan:=Unsupported|Both(left right:launch_plan) |ProtectPhrase(p:prog 64)
|ProtectCallee(site:prog 64)(f:mlstring)(args:list(exp 64)) |EnterCallee(site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition YbNJ site f args:=if Ymw f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=if YbNH p then ProtectPhrase p else match p with|Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b)
|Dec _ _ _ b=>analyze_launch b|DecCall _ _ f args b=>Both(YbNJ p f args)(analyze_launch b)
|panLang.Call(Some(dst,None))f args=>if local_destination dst then YbNJ p f args else Unsupported|_=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with|Unsupported=>False|Both l r=>launch_requirements start l/\launch_requirements start r|ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>YbNI start site f args|EnterCallee site f args=>YN site f args ->YbMb start site f args end.
Fixpoint permitted_launch(allows:mlstring->bool)(plan:launch_plan):bool:=match plan with|Unsupported=>false|Both l r=>permitted_launch allows l&&permitted_launch allows r|ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U.
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with|Both l r=>spatial_launch_sites start l/\spatial_launch_sites start r|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>YbNI start site f args|_=>True end.
End Qa9V.
Module QXX.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Definition YY2 op:=match op:N with|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode"
|244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End QXX.
Module Qf1.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX.
Definition YbNK:=[guestFn_generic_call;guestFn_generic_create].
Definition YbNL:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].
Definition YbNM(d:decl 64):=match d with Function fd=>params fd|_=>[]end.
Definition YaA(op:N):decl 64:=match op with|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma YbNN op:YbMW op=true ->List.In(YaA op)YbNL/\
FLOOKUP Yh(YY2 op)=Some([],(Yi(YaA op),One)).
Proof.
unfold YbMW;rewrite existsb_exists;intros(x&In&Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold YaA,YbNL;cbn[List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque Yh guestAst YaA YbNK YbNL.
End Qf1.
Module QIO.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import QWG Qss.
Definition YbNO {F}(p:prog 64):=forall(s t:state 64 F)v,code s=Yh ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition YbNP {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->lookup_code(a:=64)Yh f vs=Some(p,(ls,rt)) ->@YbNO F p.
Fixpoint check_quiet(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>check_quiet allow a&&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k|DecCall _ _ f _ k=>allow f&&check_quiet allow k|panLang.Call(Some(_,Some(tag,(_,h))))_ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h|panLang.Call(Some(_,None))f _=>allow f|panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate Yh.
Theorem YbNQ {F} allow(env: @YbNP F allow)p:check_quiet allow p=true ->@YbNO F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(Qss.Yaz3 q eq_refl st t _ val E)end|exact(YbNC _ _ st t _ val E)].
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
End QIO.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import QWG Qss QIO.
Definition current_key:=strlit "cur_cont".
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
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY.
Lemma YbNR {F} tail(s t:state 64 F)child ret:code s=Yh ->Ya s(strlit "child")child ->evaluate(Seq YUW tail,s)=(Some(panSem.Return ret),t) ->exists(start last u:state 64 F)value,evaluate(Yi guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\
globals start=globals s/\ memory start=memory s/\ Ya start(strlit "child")child/\
globals u=globals last/\ memory u=memory last/\ locals u=locals s/\
evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(YUW,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn YUW)in E.
cbn[YUW evaluate_body extra.OPT_MMAP eval]in E;rewrite Child in E.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_error,One)))by(vm_compute;reflexivity).
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct(_&&_)%bool eqn:Shape in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yi guestFn_incorporate_child_on_error,_))as[[r|]last]eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct(negb _)eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals(locals s)last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn[YUW evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn[option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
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
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QJ QhO.
Lemma YbNS {F} tail(s t:state 64 F)ev reg reservoir spill rep ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s Y8u rep ->eval s(Ygp 64)=Some(ValWord reg) ->eval s(Ygp 72)=Some(ValWord reservoir) ->eval s(Ygp 192)=Some(ValWord spill) ->evaluate(YaLB tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\
memory u(ev+n2w 64)%w=panSem.Word(reg+rep)%w/\
memory u(ev+n2w 72)%w=panSem.Word(reservoir-rep)%w/\
memory u(ev+n2w 192)%w=panSem.Word(spill-rep)%w/\reached(YaLB tail)s tail u/\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Credit&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Debit&Tail').
destruct(YcO _ _ _ _ _ _ Tail')as(z&Clear&End).
assert(K:eval s YaL9=Some(ValWord rep))by exact Rep.
pose proof(YaL6 s _ _ _ _ R K)as A.
pose proof(YdC s _ ev 64 Ev)as P.
destruct(YbK _ _ _ _ _ _ P A Credit)as(_&C&First).
destruct(Ybl _ _ _ _ Credit)as(Lu&Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Ku:eval u YaL9=Some(ValWord rep))by(change(FLOOKUP(locals u)Y8u=Some(ValWord rep));rewrite Lu;exact Rep).
assert(Bu:eval u(Ygp 72)=Some(ValWord reservoir))by(eapply YaLD;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert(Su:eval u(Ygp 192)=Some(ValWord spill))by(eapply YaLD;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert(D:eval u(Op Sub[Ygp 72;YaL9])=Some(ValWord(reservoir-rep)%w))by(cbn[eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof(YdC u _ ev 72 Eu)as Q.
destruct(YbK _ _ _ _ _ _ Q D Debit)as(_&B' &Other).
destruct(Ybl _ _ _ _ Debit)as(Lv&Gv).
assert(Ev':FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Kv:eval v YaL9=Some(ValWord rep))by(change(FLOOKUP(locals v)Y8u=Some(ValWord rep));rewrite Lv;exact Ku).
assert(Sv:eval v(Ygp 192)=Some(ValWord spill))by(eapply YaLD;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert(D':eval v(Op Sub[Ygp 192;YaL9])=Some(ValWord(spill-rep)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct(YbK _ _ _ _ _ _(YdC v _ ev 192 Ev')D' Clear)as(_&S' &Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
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
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO Qf9 Qa9Y QJ Qaa.
Theorem YbNT {F} tail(s t:state 64 F)ev reg reservoir spill ret:FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->eval s(Ygp 64)=Some(ValWord reg) ->eval s(Ygp 72)=Some(ValWord reservoir) ->eval s(Ygp 192)=Some(ValWord spill) ->evaluate(YaLC tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)regular' reservoir' spill',evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t/\ code u=code t/\
memory u(ev+n2w 64)%w=panSem.Word regular' /\
memory u(ev+n2w 72)%w=panSem.Word reservoir' /\
memory u(ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir/\
w2n regular'+w2n spill'<=w2n reg+w2n spill/\reached(YaLC tail)s tail u/\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&last&Init&Body& ->).
change(eval s(Ygp 72)=Some x)in Init;rewrite B in Init;injection Init as<-.
set(entry:=set_var Y8u(ValWord reservoir)s)in*.
assert(Rep:Ya entry Y8u reservoir)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Ygp 192)YaL9)=Some(ValWord(if w2n spill<? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Ygp 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaL9)with(FLOOKUP(locals entry)Y8u);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Ygp 192)YaL9) (Assign Local Y8u(Ygp 192))panLang.Skip).
assert(At:reached(YaLC tail)s(Seq test(YaLB tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with|- ?conclusion=>assert(Post:forall(st:state 64 F)v,FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->Ya st Y8u v ->w2n v=N.min(w2n reservoir) (w2n spill) ->eval st(Ygp 64)=Some(ValWord reg) ->eval st(Ygp 72)=Some(ValWord reservoir) ->eval st(Ygp 192)=Some(ValWord spill) ->evaluate(YaLB tail,st)=(Some(panSem.Return ret),last) ->evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YbNS _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u&Tail&C&D&Z&Cut&Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YaLC tail)s tail u)by(eapply Yn;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(Yaxp reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill<? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Ygp 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var Y8u(ValWord spill)entry)spill);try eassumption;try lia.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local Y8u(Ygp 192),entry)=(None,set_var Y8u(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+reflexivity.
Qed.
End Qa9Z.
Module QLT.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY.
Import QcY Qa8 Qf9 QaG Qa9X Qa9Z QJ Qaa.
Definition YAZ(parent a:word 64):=forall i,List.In i[64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem YbNU {F} (s t:state 64 F)parent child ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->YaLH parent child ->
(forall i,List.In i YaLG ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->evaluate(Yi guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(YUJ,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\code u=Yh/\
spendable u parent<=spendable s parent+spendable s child/\
reached(Yi guestFn_incorporate_child_on_success)s YUJ u/\
(forall a,YAZ parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YbNR _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLI _ _ _ _ _ G Kid Sep Merge)as(Gl&Merged&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr&cr&P&Ch&Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb&cb&_&_&Bank).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaLF _ _ _ _ 192 Parent KidMid Add)as(ps&cs&PS&CS&Debt&Other).
destruct(Ybl _ _ _ _ Add)as(_&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite<-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YbNT YUJ w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)as(u&last&rr&rb&rs&R&Mem&Cu&Rr&_&Rs&_&_&Credit&Reach&Prefix).
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yj in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+unfold spendable,Ybj,Yj;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(Yaxp pr cr);pose proof(Yaxp ps cs);lia.
+rewrite success_merge_site;eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
*apply Dist;cbn;auto.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QLT.
Module QNY.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG Qac.
Lemma YbNV {F} root(start:state 64 F)key sh e q(s t:state 64 F)r:r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\Yl t=Yl u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma YbNW {F} where_ key e q(s t:state 64 F)r:r<>Error ->evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition Yfn {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem YbNX {F} (s t:state 64 F)child rec parent previous kind msg result:result<>Error ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->YiM s rec parent previous kind msg ->kind<>n2w 2 ->evaluate(Yi guestFn_finish_child,s)=(Some result,t) ->exists(u last:state 64 F),reached finish_body s Yd5 u/\FLOOKUP(globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous) /\
Ya u(strlit "child")child/\ Ya u(strlit "kind")kind/\
Ya u(strlit "msg")msg/\ Yl u=Yl(Yfn s parent previous) /\
evaluate(Yd5,u)=(Some result,last) /\ Yl last=Yl t/\
code u=code s/\ memaddrs u=memaddrs s/\
(forall flag,Yj s rec 64=panSem.Word flag ->Ya u(strlit "new_account_charged")flag).
Proof.
intros OK Rec Child(Parent&Prev&Kind&Msg)NotCreate E.
pose proof(reached_root finish_body s)as Path.
destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbNV _ _ _ _ _ _ _ _ _ ok site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YEC st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YEC st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YbNV _ _ _ _ _ _ _ _ _ OK Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\
Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
assert(Skip:eval entry(Cmp Equal(Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
assert(Pre:evaluate(Ycs,entry)=(None,entry)).
{ unfold Ycs;cbn[drop_declarations Yi guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with Ycs in Body';pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run Ycs rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(YbNW _ _ _ rest entry _ _ OK After)as(u&SetEv&Next);pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ SetEv))as V1 end.
rewrite evaluate_eqn in SetEv;cbn[evaluate_body eval]in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _)in SetEv;[injection SetEv as<-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(YbNW _ _ _ rest ps _ _ OK Next)as(d&SetRec&Dispatch);pose proof(reached_child _ _ _ _ _ _ V1(seq_right_run _ _ _ _ SetRec))as V2 end.
rewrite evaluate_eqn in SetRec;cbn[evaluate_body]in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e)as[v|]eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(YEC _ rec 8 previous v Re Prev Read)as ->.
destruct(is_valid_value _ _ _ _)in SetRec;[injection SetRec as<-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold Ya;cbn[set_kvar set_global set_globals locals];unfold entry;cbn[set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Refund flag W);reflexivity.
Qed.
End QNY.
Module Q6E.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG QNY Qac.
Lemma YbNY {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(YaXe _ _ _ _ _ _ _ E)as(x&u&X&B&End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End Q6E.
Module Qy7.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz QcY QmG Qa5x QbX.
Import Qv3 QJ Qaa Qbt.
Lemma YbNZ {F} root(start s:state 64 F)g p q:reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site(branch_run g p q s _ Test)). Qed.
Lemma YbNa {F} root(start s t:state 64 F)child r:code s=Yh ->Ya s(strlit "child")child ->reached root start Ydb s ->evaluate(Ydb,s)=(r,t) ->completed r ->reached root start(Yi guestFn_incorporate_child_on_success)(Yax0 s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn[Ydb evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)in Run;[destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run|];try(rewrite Z in Run);injection Run as<- <-;destruct Done as[H|[v H]];discriminate H. }
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists[ValWord child];split;[cbn[extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_&&_)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn[Ydb evaluate_body extra.OPT_MMAP eval]in Run;rewrite Ch in Run;cbn[option.OPTION_BIND Basics.compose]in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as<- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End Qy7.
Module QJv.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz QcY QmG Qa5x QbX.
Import Qv3 QJ Qaa Qbt Qcc Qag QbU Qjo Qbl.
Definition Yi7:=match Yd5 with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")Ymw Yi7=true.
Proof. vm_compute;reflexivity. Qed.
End QJv.
Module QGi.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO.
Import Qa61 QGh Qa60 QCp Qui.
Definition Y4F(f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None))f[arg].
Definition unary_entry {F}(s:state 64 F)param(w:word 64):=set_locals(FEMPTY|+ (param,ValWord w))(dec_clock s).
Lemma YVZ {F}(s t:state 64 F)f name arg w body:FLOOKUP(code s)f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->evaluate(Y4F f arg,s)=(None,t) ->exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn[Y4F evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND Basics.compose]in E.
unfold lookup_code in E;rewrite Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]last]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-];exists v,last;split;reflexivity.
Qed.
End QGi.
Module Qrq.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO.
Import Qa61 QGh Qa60 QCp Qui QGi Qpz.
Definition YpL:prog 64:=If(Cmp NotEqual(Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0)))
(Y4F(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600)))panLang.Skip.
Definition YjF:=match Yd5 with|Seq(If _ _(Seq(If _ yes _)_))_=>yes|_=>panLang.Skip end.
Definition Yz4:=match YjF with|Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yh0:=Y4F(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:YjF=Seq Yh0(Seq YUW(Seq YpL Yz4)).
Proof. reflexivity. Qed.
End Qrq.
Module QY0.
Import Qbt QJ Qag Qss QWG.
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
Fixpoint nonthrowing_loop_code(p:prog 64) :bool:=match p with|Seq a b|If _ a b=>nonthrowing_loop_code a&&nonthrowing_loop_code b|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b|Store _ _|StoreByte _ _=>true|_=>no_throw_leaf p end.
Lemma YbNb {F} (x:prog 64*state 64 F):nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH(q,u) (YMs _ _ _ _ Step)H tag err). }
clear IH;destruct p;try solve[exact(Yaz3 _ Q _ _ _ _ E)|exact(YbNC _ _ _ _ _ _ E)|discriminate Q].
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
Theorem YbNc {F} (s t:state 64 F)tag err:evaluate(Yi guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(YbNb(Yi guestFn_memcpy,s)eq_refl tag err t). Qed.
End QY0.
Module QqJ.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YDO {F}(p:prog 64):=forall(s t:state 64 F)x,code s=Yh ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma YbNd {F} p q:@YDO F p ->@YDO F q ->@YDO F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E)].
Qed.
Lemma YbNe {F} k sh e p:@YDO F p ->@YDO F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(P(set_var k v s)_ _ C B). Qed.
Lemma YbNf {F} g p q:@YDO F p ->@YDO F q ->@YDO F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma YbNg {F} g p:@YDO F p ->@YDO F(While g p).
Proof.
intros P s;remember(clock s)as fuel eqn:Z;revert s Z;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P(dec_clock s)_ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B)as Bound;change(clock u<=clock s-1)in Bound;exact(IH(clock u)ltac:(lia)u eq_refl t x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
Qed.
End QqJ.
Module QwG.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ.
Definition Y9w {F}(name:mlstring):=forall(args:list(panSem.v 64))p ls rt,lookup_code Yh name args=Some(p,(ls,rt)) ->@YDO F p.
Lemma YbNh {F} name k sh args tail:@Y9w F name ->@YDO F tail ->
@YDO F(DecCall k sh name args tail).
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
Lemma YbNi {F} name args dst:@Y9w F name ->@YDO F(panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
- injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
Lemma YbNj {F} name args:@Y9w F name ->@YDO F(panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _)in E;discriminate E].
injection E as -> ->_;exact(Fn _ _ _ _ L(set_locals ls(dec_clock s))_ _ C B).
Qed.
End QwG.
Module Qa9a.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ.
Lemma YbNk {F} tag e:tag<>strlit "EvmErr" ->@YDO F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_&&_)%bool in E;congruence. Qed.
Lemma YbNl {F} op a v:@YDO F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma YbNm {F} f a b c d:@YDO F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Qa9a.
Module Qkx.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ QwG Qa9a.
Fixpoint evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>evm_error_free allow a&&evm_error_free allow b|Dec _ _ _ q|While _ q=>evm_error_free allow q|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f|panLang.Call _ _ _=>false|DecCall _ _ f _ q=>allow f&&evm_error_free allow q|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true|_=>nonthrowing_loop_code p end.
Lemma YAt {F} allow: (forall f,allow f=true ->@Y9w F f) ->forall p,evm_error_free allow p=true ->@YDO F p.
Proof.
intros Env p;induction p;intro B;cbn[evm_error_free]in B.
all:try solve[intros s t err C;exact(YbNb(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply YbNe;auto|apply YbNg;auto|apply YbNl|apply YbNm].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNd;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNf;auto].
all:try solve[apply YbNk;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YbNh;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YbNi;auto|apply YbNj;auto].
Qed.
Fixpoint evm_safe_callee(fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP Yh name with|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma Ynd {F} fuel name:evm_safe_callee fuel name=true ->@Y9w F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yh name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exact(YAt _(fun f=>IH f)b H).
Qed.
End Qkx.
Module QyS.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ QwG Qkx Qv3 QmG Qpz Qrq QY.
Definition YoJ:=match Yue with Seq p _=>p|_=>panLang.Skip end.
Definition Ymi:list(prog 64):=[Yh0;YUW;YpL;Ydb;YoJ;Yso;Yi6].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16))Ymi=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymv {F} p:List.In p Ymi ->@YDO F p.
Proof. intro In;apply(YAt _(@Ynd F 16));exact(proj1(forallb_forall _ _)cleanup_helpers_checked _ In). Qed.
End QyS.
Module QUS.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO.
Import Qa61 QGh Qa60 QCp Qui QGi Qpz Qrq.
Lemma YLq {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto].
Qed.
End QUS.
Module QxF.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ QwG Qkx Qv3 QmG Qpz Qrq QY QyS QUS.
Definition Yld:=Seq Ydb Yue.
Definition Yzh(r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:Yz4=Seq YoJ(Yzh Yz4).
Proof. reflexivity. Qed.
Example returned_result_shape:Yue=Seq YoJ(Yzh Yue).
Proof. reflexivity. Qed.
Ltac checked_cleanup_statement:=apply Ymv;cbv[Ymi List.In];tauto.
End QxF.
Module QUT.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz QcY QmG Qa5x QbX.
Import Qv3 Qy7 QJ QJv Qaa Qrq QcJ.
Import QxF.
Definition YTn:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition YbNn:=match Yi7 with If _ yes _=>yes|_=>panLang.Skip end.
Definition YbNo:=match YbNn with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yzs:=match YbNo with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:YbNn=Dec(strlit "empty")One(Var Global(strlit "evm_empty"))YbNo/\
YbNo=If(Cmp NotEqual(Yk4 160)(Const(n2w 0)))YjF Yzs.
Proof. split;reflexivity. Qed.
End QUT.
Module QQo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qak QN QT QJ Qaf ProtectedGlobal QbX Qgy Qv3 Qa2 Qbt.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QbU.
Fixpoint bound_frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with|Store a e=>Yvv offsets a e|Seq a b|If _ a b=>bound_frame_writes allow offsets a&&bound_frame_writes allow offsets b|Dec _ _ _ b=>bound_frame_writes allow offsets b|DecCall _ _ f _ q=>allow f&&bound_frame_writes allow offsets q|Call(Some(None,None))f _=>allow f|Assign Global k _=>bool_decide(k<>strlit "ev")
|Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YbNp allow offsets p:bound_frame_writes allow offsets p=true ->globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in*;destruct Q as[A B];auto.
- apply Bool.andb_true_iff in Q as[A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.
Definition YbNq allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,allow f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma YbNr {F} root(start:state 64 F)ev allow offsets:code start=Yh ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->YbNq allow offsets ->bound_frame_writes allow offsets root=true ->forall p s,reached root start p s ->bound_frame_writes allow offsets p=true/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YP _ _ Code _ _ Path)as C.
destruct H;cbn[bound_frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(YbNp _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as[A _];destruct H as(vs&_&L&_);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs&_&L&_);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L(set_locals ls(dec_clock s))u _ C H0)Ev).
Qed.
Theorem YbNs {F} root(start:state 64 F)ev allow offsets addr:code start=Yh ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->YbNq allow offsets ->bound_frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->Ye0 root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(YbNr _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(YAq _ _ _ _ _ _ _ Ok Es A V)as(i&w&H& -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(YbNr _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.
Definition YbNt allow offsets key:=match FLOOKUP Yh key with|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma YbNu names offsets:forallb(YbNt(Ydx names)offsets)names=true ->YbNq(Ydx names)offsets.
Proof.
intros Q f vs b ls rt H L;apply Ymj in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold YbNt in Q;destruct(FLOOKUP Yh f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;exact Q|discriminate L].
Qed.
End QQo.
Module Q2w.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QcY Q6l Qac QaC QdU.
Local Opaque Yh.
Import Qa60 Qf9.
Lemma YbNv {F} (s t:state 64 F)x y out:Ya s(strlit "a")x ->Ya s(strlit "b")y ->evaluate(Yi guestFn_add_sat,s)=(Some(panSem.Return out),t) ->exists tot,out=ValWord tot/\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Wrap].
- exists(x+y)%w;split;[exact(Yay0 s t x y out X Y Fit Run)|apply Qf9.Yaxp].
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
Theorem YbNw {F} (s t:state 64 F)ev reg bank debt amount ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->Yaxy s ev reg bank debt ->evaluate(Yi guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->exists reg' bank' debt',Yaxy t ev reg' bank' debt' /\
w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank/\
w2n bank'=w2n bank-w2n amount/\ debt'=(debt+n2w(w2n amount-w2n bank))%w.
Proof.
intros C G A Dom[R[B D]]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(bv&z&Bank&Body& ->).
change(eval s(Ygp 72)=Some bv)in Bank;rewrite(YeI s ev 72 bank G(Dom 72 ltac:(cbn;auto))B)in Bank;injection Bank as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(rv&u&Reg&Branch& ->).
change(eval s(Ygp 64)=Some rv)in Reg;rewrite(YeI s ev 64 reg G(Dom 64 ltac:(cbn;auto))R)in Reg;injection Reg as<-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st)in Branch end.
assert(Args:Ya entry(strlit "sgl")bank/\ Ya entry(strlit "gl")reg/\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Be&Ge&Ae).
lazymatch type of Branch with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(Yay2 yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch)as Test end.
destruct(N.ltb_spec(w2n bank) (w2n amount))as[Low|Enough].
- destruct(Ybb _ _ _ _ _ _ _ _ Test)as(vs&pc&ls&rt&v&mid&last&V&L&Call&Later& ->).
cbn[extra.OPT_MMAP eval]in V;rewrite Be,Ge in V;injection V as<-.
assert(Fn:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in Call end.
destruct(YbNv callee mid bank reg v eq_refl eq_refl Call)as(tot& -> &Bound).
pose proof(@YCt F _(fun x=>x) (fun _=>false)ltac:(intros f Fail;discriminate Fail)
(Yi guestFn_add_sat)eq_refl callee mid _ C Call)as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st)in Later end.
assert(PA:Ya pre(strlit "amount")amount/\ Ya pre(strlit "tot")tot).
{ unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as[Ap T].
lazymatch type of Later with evaluate(Seq(If _ ?yes _)_,_)=_=>pose proof(Yay2 yes _ _ _ _ _ _ _ _ T Ap eq_refl Later)as Guard end.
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
assert(Debt:eval w(Ygp 192)=Some(ValWord debt))by(apply(YeI _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Mw;exact D]).
pose proof(Yaxz w final _ _ _ _ _ Active Rg Rem Debt Stores)as Fields.
exists(reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by(apply WORD_LS;lia);change(w2n(n2w 0:word 64))with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite<-Diff,n2w_w2n;reflexivity].
- destruct(YcO _ _ _ _ _ _ Test)as(v&Save&End).
assert(X:eval entry(Op Sub[Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(YbK _ _ _ _ _ _(YdC entry _ ev 72 G)X Save)as(_&New&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exists reg,(bank-amount)%w,debt;split.
+change(Yaxy v ev reg(bank-amount)%w debt);unfold Yaxy,Yj.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+rewrite word_sub_w2n by(apply WORD_LS;lia);replace(w2n amount-w2n bank)with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.
Import QGh.
Theorem YbNx {F} (s t:state 64 F)ev reg bank spill amount ret:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->Yaxy s ev reg bank spill ->evaluate(Yi guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(YbNw s t ev reg bank spill amount ret C Ev A Dom Fields Run)as(r&b&d& (Reg&_&Debt) &Sum&Bank& ->).
destruct Fields as(R&_&S);rewrite(Yay6 s ev _ _ R S),(Yay6 t ev _ _ Reg Debt).
pose proof(Yaxp spill(n2w(w2n amount-w2n bank)))as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End Q2w.
Module Q4s.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Definition YbNy:list N:=[64;72;192].
Definition YbNz:=[strlit "add_sat"].
Example state_charge_writes_checked:List.forallb(YbNt(Ydx YbNz)YbNy)YbNz=true/\
List.forallb(preserves_key(strlit "ev")4)YbNz=true/\
bound_frame_writes(Ydx YbNz)YbNy(Yi guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YbO0 {F}(s t:state 64 F)ev rec tail amount ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Ya s(strlit "amount")amount ->evaluate(Yi guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail).
Proof.
intros M(Ev&Cur&Ch)Geo A Run;pose proof(YaMf s ev M(proj1 Geo))as Dom.
destruct(Yj s ev 64)as[reg]eqn:Reg;destruct(Yj s ev 72)as[bank]eqn:Bank;destruct(Yj s ev 192)as[spill]eqn:Spill.
pose proof(YbNx s t ev reg bank spill amount ret(proj1 M)Ev A Dom(conj Reg(conj Bank Spill))Run)as Bound.
destruct state_charge_writes_checked as(Calls&Globals&Slots).
assert(Outside:forall addr,(forall i,List.In i YbNy ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(YbNs _ s ev _ _ addr(proj1 M)Ev(Yy0 _ _ Globals)(YbNu _ _ Calls)Slots Far)as Safe.
exact(Yg3 _ _ _(proj1 M)Safe(_,s) (reached_root _ _)eq_refl _ _ Run). }
destruct(Yayc _ _ _ Geo)as(Room&Head&Older).
assert(Keep:forall a,YaxR ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i[<-|[<-|[<-|[]]]];apply YSY;try assumption;lia. }
assert(Flag:Ybj t ev 104=Ybj s ev 104).
{ unfold Ybj,Yj;rewrite Outside;[reflexivity|intros i[<-|[<-|[<-|[]]]]Eq;apply(f_equal w2n)in Eq;rewrite !YvZ in Eq by lia;lia]. }
assert(Bits:Ygh t ev rec=Ygh s ev rec).
{ unfold Ygh;rewrite Flag;unfold Ybj,Yj;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(Yar _ _(proj1 active_writer_table) (Yi guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Ev|split].
+rewrite(Yar _ _(proj2 active_writer_table) (Yi guestFn_charge_state_gas,s) (proj1 M)eq_refl _ _ Run);exact Cur.
+apply(Yaxa s t ev rec _(YaxR ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YG0 t(ev,rec)+Ygt t tail<=YG0 s(ev,rec)+Ygt s tail).
rewrite(Y4C s t tail _ Older Keep);unfold YG0;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Q4s.
Module QBK.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ Qpz Qcc QCO Qjr Qpj Qpw Qbt QbX Qrx QJ Qay Qcv QmG Q6E QUT Qy7 QaC.
Definition YZq:=discard "state_restore" [Var Local(strlit "csnap")].
Definition YbO1:=match Ycs with If _ yes _=>yes|_=>panLang.Skip end.
Definition YbO2:=match YbO1 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YbO3:=match YbO2 with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:Ycs=If YTn YbO1 panLang.Skip/\
YbO1=Dec(strlit "csnap")One(YaXd 96)YbO2/\
YbO2=If(Cmp Equal(Yk4 160)(Const(n2w 0)))YbO3 YZq.
Proof. repeat split;reflexivity. Qed.
End QBK.
Module Qa9b.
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
Import QT QN Qaa QJ QY0 QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqJ QwG Qkx Qjr QBK Qah Qac QcD Qa60 Qa0M.
Definition YbO4 {F}(p:prog 64):=forall(s t:state 64 F)exn,code s=Yh ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->Yy t=Yy s.
Lemma YbO5 {F} p:YlJ(fun _=>false)p=true ->@YbO4 F p.
Proof. intros Check s t x C E;exact(Yf7 _ Yhb _ Check s t _ C E). Qed.
Lemma YbO6 {F} key sh e p:@YbO4 F p ->@YbO4 F(Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:Body;injection E as -> <-.
exact(S(set_var key v s)u x C Body).
Qed.
Lemma YbO7 {F} g yes q:always_leaves yes=true ->@YDO F yes ->@YbO4 F q ->
@YbO4 F(Seq(If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _)eqn:Guard.
- destruct(evaluate(yes,s))as[[r|]u]eqn:Y;[injection E as -> ->;exact(False_rect _(Safe _ _ _ C Y))|exact(False_rect _(Yay1 _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip)in E;exact(Q s t x C E).
Qed.
Lemma YbO8 {F} key sh f es q:
(forall(vs:list(panSem.v 64))b ls rt,lookup_code Yh f vs=Some(b,(ls,rt)) ->YlJ(fun _=>false)b=true) ->
@YbO4 F q ->@YbO4 F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(Yf7 _ Yhb _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(Yf7 _ Yhb _(Pure _ _ _ _ L) (set_locals ls(dec_clock s))z _ C B).
Qed.
Theorem YbO9 {F}:@YbO4 F(Yi guestFn_charge_state_gas).
Proof.
apply YbO6,YbO6,YbO7;[reflexivity|apply(YAt _(@Ynd F 1));reflexivity|].
apply YbO8.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
- apply YbO7;[reflexivity|apply(YAt _(@Ynd F 1));reflexivity|apply YbO5;reflexivity].
Qed.
End Qa9b.
Module Qa9c.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import Q4s QWG Qa9b QGi Qa9S.
Definition YbOA state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition YbOB state_fee:=Yi(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP Yh(YbOA state_fee)=Some([(strlit "amount",One)],(YbOB state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition YbOC state_fee(amount:word 64)(normal:bool):N:=if(negb state_fee&&normal)%bool then w2n amount else 0.
Theorem YbOD {F}(s t:state 64 F)state_fee arg amount ev rec tail r:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->eval s arg=Some(ValWord amount) ->evaluate(Y4F(YbOA state_fee)arg,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)+YbOC state_fee amount(match r with None=>true|_=>false end)<=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold Y4F in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_&&_)%bool in E;[|injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0)in E;[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s(strlit "amount")amount).
lazymatch type of E with context[evaluate(YbOB _,?st)]=>change st with en in E end.
destruct(Ysm s en ev rec tail eq_refl Ch)as(Ce&We).
assert(Amt:Ya en(strlit "amount")amount)by(unfold en,unary_entry,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(YbOB state_fee,en))as[[o|]v]eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _)in E;[injection E as<- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as<- <-].
assert(Done:YaM v ev rec tail/\Ygt v((ev,rec)::tail)+YbOC state_fee amount true<=Ygt en((ev,rec)::tail)).
{ destruct state_fee.
- destruct(YbO0 en v ev rec tail amount out M Ce Place Amt Call)as(Cv&Weight);split;[exact Cv|change(Ygt v((ev,rec)::tail)+0<=Ygt en((ev,rec)::tail));lia].
- destruct(YbNB en v ev rec tail amount out M Ce Place Amt Call)as(Cv&Weight);split;[exact Cv|change(Ygt v((ev,rec)::tail)+w2n amount<=Ygt en((ev,rec)::tail));lia]. }
destruct Done as(Cv&Less);destruct(Ysm v(set_locals(locals s)v)ev rec tail eq_refl Cv)as(Ct&Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as<- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:Yy v=Yy en).
{ destruct state_fee;[exact(YbO9 en v _(proj1 M)Call)|exact(YbND en v _ _(proj1 M)Call)]. }
destruct(Ysm en(empty_locals v)ev rec tail Same Ce)as(Ct&Wt);split;[exact Ct|destruct state_fee;change(Ygt(empty_locals v) ((ev,rec)::tail)+0<=Ygt s((ev,rec)::tail));lia].
Qed.
End Qa9c.
Module Qa9d.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU.
Definition YbOE(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma YbOF {F}(s t:state 64 F)ev rec cap:root_credit s ev rec cap ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->
(forall a,List.In a(YbOE ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev&Cur&Ch) &Gas).
assert(K:Yj s rec 16=panSem.Word(n2w 0))by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold Yj;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,Ybj,Yj;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma YbOG {F} root(start:state 64 F)site f args ev rec cap:code start=Yh ->Ymw f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->forall a,List.In a(YbOE ev rec) ->Ye0 p(set_locals ls(dec_clock s))a) ->YcF root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(YP _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in*.
assert(Mem:forall a,List.In a(YbOE ev rec) ->memory t a=memory s a).
{ intros a I;exact(Yg3 p en a Cs(Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run). }
assert(G:forall key,List.forallb(entry_ok key Ymw)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yar _ _ Table(p,en)Cs(YAn _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
exact(YbOF s t ev rec cap Credit(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))Mem).
Qed.
End Qa9d.
Module QJm.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QgP QgE QcP QaL QaG QaZ.
Lemma YbOH {F}(s t:state 64 F)ev rec w cap:root_credit s ev rec cap ->Yjo ev rec[] ->Ya s(strlit "snapshot")w ->evaluate(Yq0,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund)))as Cur.
destruct(Ybl _ _ _ _ Run)as(_&G).
destruct(YbK _ _ _ _ _ _(YdC s _ rec 24 Cur) (W:eval s(Var Local(strlit "snapshot"))=_)Run)as(_&_&AA).
apply(YbOF s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(Yayc _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
intros a[<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n)in Eq;rewrite !YvZ in Eq by lia;lia.
Qed.
End QJm.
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
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qa2E Qa1e Qa2Y Qa2F Qa2B Qa2H Qa2X Qa2K.
Lemma YbOI a b ds last:List.length a=8%nat ->List.length b=8%nat ->Yve a*Yve b<YBn*Yhs ->YaRp a b=(ds,last) ->List.length ds=7%nat/\ last<base32/\ Yve ds+base32^7*last<2*Yhs/\
equivalent(YBn*YaQv(Yve ds+base32^7*last)) (Yve a*Yve b).
Proof.
intros A B Product;unfold YaRp;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;intro U.
destruct(YaRU a b 8 0[]0 m c eq_refl ltac:(lia)L)as(ms& -> &Len&Small&T).
destruct(YaRV a b ms 7 8 c ds last ltac:(lia)U)as[Out High].
assert(Eq:Yve a*Yve b+Yve ms*Yhs=YBn*(Yve ds+base32^7*last)).
{ apply YaQs;try assumption.
change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply YaRW;[exact T|exact High]. }
pose proof(YaRX _ Small)as M;rewrite Len in M;change(Yve ms<YBn)in M.
assert(P:2*Yhs<YBn)by(vm_compute;reflexivity).
assert(Ubound:Yve ds+base32^7*last<2*Yhs).
{ assert(Yve ms*Yhs<YBn*Yhs)by(apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
-
change YBn with(base32^7*base32)in P;assert(0<base32^7)by(vm_compute;reflexivity);nia.
- pose proof(f_equal(fun n=>n mod Yhs)Eq)as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=Yve ds+base32^7*last)in*;unfold equivalent,YaQv;destruct(N.ltb_spec raw Yhs);[symmetry;exact Cong|].
replace(YBn*raw)with(YBn*(raw-Yhs)+YBn*Yhs)in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem YbOJ {F} (s t:state 64 F)a b v:code s=Yh ->YaRf s a b 0 ->List.length a=8%nat ->List.length b=8%nat ->Yve a*Yve b<YBn*Yhs ->evaluate(accumulator,s)=(Some(panSem.Return v),t) ->number v(YaRY a b).
Proof.
intros C Entry A B Product E;pose proof(YaRm 8 s 0 a b[]0 ltac:(lia)eq_refl Entry ltac:(intros i I;lia))as Low.
unfold YaRY;destruct(lower_columns a b 0 8[]0)as[m c]eqn:L;destruct Low as(u&Eu&Fu&Rl).
pose proof(YaRo 7 u 8 a b m[]c ltac:(lia)eq_refl Eu Fu ltac:(intros i I;lia))as High.
destruct(upper_columns a b m 8 7 c)as[ds last]eqn:U;destruct High as(z& (_&_&_&Carry&_) &Out&Rh).
assert(Code:code z=Yh)by(rewrite(YaTs _ u z Rh),(YaTs _ s u Rl);exact C).
assert(Calc:YaRp a b=(ds,last))by(unfold YaRp;rewrite L;exact U).
destruct(YbOI a b ds last A B Product Calc)as(Len&Small&_).
destruct(YaRw z ds last Len Small Out Carry)as(raw&V&Num).
rewrite YaPy in E;change(List.seq 0 15)with(List.seq 0 8++List.seq 8 7)in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact(YaTr z t raw _ v Code V Num E).
Qed.
Theorem YbOK {F} (s t:state 64 F)a b c d e f g h v:let xs:=[a;b;c;d]in let ys:=[e;f;g;h]in code s=Yh ->Yir s(strlit "a")xs ->Yir s(strlit "b")ys ->limbs_value xs*limbs_value ys<YBn*Yhs ->evaluate(Yi guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->number v(bn_mul(limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite YaU3 in E.
set(st:=setup_state xs ys YaU1 s).
assert(Hx:split_digits 8(limbs_value xs)=YaTu xs).
{ rewrite<-YaTw;exact(YaTx _(YaTv xs)). }
assert(Hy:split_digits 8(limbs_value ys)=YaTu ys).
{ rewrite<-YaTw;exact(YaTx _(YaTv ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine(YaU8 YaU1 accumulator s a b c d e f g h(fun ret=>number ret(YaRY(YaTu xs) (YaTu ys)))YaU7 A B _ _ _ E).
intros r u Run;destruct r as[res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply(YbOJ st u(YaTu xs) (YaTu ys));[unfold st;rewrite YaUB;exact Code|apply YaUC|reflexivity|reflexivity|rewrite !YaTw;exact Product|exact Run].
Qed.
Lemma YbOL a b ds last:YaRp a b=(ds,last) ->YaRY a b=YaQv(Yve ds+base32^7*last).
Proof.
unfold YaRp,YaRY;destruct(lower_columns a b 0 8[]0)as[m c];destruct(upper_columns a b m 8 7 c);intros[= <- <-];reflexivity.
Qed.
Local Opaque YaRp YaRY.
Lemma YbOM a b:List.length a=8%nat ->List.length b=8%nat ->Yve a*Yve b<YBn*Yhs ->YaRY a b<Yhs/\equivalent(YBn*YaRY a b)(Yve a*Yve b).
Proof.
intros A B Product;destruct(YaRp a b)as[ds last]eqn:E.
destruct(YbOI _ _ _ _ A B Product E)as(_&_&Bound&Cong).
rewrite(YbOL _ _ _ _ E);split;[|exact Cong].
set(raw:=Yve ds+base32^7*last)in*;unfold YaQv;destruct(N.ltb_spec raw Yhs);lia.
Qed.
Theorem YbON a b:a<YBn ->b<YBn ->a*b<YBn*Yhs ->bn_mul a b<Yhs/\equivalent(YBn*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(YbOM _ _(YaS5 8 a)(YaS5 8 b))as W.
rewrite(split_value 8 a A),(split_value 8 b B)in W;exact(W Product).
Qed.
Lemma YbOO a b:a<YBn ->b<YBn ->(a<Yhs \/b<Yhs) ->a*b<YBn*Yhs.
Proof. intros A B[R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem YbOP a b:a<YBn ->b<YBn ->(a<Yhs \/b<Yhs) ->bn_mul a b<Yhs/\equivalent(bn_mul a b)(a*b*YId).
Proof.
intros A B One;destruct(YbON a b A B(YbOO a b A B One))as(Bound&H).
split;[exact Bound|];pose proof(YaS7 _ _ YId H)as Scaled.
rewrite<-N.mul_assoc,(N.mul_comm(bn_mul a b)YId),N.mul_assoc in Scaled.
unfold equivalent in*;rewrite<-Scaled,N.Div0.mul_mod.
change((YBn*YId)mod Yhs)with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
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
Import Qa24 Qa25 QU Qa28.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qa2E Qa1e Qa2Y Qa2F Qa2B Qa2H Qa2X Qa2K Qa9e Qa2M Qa2Z Qa2R.
Local Opaque bn_mul.
Theorem YbOQ top lead inv:top<YBn ->lead<YBn ->inv<Yhs ->equivalent(inv*lead)1 ->bn_mul(bn_mul top(bn_mul inv Y1C))lead=top mod Yhs.
Proof.
intros T L I Unit.
assert(S:Y1C<Yhs)by(vm_compute;reflexivity).
pose proof(proj1(YaS6 _ _ I S))as IS.
assert(P:Yhs<YBn)by(vm_compute;reflexivity).
destruct(YbOP top(bn_mul inv Y1C)T ltac:(lia) (or_intror IS))as(QS&Inner).
destruct(YbOP _ _ ltac:(exact(N.lt_trans _ _ _ QS P))L(or_introl QS))as(Reduced&Outer).
assert(Eq:equivalent(bn_mul(bn_mul top(bn_mul inv Y1C))lead)top).
{ eapply eq_trans;[exact Outer|].
pose proof(YaS7 _ _(lead*YId)Inner)as Q.
replace(bn_mul top(bn_mul inv Y1C)*lead*YId)with(bn_mul top(bn_mul inv Y1C)*(lead*YId))by ring.
eapply eq_trans;[exact Q|].
pose proof(YaS7 _ _(top*YId*lead*YId) (YaS8 _ _ I S))as C.
replace(top*bn_mul inv Y1C*YId*(lead*YId))with(bn_mul inv Y1C*(top*YId*lead*YId))by ring.
eapply eq_trans;[exact C|].
replace(inv*Y1C*YId*(top*YId*lead*YId))with((inv*lead)*(Y1C*YId^3*top))by(change(YId^3)with(YId*YId*YId);ring).
eapply eq_trans;[exact(YaS7 _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(YaS7(Y1C*YId^3)1 top ltac:(vm_compute;reflexivity))as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.
Definition YbOR top:=top-top mod Yhs.
Lemma YbOS top:YbOR top=(top/Yhs)*Yhs.
Proof.
unfold YbOR;pose proof(N.div_mod top Yhs ltac:(vm_compute;discriminate));nia.
Qed.
Lemma YbOT top:YbOR(YbOR top)=YbOR top.
Proof.
unfold YbOR at 1;rewrite YbOS,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma YbOU top inverse:top<YBn ->inverse<Yhs ->top mod Yhs=0 ->bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:Yhs<YBn)by(vm_compute;reflexivity).
destruct(YbOP top inverse T ltac:(lia) (or_intror I))as(B&E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite(N.Div0.mul_mod top inverse Yhs),Z in E;exact E.
Qed.
End Qa9f.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qa2E Qa1e Qa2Y Qa2F Qa2B Qa2H Qa2X Qa2K Qa9e Qa2M Qa2Z Qa2R.
Local Opaque bn_mul.
Import Qa9f Qa2a Qa1c.
Lemma YbOV v n:number v n ->n<YBn.
Proof. intros(a&b&c&d&_& <-);exact(YaLY[a;b;c;d]). Qed.
Lemma YbOW:FLOOKUP Yh(strlit "fq_mul")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_mul,Yg7)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh Yi guestFn_fq_mul.
Lemma YbOX {F} (s t:state 64 F)q b pc ls sh v av bv:number av q ->number bv b ->(q<Yhs \/b<Yhs) ->code s=Yh ->lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(YbOO _ _(YbOV _ _ A)(YbOV _ _ B)One)as Product.
destruct A as(a1&a2&a3&a4& -> & <-);destruct B as(b1&b2&b3&b4& -> & <-).
unfold lookup_code in L;rewrite C,YbOW in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
eapply(YbOK entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem YbOY lead top inverse:YaUF lead inverse ->top<YBn ->lead<YBn ->exists k,number inverse k/\k<Yhs/\bn_mul(bn_mul top k)lead=top mod Yhs/\
bn_mul(YbOR top)k=0.
Proof.
intros(x& (X&Inv) &Value)T L;exists(bn_mul x Y1C);split;[exact Value|].
assert(K:bn_mul x Y1C<Yhs)by(exact(proj1(YaS6 x Y1C X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply YbOQ;try assumption;rewrite N.mul_comm;exact Inv|]].
apply YbOU;[unfold YbOR;lia|exact K|rewrite YbOS;apply N.Div0.mod_mul].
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa5 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9g Qa9f Qa9e.
Lemma YbOZ {F} (s t:state 64 F)x y v:code s=Yh ->YoG s(strlit "a")x ->YoG s(strlit "b")y ->y<Yhs ->evaluate(Yi guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->number v(Y2t x y Yhs).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y)as[Less|Ge].
- apply(YaUy s t x y v C X Y ltac:(lia)B Run).
- unfold Y2t;replace(x<? y)with false by(symmetry;apply N.ltb_ge;exact Ge).
exact(YaSq s t x y v C X Y Ge Run).
Qed.
Theorem YbOa {F} (s t:state 64 F)x y base shift i:code s=Yh ->YoG s(strlit "ai")x ->YoG s(strlit "p")y ->y<Yhs ->Ya s(strlit "a")base ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->shift+i<13 ->evaluate(YaTb,s)=(None,t) ->Yvu t base(shift+i) (Y2t x y Yhs).
Proof.
intros C(av&A&An) (pv&P&Pn)Yb Base Sh Id Bound E.
destruct(Ya3 _ _ _ _ E)as(mid&Sub&Rest).
destruct(Ya3 _ _ _ _ Rest)as(z&Store&Inc).
destruct(YaMW _ _ _ _ _ Sub)as(args&p&ls&shape&ret&done_&Args&Look&R&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,P in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "fq_sub")=Some([(strlit "a",Yg7);(strlit "b",Yg7)],(Yi guestFn_fq_sub,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert(Z:number ret(Y2t x y Yhs))by(apply(YbOZ entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R])end.
assert(V:eval mid(Var Local(strlit "ai"))=Some ret)by(cbn[eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert(At:eval mid YaTY=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply YaTc;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof(@Yf7 F _ Yhb YaTa eq_refl z t _(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub)C))Inc)as End.
apply(Y0A z t);[exact(f_equal fst End)|exact(YaUz mid z YaTY(Var Local(strlit "ai"))base(shift+i)_ ret Bound At V Z Store)].
Qed.
Theorem YbOb {F} (s t:state 64 F)dst src shift i quotient lead top:code s=Yh ->Ya s(strlit "a")dst ->Ya s(strlit "b")src ->Ya s(strlit "s") (n2w shift) ->Ya s(strlit "i") (n2w i) ->YoG s(strlit "q")quotient ->Yvu s src i lead ->Yvu s dst(shift+i)top ->quotient<Yhs ->shift+i<13 ->evaluate(snd YJW,s)=(None,t) ->Yvu t dst(shift+i) (Y2t top(bn_mul quotient lead)Yhs).
Proof.
intros C A B Sh I(q&Q&Qn)Lead Top Qb Bound Run.
destruct(YdV _ _ _ _ _ _ Run)as(bi&u&Read&Bind& ->).
set(sb:=set_var(strlit "bi")bi s)in*.
assert(Bi:number bi lead).
{ eapply(YaUI s YaTQ src i lead bi);[|exact Lead|exact Read].
unfold YaTQ;rewrite(YuA _ _ _ _ _ 32 B I);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&prod&z&last&Vs&Look&Mul&Decl& ->).
cbn[extra.OPT_MMAP eval sb locals set_var set_locals]in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as<-.
pose proof(YbOX sb z quotient lead p ls sh prod q bi Qn Bi(or_introl Qb)C Look Mul)as Pr.
assert(Memory:memory z=memory s).
{ assert(Cs:code sb=Yh)by exact C;rewrite Cs in Look.
exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock sb))z _ C Mul)). }
set(sp:=set_var(strlit "p")prod(set_locals(locals sb)z))in*.
destruct(YdV _ _ _ _ _ _ Decl)as(ai&fin&Ai&Write& ->).
set(sa:=set_var(strlit "ai")ai sp)in*.
assert(Local:Ya sp(strlit "a")dst/\ Ya sp(strlit "s") (n2w shift) /\ Ya sp(strlit "i") (n2w i)).
{ unfold Ya,sp,sb;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Da&Ss&Ii).
assert(Num:number ai top).
{ apply(YaUI sp YaTY dst(shift+i)top ai(YaTc sp dst shift i Da Ss Ii));[apply(Y0A s);assumption|exact Ai]. }
change(Yvu fin dst(shift+i) (Y2t top(bn_mul quotient lead)Yhs)).
apply(YbOa sa fin top(bn_mul quotient lead)dst shift i);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)| | |exact(proj1(YbOP quotient lead(YbOV _ _ Qn) (YbOV _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold Ya,sa;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa5 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9g Qa9f Qa9e Qa9h Qa1c.
Import Logic.Classical_Pred_Type.
Lemma YbOc(xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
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
Lemma YbOd {F} (s t:state 64 F)base i x:Yvu s base i x ->Yvu t base i x ->forall k,k<4 ->YtG t base i k=YtG s base i k.
Proof.
intros(a&b&c&d&V&A&B&C&D)(e&f&g&h&U&E&G&H&I).
pose proof(YbOc[a;b;c;d] [e;f;g;h]eq_refl(eq_trans V(eq_sym U)))as L.
injection L as<- <- <- <-;intros k K;assert(Cases:k=0 \/k=1 \/k=2 \/k=3)by lia;destruct Cases as[->|[->|[->| ->]]];congruence.
Qed.
Lemma YbOe b:b<YBn ->bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<Yhs)by(vm_compute;reflexivity).
destruct(YbOP 0 b ltac:(vm_compute;reflexivity)B(or_introl Z))as(Bound&E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem YbOf {F} (s t:state 64 F)dst src shift i lead top:division_args s dst src shift 0 ->Ya s(strlit "i") (n2w i) ->Yvu s src i lead ->Yvu s dst(shift+i)top ->shift+i<13 ->evaluate(snd YJW,s)=(None,t) ->memory t=memory s.
Proof.
intros(Code&A&B&Sh&Q)I Lead Top Cap Run.
assert(L:lead<YBn).
{ destruct Lead as(a&b&c&d& <- &_);exact(YaLY[a;b;c;d]). }
pose proof(YbOb s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity)Cap Run)as Updated.
rewrite(YbOe _ L)in Updated;unfold Y2t in Updated.
replace(top<? 0)with false in Updated by(symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec(YaUM dst addr(shift+i)))as[Out|Inside].
- exact(YaUO s t dst shift i Code A Sh I Run addr Out).
- unfold YaUM in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as[k K].
assert(Kb:k<4)by(apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w)by(apply NNPP;intro N;apply K;auto).
subst addr;exact(YbOd s t dst(shift+i)top Top Updated k Kb).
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa5 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9g Qa9f Qa9e Qa9h Qa1c.
Import Logic.Classical_Pred_Type.
Import Qa9i Qa2Z.
Definition YbOg {F} (orig:state 64 F)dst src shift n q lead top i(s:state 64 F) :=division_args s dst src shift q/\ Yvu s src n lead/\
(if i<=?n then Yvu s dst(shift+n)top else
Yvu s dst(shift+n) (Y2t top(bn_mul q lead)Yhs)) /\
forall j k,shift+n<j<13 ->k<4 ->YtG s dst j k=YtG orig dst j k.
Lemma YbOh {F} (orig s t:state 64 F)dst src shift n q lead top i:shift+n<13 ->YAo dst src ->q<Yhs ->i<=n ->Ya s(strlit "i") (n2w i) ->YbOg orig dst src shift n q lead top i s ->evaluate(snd YJW,dec_clock s)=(None,t) ->YbOg orig dst src shift n q lead top(i+1)t.
Proof.
intros Cap Disjoint Q Active I(Args&Src&Top&High)Run.
pose proof(YaUc _ _ _ _ _ _ Args Run)as Args'.
destruct Args as(C&A&B&Sh&Qn).
pose proof(YaUO(dec_clock s)t dst shift i C A Sh I Run)as Frame.
rewrite(proj2(N.leb_le _ _)Active)in Top.
split;[exact Args'|];split.
- apply(YaUb s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+destruct(N.leb_spec(i+1)n)as[Earlier|Last].
*apply(YaUb s);[intros k K;apply Frame,YaUZ;lia|exact Top].
*assert(i=n)by lia;subst i;exact(YbOb(dec_clock s)t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+intros j k J K;rewrite<- (High j k J K);apply Frame,YaUZ;lia.
Qed.
Theorem YbOi {F} (s t:state 64 F)dst src shift n q lead top ret:division_args s dst src shift q ->Ya s(strlit "db") (n2w n) ->Yvu s src n lead ->Yvu s dst(shift+n)top ->shift+n<13 ->YAo dst src ->q<Yhs ->evaluate(Yi guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->Yvu t dst(shift+n) (Y2t top(bn_mul q lead)Yhs) /\
(forall j k,shift+n<j<13 ->k<4 ->YtG t dst j k=YtG s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set(P:=YbOg s dst src shift n q lead top).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ unfold P,YbOg;destruct Args as(C&A&B&Sh&v&V&Val).
split;[unfold division_args,Ya,YoG;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite(proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct(YaUY n P s t ret ltac:(lia)D Start(fun i u v=>YbOh s u v dst src shift n q lead top i Cap Disjoint Q)E)as(last&Post&Mem).
destruct Post as(_&_&Zero&High);rewrite(proj2(N.leb_gt(n+1)n)ltac:(lia))in Zero.
split;[exact(Y0A last t _ _ _ Mem Zero)|unfold YtG in*;rewrite Mem;exact High].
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c.
Lemma YbOj {F} (s:state 64 F)base j x:Yvu s base j x -> (YZn s base j<->x=0).
Proof.
intros(a&b&c&d&V&A&B&C&D);split.
- intro Z;pose proof(Z 0 ltac:(lia))as Z0;pose proof(Z 1 ltac:(lia))as Z1;pose proof(Z 2 ltac:(lia))as Z2;pose proof(Z 3 ltac:(lia))as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=YbOc[a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0]eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/k=1 \/k=2 \/k=3)by lia;destruct Cases as[->|[->|[->| ->]]];assumption.
Qed.
Lemma YbOk {F} (s t:state 64 F)base d v x:d<13 ->Yvu s base d x ->YV4 s base(d+1) ->YaVN s base v ->memory t=memory s ->
(x=0/\ YZf t base d v) \/ (x<>0/\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(YbOj s base d x Slot)as Empty.
destruct(N.eq_dec x 0)as[Z|NZ].
- left;split;[exact Z|apply(YaVR s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j)as[<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~YZn s base d)by(intro H;apply NZ;apply Empty;exact H).
destruct K as[(V&All)|(j&Bound& -> &Nonzero&Tail)].
+exfalso;apply Full;intros k Kb;apply All;lia.
+assert(j=d)by(destruct(N.lt_trichotomy j d)as[Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k.
Theorem YbOl {F} (s t:state 64 F)dst src d n q lead top:code s=Yh ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->YoG s(strlit "cf")q ->Yvu s src n lead ->Yvu s dst d top ->YAo dst src ->YyF s dst ->q<Yhs ->bn_mul q lead=top mod Yhs ->YV4 s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->exists v,locals t=locals s|+ (strlit "d0",v) /\Yvu t src n lead/\
Yvu t dst d(YbOR top) /\ YV4 t dst(d+1) /\
((YbOR top=0/\YZf t dst d v) \/ (YbOR top<>0/\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(Ya3 _ _ _ _ E)as(u&Sub&Deg).
destruct(YaVQ s u dst src d n q C D S D0 D1(proj1 Bound)Qn Sub)as(ent&fin&ret&Args&Db&Me&Run&Mu&Loc).
assert(Sum:d-n+n=d)by lia.
assert(Lead':Yvu ent src n lead)by(apply(Y0A s);assumption).
assert(Top':Yvu ent dst(d-n+n)top)by(rewrite Sum;apply(Y0A s);assumption).
destruct(YbOi ent fin dst src(d-n)n q lead top ret Args Db Lead' Top' ltac:(lia)Apart Q Run)as(Val&Above).
rewrite Sum,Product in Val;unfold Y2t in Val;replace(top<? top mod Yhs)with false in Val by(symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:YV4 u dst(d+1)).
{ intros j k J K;unfold YtG;rewrite Mu;change(YtG fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold YtG;rewrite Me;apply High;lia. }
assert(Lfin:Yvu fin src n lead).
{ apply(YaUb ent);[|exact Lead'];intros k K;apply(YaVL ent fin dst src(d-n)n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:YyF u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YyF in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVO u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
assert(U:Yvu u dst d(YbOR top))by(apply(Y0A fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(Y0A fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(Y0A u);assumption|split;[unfold YV4,YtG in*;rewrite Mt;exact HighU|]].
exact(YbOk u t dst d v _(proj2 Bound)U HighU Know Mt).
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd.
Theorem YbOm {F} (s t:state 64 F)dst src qbase d n lead top inverse:code s=Yh ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "q")qbase ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->FLOOKUP(locals s)(strlit "linv")=Some inverse ->YaUF lead inverse ->n<=d<13 ->Yvu s src n lead ->Yvu s dst d top ->YAo dst src ->YAo qbase dst ->YAo qbase src ->YyF s dst ->YV4 s dst(d+1) ->evaluate(division_iteration,s)=(None,t) ->exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ Yvu t src n lead/\Yvu t dst d(YbOR top) /\YV4 t dst(d+1) /\
((YbOR top=0/\YZf t dst d v) \/ (YbOR top<>0/\v=ValWord(n2w d))) /\
exists k,number inverse k/\ bn_mul(YbOR top)k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<YBn)by(destruct Lead as(a&b&c&e& <- &_);exact(YaLY[a;b;c;e])).
assert(T:top<YBn)by(destruct Top as(a&b&c&e& <- &_);exact(YaLY[a;b;c;e])).
destruct(YbOY lead top inverse Inv T L)as(x&X&Xb&Cancel&Stuck).
destruct(YdV _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUI s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(YuA _ _ _ _ _ 32 D D0);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as<-.
pose proof(YbOX st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qbase/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Same:forall base,YAo qbase base ->YaVW s mid base).
{ intros base Ab j k J K;rewrite(YaVZ sc mid qbase d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold YtG;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaL.Ybl _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YyF mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold YyF in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ YoG mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,YoG;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
destruct(YbOl mid fin dst src d n(bn_mul top x)lead top Cm Md Ms M0 M1 Bound Mn(YaUb s mid src n lead(fun k K=>Same src Qs n k ltac:(lia)K)Lead)
(YaUb s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)Apart Ac(proj1(YbOP top x T(YbOV _ _ X) (or_intror Xb)))Cancel(YaVY s mid dst(d+1) (Same dst Qd)High)End)as(v&Loc&Lf&Vf&Hf&Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn[YcQ set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m.
Definition YbOn {F} (s:state 64 F)dst src qb d n lead top inverse:=code s=Yh/\Ya s(strlit "r0")dst/\Ya s(strlit "r1")src/\
Ya s(strlit "q")qb/\Ya s(strlit "d0") (n2w d) /\Ya s(strlit "d1") (n2w n) /\
FLOOKUP(locals s)(strlit "linv")=Some inverse/\Yvu s src n lead/\Yvu s dst d top/\
YyF s dst/\YV4 s dst(d+1).
Theorem YbOo {F} (s t:state 64 F)dst src qb d n lead top inverse:n<=d<13 ->YaUF lead inverse ->YAo dst src ->YAo qb dst ->YAo qb src ->YbOR top=top ->top<>0 ->YbOn s dst src qb d n lead top inverse ->evaluate(While YQH division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s)as fuel eqn:Fuel;revert s Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Yaie s d n ltac:(lia)ltac:(lia)D0 D1)in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound))in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yiq division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YbOm(dec_clock s)u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)as(v&D0' &Lead' &Top' &High' &Cases&_).
rewrite Fixed in Top',Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u eq_refl);[|exact E].
unfold YbOn;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with|- Ya _(strlit "d0")_/\ _=>split;[exact D0'|]
| |- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybi key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybi(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YyF in*;rewrite Dom;exact Access.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m Qa9n.
Theorem YbOp {F} (s t final:state 64 F)dst src qb d n lead top inverse:n<=d<13 ->YaUF lead inverse ->YAo dst src ->YAo qb dst ->YAo qb src ->YbOn s dst src qb d n lead top inverse ->evaluate(division_iteration,dec_clock s)=(None,t) ->evaluate(While YQH division_iteration,t)=(None,final) ->exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\YZf t dst d v/\
Yvu t src n lead/\Yvu t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)Run Tail.
destruct(YbOm(dec_clock s)t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)as(v&D0' &Lead' &Top' &High' &Cases&_).
destruct Cases as[[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(YbOo t final dst src qb d n lead(YbOR top)inverse Bound Inv Apart Qd Qs(YbOT top)NZ);[|exact Tail].
unfold YbOn;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
repeat match goal with|- Ya _(strlit "d0")_/\ _=>split;[exact D0'|]
| |- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybi key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybi(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YyF in*;rewrite Dom;exact Access.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m Qa9n Qa9o Qa2v Qa3Z QbR Qat QaE QcT QQ.
Definition YbOq {F} (s:state 64 F)dst src qb n lead inverse:=mapped s/\ Ya s(strlit "r0")dst/\ Ya s(strlit "r1")src/\ Ya s(strlit "q")qb/\
Ya s(strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse/\
Yvu s src n lead/\ YyF s dst.
Lemma YbOr {F} (s:state 64 F)base d:exists top,Yvu s base d top.
Proof.
exists(limbs_value[YaV4 s base d 0;YaV4 s base d 1;YaV4 s base d 2;YaV4 s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply YaV8].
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m Qa9n Qa9o Qa2v Qa3Z QbR Qat QaE QcT QQ Qa9p.
Theorem YbOs {F} (s t:state 64 F)dst src qb n lead inverse value:n<13 ->YaUF lead inverse ->YAo dst src ->YAo qb dst ->YAo qb src ->YbOq s dst src qb n lead inverse ->FLOOKUP(locals s)(strlit "d0")=Some value ->YZf s dst 13 value ->evaluate(While YQH division_iteration,s)=(None,t) ->YbOq t dst src qb n lead inverse/\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v/\ YZf t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember(clock s)as fuel eqn:Fuel;revert s value Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as(M&D&S&Q&D1&LX&Lead&Ac).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct Cert as[(-> &Zero)|(d&Db& -> &NZ&High)].
- rewrite(Yaif s n Cap D0 D1)in E;change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite(Yaie s d n Db Cap D0 D1)in E;destruct(N.leb_spec n d)as[Active|Exit].
2:{ change((@None(result 64),s)=(None,t))in E;injection E as<-;split;[exact(conj M(conj D(conj S(conj Q(conj D1(conj LX(conj Lead Ac)))))))|exists(ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s))as[[res|]u]eqn:Run.
{ pose proof(Yiq division_iteration eq_refl(dec_clock s)u(Some res)Run)as No;destruct res;contradiction||discriminate E. }
destruct(YbOr s dst d)as(top&Top).
assert(Context:YbOn s dst src qb d n lead top inverse)by(unfold YbOn;repeat first[assumption|exact(proj1 M)|split]).
destruct(YbOp s u t dst src qb d n lead top inverse(conj Active Db)Inv Apart Qd Qs Context Run E)as(v&V&Next&Lu&Cleared).
pose proof(evaluate_clock _ _ _ _ Run)as Time;cbn[clock dec_clock set_clock]in Time.
apply(IH(clock u)ltac:(lia)u v eq_refl);[|exact V|apply(Yaid u dst d 13 v);[lia|exact Next]|exact E].
split;[exact(YQ _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybi key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybi(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_);unfold YyF;rewrite Dom;exact Ac.
Qed.
End Qa9q.
Module Qa9r.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa9p Qa9q.
Definition YbOt {F} (s:state 64 F)n:=exists a b qb x y tmp lead inv v,n<13/\YaUF lead inv/\YAo a b/\YAo qb a/\YAo qb b/\
YbOq s a b qb n lead inv/\FLOOKUP(locals s)(strlit "d0")=Some v/\YZf s a 13 v/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YKA tmp a.
Definition YbOu {F} (s:state 64 F)n:=exists a b qb x y tmp lead v,mapped s/\Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\
Ya s(strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v/\YZf s a 13 v/\
n<13/\0<lead/\Yvu s b n lead/\
YyF s a/\YAo a b/\YAo qb a/\YAo qb b/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
w2n tmp+416<dimword 64/\w2n a+416<dimword 64/\YKA tmp a.
Lemma YbOv {F} (s u:state 64 F)n:YbOu s n ->caller_path YazN YKt u Yb38 s ->YbOt u n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Path.
unfold Yb38 in Path;inversion Path;subst.
unfold Yb37 in H7;inversion H7;subst.
pose proof(Yb3A _ _ _ _ _ H14 eq_refl)as Same;subst u.
assert(Num:number v0 lead).
{ apply(YaUI s(indexed_address(strlit "r1")(strlit "d1")32)b n lead v0);[rewrite(YuA _ _ _ _ _ 32 B D1);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
pose proof(proj1 M)as Code.
assert(Decl:FLOOKUP Yh(strlit "fq_inv")=Some([(strlit "a",Yg7)],(Yi guestFn_fq_inv,Yg7)))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s))with(code s)in Look;rewrite Code,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set(entry:=st)in H11 end.
assert(Answer:YaUF lead v1)by(apply(YaUG entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s)by(exact(f_equal fst(@YTh F _(Ytn 9)_ inverse_data entry mid _ Code H11))).
set(u:=set_var(strlit "linv")v1(set_locals(locals(set_var(strlit "lead")v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u)by exact(YQ _ _ _ _ H11(M:mapped entry)).
assert(Cells:forall base,YaVW s u base).
{ intros base j k J K;unfold YtG;change(memory u)with(memory mid);rewrite Mem;reflexivity. }
assert(Degree':YZf u a 13 v).
{ unfold YZf,YV4,YZn,YtG in Degree|-*;change(memory u)with(memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold YbOq;split;[exact UM|];unfold Ya;repeat first[solve[unfold YyF;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact(Y0A s u b n lead Mem Slot)|apply(YaVX s u _(Cells _));assumption|unfold YyF in*;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold Ya;repeat first[split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qa9r.
Module Qa9s.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa6W Qa6X.
Import alignment.
Import Qa9r Qa9p Qa6Y.
Lemma YbOw {F} (s t:state 64 F)n:YbOu s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YKA qb a/\YKA qb b) ->evaluate(Yb3C,s)=(None,t) ->YbOu t n.
Proof.
intros(a&b&qb&x&y&tmp&lead&v&M&A&B&Q&D1&D0&Degree&N&Pos&Slot&Acc&AB&QA&QB&X&Y&Tmp&Tr&Ar&Sep)Layout E.
destruct(Layout a b qb A B Q)as(Align&Room&Br&Sa&Sb).
destruct(Yb3E _ _ qb(proj1 M)Q Align Room E)as(Loc&Cells).
pose proof(Cells a Ar Sa)as Ca;pose proof(Cells b Br Sb)as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(YQ _ _ _ _ E M)|].
unfold Ya in*;rewrite Loc.
repeat first[assumption|exact(Yb3F s t a 13 v ltac:(lia)Ca Degree)|exact(YaUb s t b n lead(fun k K=>Cb n k N K)Slot)|solve[unfold YyF;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma YbOx {F} (s u:state 64 F)n:YbOu s n ->
(forall a b qb,Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->aligned 3 qb/\w2n qb+416<=dimword 64/\w2n b+416<dimword 64/\YKA qb a/\YKA qb b) ->caller_path YazN YKt u Yb3D s ->YbOt u n.
Proof.
intros Data Layout Path;unfold Yb3D in Path;inversion Path;subst.
eapply YbOv;[eapply YbOw;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition YbOy {F} (s:state 64 F):=exists a b qb x y tmp,Ya s(strlit "r0")a/\Ya s(strlit "r1")b/\Ya s(strlit "q")qb/\
Ya s(strlit "s0")x/\Ya s(strlit "s1")y/\Ya s(strlit "tmp")tmp/\
YyF s a/\YyF s b/\
aligned 3 qb/\w2n qb+416<=dimword 64/\w2n a+416<dimword 64/\w2n b+416<dimword 64/\
w2n tmp+416<dimword 64/\YKA qb a/\YKA qb b/\YKA a b/\YKA tmp a.
Local Opaque YEo YKt Yb3D Yb3L Yh evaluate.
Theorem YbOz {F} (s u:state 64 F):mapped s ->YbOy s ->caller_path YazN YKt u YEo s ->exists n,YbOt u n.
Proof.
intros M(a&b&qb&x&y&tmp&A&B&Q&X&Y&T&Aa&Ab&Align&Rq&Ar&Br&Tr&Qa&Qb&Apart&Sep)Path.
rewrite pass_scan_shape in Path.
destruct(Yb3J _ _ _ _ _ b M B Ab Path)as(d1&s1&Guard&Deg1&Mem1&Dom1&Loc1&M1).
destruct(Yazf _ _ Guard)as(G&Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1)by(rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as[[Zero _]|(n&Small& -> &NZ&_)].
{ rewrite Zero in Have1;contradiction(Yb3M _ _ Have1 G). }
assert(A1:Ya s1(strlit "r0")a)by(unfold Ya;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:YyF s1 a)by(unfold YyF;rewrite Dom1;exact Aa).
destruct(Yb3J _ _ _ _ _ a M1 A1 Ac1 Tail)as(v&st&Rest&Degree&Mem&Dom&Loc&Map).
assert(Data:memory st=memory s)by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:Ya st(strlit "q")qb)by(unfold Ya;rewrite Keys by discriminate;exact Q).
assert(Ast:Ya st(strlit "r0")a)by(unfold Ya;rewrite Keys by discriminate;exact A).
assert(Bst:Ya st(strlit "r1")b)by(unfold Ya;rewrite Keys by discriminate;exact B).
exists n;eapply YbOx;[| |exact Rest].
- destruct(YbOr s b n)as(lead&Slot).
assert(Pos:0<lead)by(destruct(N.eq_dec lead 0);[exfalso;exact(NZ(proj2(YaVF _ _ _ _ Slot)e))|lia]).
assert(Cells:forall base,YaVW s st base)by(intros base j k J K;unfold YtG;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(Yb3F s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold YtG;rewrite Mem;reflexivity))Degree)|].
assert(Access:YyF st a)by(unfold YyF;rewrite Dom,Dom1;exact Aa).
repeat first[assumption|exact(Y0A s st b n lead Data Slot)|solve[apply YaUa;unfold YKA in*;lia]|solve[unfold Ya;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold Ya in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as<-;injection B' as<-;injection Q' as<-;auto.
Qed.
End Qa9s.
Module Qa9t.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa5 Qa2h Qa2V Qa2a Qa2d Qa2b Qa2c Qa2i Qa9g Qa9f Qa9e Qa9h Qa1c.
Import Logic.Classical_Pred_Type.
Import Qa9i.
Theorem YbP0 {F} (s t:state 64 F)dst src shift n ret:division_args s dst src shift 0 ->Ya s(strlit "db") (n2w n) ->shift+n<13 ->
(forall i,i<=n ->exists a b,Yvu s src i a/\ Yvu s dst(shift+i)b) ->evaluate(Yi guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun(_:N) (u:state 64 F)=>division_args u dst src shift 0/\ memory u=memory s).
assert(Start:P 0(set_var(strlit "i") (ValWord(n2w 0))s)).
{ split;[|reflexivity];destruct Args as(C&A&B&Sh&v&V&Val).
unfold division_args,YoG,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i(u v:state 64 F),i<=n ->Ya u(strlit "i") (n2w i) ->P i u ->evaluate(snd YJW,dec_clock u)=(None,v) ->P(i+1)v).
{ intros i u v Active I[Ar Mem]Body;split;[exact(YaUc _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active)as(a&b&Src&Dst).
transitivity(memory u);[|exact Mem].
exact(YbOf(dec_clock u)v dst src shift i a b Ar I(Y0A s(dec_clock u)src i a Mem Src) (Y0A s(dec_clock u)dst(shift+i)b Mem Dst)ltac:(lia)Body). }
destruct(YaUY n P s t ret ltac:(lia)Db Start Step Run)as(last& [_ Preserved] &End).
exact(eq_trans End Preserved).
Qed.
End Qa9t.
Module Qa9u.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m Qa9n Qa9o Qa2v Qa3Z QbR Qat QaE QcT QQ Qa9p Qa9t.
Lemma YbP1 {F} (s t:state 64 F)dst src d n:code s=Yh ->Ya s(strlit "r0")dst ->Ya s(strlit "r1")src ->Ya s(strlit "d0") (n2w d) ->Ya s(strlit "d1") (n2w n) ->n<=d<13 ->YoG s(strlit "cf")0 ->YyF s dst ->
~YZn s dst d ->YV4 s dst(d+1) ->evaluate(division_tail,s)=(None,t) ->memory t=memory s/\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(Ya3 _ _ _ _ End)as(u&Sub&Deg).
destruct(YaVQ s u dst src d n 0 C D S D0 D1(proj1 Bounds)Q Sub)as(ent&fin&ret&Args&Db&Me&R&Mu&Loc).
assert(P:memory fin=memory ent).
{ apply(YbP0 ent fin dst src(d-n)n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(YbOr ent src j)as[a A];destruct(YbOr ent dst(d-n+j))as[b B];exists a,b;auto. }
assert(M:memory u=memory s)by(rewrite Mu,P,Me;reflexivity).
assert(Au:YyF u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub)as[Dom _];unfold YyF in*;rewrite Dom;exact Access. }
assert(Du:Ya u(strlit "r0")dst)by(unfold Ya;rewrite Loc;exact D).
destruct(YaVO u t _ dst(eq_trans(evaluate_code_invariant _ _ _ _ Sub)C)Du Au Deg)as(v&Slots&Mt&Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(YbOr s dst d)as[x X];assert(Xu:Yvu u dst d x)by(apply(Y0A s);assumption).
assert(HighU:YV4 u dst(d+1))by(unfold YV4,YtG in*;rewrite M;exact High).
destruct(YbOk u t dst d v x(proj2 Bounds)Xu HighU Know Mt)as[[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(YaVF s dst d x X)Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qa9u.
Module Qa9v.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qah QcD.
Open Scope N_scope.
Import Qac.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition YbP2 {F} (p:prog 64):=forall(s t:state 64 F)r,code s=Yh ->evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition YbP3 {F} f:=forall(vs:list(v 64))pc ls sh,lookup_code Yh f vs=Some(pc,(ls,sh)) ->@YbP2 F pc.
Definition YbP4 {F} allow:=forall f,allow f=true ->@YbP3 F f.
Definition YbP5(p:prog 64):=match p with|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate Yh.
Lemma YbP6 {F} p:YbP5 p=true ->@YbP2 F p.
Proof.
destruct p;intro H;cbn[YbP5]in H;try discriminate H;try match type of H with(match ?k with Local=>_|Global=>_ end)=_=>destruct k;try discriminate H end;intros s t r C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check(allow:mlstring->bool) (p:prog 64) :=match p with|panLang.Primitive _ _ _=>true|panLang.Call(Some(None,None))f _|panLang.Call None f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f|Seq p q|If _ p q=>ambient_check allow p&&ambient_check allow q|Dec _ _ _ p|While _ p=>ambient_check allow p|DecCall _ _ f _ p=>allow f&&ambient_check allow p|_=>YbP5 p end.
Lemma YbP7 {F} allow(env:@YbP4 F allow)p:ambient_check allow p=true -> @YbP2 F p.
Proof.
induction p;try solve[apply YbP6].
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
- exact(@Ya8g F _ ambient _ _(IHp A)_ _ _ C E).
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
Fixpoint ambient_routine(depth:nat)name:=match depth with O=>false|S k=>match FLOOKUP Yh name with|Some(_,(p,_))=>ambient_check(ambient_routine k)p|None=>false end end.
Theorem YbP8 {F} k: @YbP4 F(ambient_routine k).
Proof.
induction k as[|k IH];intros f Safe;[discriminate Safe|];cbn[ambient_routine]in Safe.
destruct(FLOOKUP Yh f)as[[args[p sh]]|]eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
exact(YbP7 _ IH _ Safe).
Qed.
Import QUd.
Lemma YbP9 {F}:@YbP2 F division_iteration.
Proof. apply(YbP7 _(YbP8 10));vm_compute;reflexivity. Qed.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m Qa9n Qa9o Qa2v Qa3Z QbR Qat QaE QcT QQ Qa9p Qa9t Qou Qa9v.
Lemma YbPA {F} (s t:state 64 F)qb d n cf:Ya s(strlit "q")qb ->Ya s(strlit "d0")(n2w d) ->Ya s(strlit "d1")(n2w n) ->n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->evaluate(panLang.Store YaVV(Var Local(strlit "cf")),s)=(None,t) ->Yvu t qb(d-n)0/\ (YZn s qb(d-n) ->memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite<-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s YaVV=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn[YaVV YaVU eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(YaUz s t YaVV(Var Local(strlit "cf"))qb(d-n)0 cf ltac:(lia)At V Num Store)|intro Empty].
destruct Num as(a&b&c&e& -> &Val);pose proof(YaMM a b c e Val)as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(YaSt s t YaVV(Var Local(strlit "cf"))qb _ _ _ _ _ At V Store addr).
set(slot:=d-n)in*;cbn[limb_writes written_value];repeat rewrite<-N.add_assoc.
pose proof(Empty 0 ltac:(lia))as A;pose proof(Empty 1 ltac:(lia))as B;pose proof(Empty 2 ltac:(lia))as C;pose proof(Empty 3 ltac:(lia))as H.
unfold YtG in A,B,C,H;rewrite N.add_0_r in A;change(8*1)with 8 in B;change(8*2)with 16 in C;change(8*3)with 24 in H.
repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma YbPB {F} p(s t:state 64 F):@YbP2 F p ->code s=Yh ->evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run)as Ambient;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&Sh&Be&E&Base&Struct&Code&_).
destruct s,t;unfold ambient in Ambient;cbn in*;injection Ambient;intros;subst;reflexivity.
Qed.
End Qa9w.
Module Qa9x.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa9n Qa9p Qa9u Qa9w Qou Qa9v.
Theorem YbPC {F} (s t:state 64 F)dst src qb d n lead top inverse:YbOn s dst src qb d n lead top inverse ->n<=d<13 ->YaUF lead inverse ->YAo qb dst ->YbOR top=top ->top<>0 ->evaluate(division_iteration,s)=(None,t) ->YZn t qb(d-n) /\ (YZn s qb(d-n) ->t=set_clock(clock t)s).
Proof.
intros(C&D&S&Q&D0&D1&Linv&Lead&Top&Access&High)Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<YBn)by(destruct Lead as(a&b&c&e& <- &_);exact(YaLY[a;b;c;e])).
assert(T:top<YBn)by(destruct Top as(a&b&c&e& <- &_);exact(YaLY[a;b;c;e])).
destruct(YbOY lead top inverse Inv T L)as(x&X&Xb&Cancel&Stuck);rewrite Fixed in Stuck.
destruct(YdV _ _ _ _ _ _ E)as(tv&u&Read&Bind& ->).
assert(Tn:number tv top).
{ apply(YaUI s(indexed_address(strlit "r0") (strlit "d0")32)dst d top tv);[rewrite(YuA _ _ _ _ _ 32 D D0);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set(st:=set_var(strlit "top")tv s)in*.
destruct(Yhf _ _ _ _ _ _ _ Bind)as(vs&p&ls&sh&cf&z&fin&Args&Look&Mul&Tail& ->).
cbn[extra.OPT_MMAP eval st set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as<-.
pose proof(YbOX st z top x p ls sh cf tv inverse Tn X(or_intror Xb)C Look Mul)as Cf.
assert(Mz:memory z=memory s).
{ change(code st)with(code s)in Look;rewrite C in Look;exact(f_equal fst((proj1(@YaSw F))_ _ _ _ Look(set_locals ls(dec_clock st))z _ C Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in*.
destruct(Ya3 _ _ _ _ Tail)as(mid&Store&End).
assert(Inputs:Ya sc(strlit "q")qb/\ Ya sc(strlit "d0") (n2w d) /\ Ya sc(strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold Ya,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as(Qc&Dc&Nc&Fc).
assert(Saved:=YbPA sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite<-Stuck;exact Cf)Store).
assert(Same:forall base,YAo qb base ->YaVW s mid base).
{ intros base Ab j k J K;rewrite(YaVZ sc mid qb d n cf(bn_mul top x)Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold YtG;cbn[sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct(QaL.Ybl _ _ _ _ Store)as(Lm&Gm).
assert(Cm:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul)C)).
assert(Ac:YyF mid dst).
{ destruct(evaluate_invariants _ _ _ _ Mul)as(Dm&_);destruct(evaluate_invariants _ _ _ _ Store)as(Ds&_).
unfold YyF in*;rewrite Ds;change(memaddrs z=memaddrs s)in Dm;change(forall j k,j<13 ->k<4 ->let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true/\ memaddrs z p);rewrite Dm;exact Access. }
assert(Slots:Ya mid(strlit "r0")dst/\ Ya mid(strlit "r1")src/\ Ya mid(strlit "d0") (n2w d) /\ Ya mid(strlit "d1") (n2w n) /\ YoG mid(strlit "cf") (bn_mul top x)).
{ unfold Ya,YoG;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(Md&Ms&M0&M1&Mn).
assert(Mn0:YoG mid(strlit "cf")0)by(rewrite<-Stuck;exact Mn).
assert(Tmid:Yvu mid dst d top)by(exact(YaUb s mid dst d top(fun k K=>Same dst Qd d k(proj2 Bound)K)Top)).
destruct(YbP1 mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac
ltac:(intro Z;apply NZ;apply(YaVF mid dst d top Tmid);exact Z)
(YaVY s mid dst(d+1) (Same dst Qd)High)End)as[SameMem SameLoc].
destruct Saved as[Cleared Id];split.
- apply(proj2(YaVF _ _ _ _(Y0A mid fin qb(d-n)0 SameMem Cleared)));reflexivity.
- intro Empty;apply(YbPB division_iteration s _ YbP9 C Original).
+apply(YaXu(strlit "top")tv);apply(YaXu(strlit "cf")cf);rewrite SameLoc,Lm;reflexivity.
+change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold YZn,YtG in*;cbn[sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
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
Import Qa2G Qa2D Qa2F Qa2B Qa29 Qa0h Qa21 Qa1b Qe3 Qa1f Qa2H QN QT Qio Qa0M Qa1y.
Import SourceSemantics.
Local Opaque Yh.
Import Ast.
Import Qe3 Qa1g Qa1z Qa27 Qa26 Qa1e Qa2I Qa21 Qa2J Qa2M Qa23 QhW Qa2L Qa2N Qa20 Qa2O QnY Qa2K QdU Qa2Q QhI Qa2P QGz Qa0 Qa2R Qvy QfI Qah QaC Qa2U Qg5 QcD Qa2V Qa2Z Qa2Y Qa2a Qa5 QdP QaY Qa2b QaO QcJ QfN Qa2c QZ QGJ Qa2d Qa2f Qa2g Qa0d Qa0c Qa2e Qa22.
Import byte alignment.
Import Qa2i QUb QUw.
Import QT3 Qay QUc QaL Qa9j Qa9i Qa9f Qa9g Qa9e Qa1c Qa9k Qa9l QUd Qa3a Qa9m Qa9p Qa9n Qa9x QbR Qat QaE QcT QQ Qfi Qa3Z Qa2v.
Lemma YbPD {F} (s u t:state 64 F)flag r:eval s YQH=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While YQH division_iteration,s)=(r,t) ->evaluate(While YQH division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop.
destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:L;[apply N.eqb_eq in L;lia|].
cbn[negb]in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma YbPE {F} (s u:state 64 F)dst src qb n lead inverse:YbOq s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->Yvu u src n lead ->YbOq u dst src qb n lead inverse.
Proof.
intros(M&D&S&Q&D1&Linv&L&Access)Run Lu;unfold YbOq;split;[exact(YQ _ _ _ _ Run M)|].
repeat match goal with|- Ya _ ?key _/\ _=>split;[unfold Ya;rewrite(Ybi key division_iteration eq_refl _ _ _ Run Logic.I);assumption|]end.
split;[rewrite(Ybi(strlit "linv")division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run)as[Dom _];unfold YyF in*;rewrite Dom;exact Access.
Qed.
Definition YbPF {F} (s:state 64 F)dst qb n fuel:=
(exists j,YaX7 s dst j/\fuel=j+2) \/exists d top,n<=d<13/\Ya s(strlit "d0")(n2w d) /\YV4 s dst(d+1) /\
Yvu s dst d top/\YbOR top=top/\top<>0/\
(fuel=2 \/ (fuel=1/\YZn s qb(d-n))).
Lemma YbPG {F} (s:state 64 F)dst src qb n lead inverse fuel body:
(forall st:state 64 F,mapped st ->Ya st(strlit "d1") (n2w n) ->QcT.YbM st division_iteration body) ->n<13 ->YaUF lead inverse ->YAo dst src ->YAo qb dst ->YAo qb src ->YbOq s dst src qb n lead inverse ->YaX7 s dst fuel ->QcT.YbM s(While YQH division_iteration)
(let g:=YI(While YQH division_iteration)in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun(u:state 64 F)j=>YbOq u dst src qb n lead inverse/\YbPF u dst qb n j/\evaluate(While YQH division_iteration,u)=(r,t)).
assert(Max:fuel<=13)by(destruct Index as[[->_]|(d&D& -> &_)];lia).
eapply N.le_trans with(m:=YI(While YQH division_iteration)+(YI(While YQH division_iteration)+body)*(fuel+2)).
2:{ set(g:=YI(While YQH division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(Ynt YI YQH division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u(Ctx&Phase&Loop)G NZ Cl Run Nt.
destruct Ctx as(M&D&S&Q&D1&Linv&L&Acc).
assert(Ctx:YbOq st dst src qb n lead inverse)by(unfold YbOq;repeat first[assumption|split]).
split;[intros h H;exact(Paid(dec_clock st)M D1 res u h Run Nt H)|].
assert(Pos:0<j)by(destruct Phase as[(i&_& ->)|(d&a&_&_&_&_&_&_& [->|[->_]])];lia).
destruct res as[res|];[destruct res;try exact Pos;exfalso;exact(Yiq division_iteration eq_refl(dec_clock st)u _ Run)|].
pose proof(YbPD st u t flag r G NZ Cl Run Loop)as Again.
destruct Phase as[(i&Index' & ->)|(d&top&Bound&D0&High&Top&Fixed&Nonzero&Reserve)].
- destruct(YaX8 st dst i n flag Ncap Index' D1 G NZ)as(d&Bound& -> &D0&High).
destruct(YbOr st dst d)as(top&Top).
destruct(YbOm(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)as(v&Value&Lu&Tu&Hu&Cases&_).
pose proof(YbPE st u dst src qb n lead inverse Ctx Run Lu)as Stay.
destruct Cases as[[Z Cert]|[Ne ->]].
+destruct Cert as[(-> &_)|(nd&Less& -> &_&Above)].
*exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
*exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(YbOR top);repeat first[assumption|exact(YbOT top)|left;reflexivity|split]|exact Again]]].
- assert(Context:YbOn(dec_clock st)dst src qb d n lead top inverse)by(unfold YbOn;repeat first[assumption|exact(proj1 M)|split]).
destruct(YbPC(dec_clock st)u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run)as[Cleared Same].
destruct Reserve as[->|[->Empty]].
+destruct(YbOm(dec_clock st)u dst src qb d n lead top inverse(proj1 M)D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)as(v&Value&Lu&Tu&Hu&Cases&_).
rewrite Fixed in Tu,Cases;destruct Cases as[[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(YbPE st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first[assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+exfalso;apply Ok;assert(U:u=set_clock(clock u)st)by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st)by(pose proof(evaluate_clock _ _ _ _ Run)as H;cbn[dec_clock set_clock clock]in H;lia).
apply(Ya4Q(While YQH division_iteration)st(clock u)r t Sm Loop);rewrite<-U;exact Again.
Qed.
Definition YbPH:=option_map(fun b=>let g:=YI(While YQH division_iteration)in g+(g+b)*15)Yaib.
Theorem YbPI {F} (s:state 64 F)dst src qb n lead inverse fuel price:YbPH=Some price ->n<13 ->YaUF lead inverse ->YAo dst src ->YAo qb dst ->YAo qb src ->YbOq s dst src qb n lead inverse ->YaX7 s dst fuel ->QcT.YbM s(While YQH division_iteration)price.
Proof.
unfold YbPH;destruct Yaib as[b|]eqn:B;[|discriminate];intros[= <-]Cap.
apply YbPG;[intros st M D;exact(Yaic st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:YbPH=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End Qa9y.
Module Qa9z.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QUd Qa2v Qa3Z QUc QT3 Qa2Z Qa2d Qa24 Qa2u QcB QjZ QbM Qat QbR Qv8 QcT QU.
Open Scope N_scope.
Import Qa9p Qa9y Qa3c QAk Qa3X Qa3W.
Definition YbPJ:=match Yaii with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition YbPK:=match YaXI Yaih,YmC(YaW YC6)2 YbPJ with|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:YbPK=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma YbPL {F} price:YbPK=Some price ->@Yci F YI Yaii price.
Proof.
unfold YbPK;destruct(YaXI Yaih)as[a|]eqn:A;[|discriminate].
destruct(YmC(YaW YC6)2 YbPJ)as[b|]eqn:B;[|discriminate].
intros[= <-]s r t k M.
exact(YHh Yaih YbPJ a b s M(fun res u h=>YaXJ Yaih a A s res u h M)
(@YaIa F(YaW YC6)2 YaX5 YbPJ b B)r t k).
Qed.
Theorem YbPM {F} (s:state 64 F)a b qb n lead inv v:n<13 ->YaUF lead inv ->YAo a b ->YAo qb a ->YAo qb b ->YbOq s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->YZf s a 13 v ->YbM s YKt 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(Yaio s a v Slot Cert)as[fuel Index].
apply(YHh(panLang.While YQH division_iteration)Yaii 913789 42786813772655 s(proj1 Ctx)).
- exact(YbPI s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YbPL F _ reflected_full_rotation).
Qed.
End Qa9z.
Module QaA0.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa6W Qa6X.
Import alignment.
Import Qa6Y Qbp QbM Qa9s Qa9r Qa9z Qa9q Qa9p Qa6a.
Lemma YbPN {F} (s t:state 64 F)n:YbOt s n ->evaluate(YKt,s)=(None,t) ->YWu t<=n.
Proof.
intros(a&b&qb&x&y&tmp&lead&inv&v&N&Inv&AB&QA&QB&C&D&V&X&Y&T&Rt&Ra&Sep)E.
destruct(Qa0.Ya3 _ _ _ _ E)as(u&Div&Rot).
destruct(YbOs _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)as((M&A&B&_) &val&_&Rem).
assert(P:Ya u(strlit "s0")x/\Ya u(strlit "s1")y/\Ya u(strlit "tmp")tmp).
{ unfold Ya;repeat split;match goal with|-FLOOKUP _ ?key=_=>rewrite(Ybi key(While YQH division_iteration)eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as(Xu&Yu&Tu).
destruct(Yaim u t a b x y tmp(proj1 M)A B Xu Yu Tu Rt Rot)as(_&Next&_&_&_&Cells).
unfold YWu;rewrite Next;change(YaiJ t a<=n).
rewrite(Yail u t a(Cells a Ra Sep));exact(YaiM _ _ _ _ Rem).
Qed.
Theorem YbPO {F} (s t:state 64 F)r:mapped s ->YbOy s ->evaluate(YEo,s)=(r,t) ->
(r=None \/r=Some panSem.Continue) ->YWu t<YWu s.
Proof.
intros M Arrays E[->| ->];[|exfalso;exact(Yb02 _ _ _ E)].
destruct(YazO _ _ _ _(reached_root YEo s)E)as(u&last&Path&_&Rot&End).
destruct(YbOz _ _ M Arrays Path)as(n&Inputs).
pose proof(YbPN _ _ _ Inputs Rot)as Bound.
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&N&_&_&_&_& (_&_&_&_&D1&_) &_).
destruct Arrays as(a0&b0&qb0&x0&y0&tmp0&_&B&_&_&_&_&_&Acc&_).
pose proof(YazT s u b0 n(proj1 M)B Acc N D1 Path);lia.
Qed.
Import Qa6Z Qa3c.
Local Opaque YEo YKt YaW YC6 source_work evaluate.
Lemma YbPP {F} (s t:state 64 F)r k:mapped s ->YbOy s ->evaluate(YEo,s)=(r,t) ->r<>Some TimeOut ->source_work YI YEo s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@Ye8 F _ YaX5 _ _ reflected_prefix)as Prefix.
destruct(Yb3Q _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold pass_cost,Yafx in*;lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaL YI YKt u)as(j&J).
destruct(Yao2 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbOz _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YbPM u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold pass_cost,Yafx in*;lia.
Qed.
Import Qa6C.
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
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa6W Qa6X.
Import alignment.
Import Qa6Y Qa6a Qa6X Qa6b.
Import alignment.
Import Qab Qa6c Qa9s QaA0.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:Ya s(strlit "r0")a;workspace_r1:Ya s(strlit "r1")b;workspace_q:Ya s(strlit "q")qb;workspace_s0:Ya s(strlit "s0")x;workspace_s1:Ya s(strlit "s1")y;workspace_tmp:Ya s(strlit "tmp")tmp;workspace_a_read:YyF s a;workspace_b_read:YyF s b;workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;workspace_q_a:YKA qb a;workspace_q_b:YKA qb b;workspace_a_b:YKA a b;workspace_s0_layout:Yb3V a b x;workspace_s1_layout:Yb3V a b y;workspace_tmp_layout:Yb3V a b tmp}.
Definition YbPQ {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma YbPR {F} (s:state 64 F):YbPQ s ->YbOy s.
Proof.
intros(a&b&qb&x&y&tmp& [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy[Tr[Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque YEo YKt evaluate Yh.
Lemma YbPS {F} (s t:state 64 F)a b qb x y tmp:mapped s ->Ya s(strlit "r0")a ->Ya s(strlit "r1")b ->Ya s(strlit "q")qb ->Ya s(strlit "s0")x ->Ya s(strlit "s1")y ->Ya s(strlit "tmp")tmp ->w2n tmp+416<dimword 64 ->evaluate(YKt,s)=(None,t) ->Ya t(strlit "r0")b/\Ya t(strlit "r1")a/\Ya t(strlit "q")qb/\
Ya t(strlit "s0")y/\Ya t(strlit "s1")tmp/\Ya t(strlit "tmp")x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(Qa0.Ya3 _ _ _ _ Run)as(mid&Div&Rot).
assert(Keep:forall key,framed key(While YQH division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)by(intros;apply(Ybi _ _ H _ _ _ Div Logic.I)).
assert(Keys:Ya mid(strlit "r0")a/\Ya mid(strlit "r1")b/\Ya mid(strlit "s0")x/\Ya mid(strlit "s1")y/\Ya mid(strlit "tmp")tmp)by(unfold Ya;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as(Am&Bm&Xm&Ym&Tm).
destruct(Yaim mid t a b x y tmp(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))Am Bm Xm Ym Tm Tr Rot)as(At&Bt&Xt&Yt&Tt&_).
assert(Qt:Ya t(strlit "q")qb)by(unfold Ya;rewrite(Ybi(strlit "q")YKt eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem YbPT {F} (s t:state 64 F)a b qb x y tmp:mapped s ->full_workspace s a b qb x y tmp ->evaluate(YEo,s)=(None,t) ->full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as[A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(YazO _ _ _ _(reached_root YEo s)Run)as(u&last&Path&Here&Rot&_).
assert(Registers:forall key,In key Yb3S ->FLOOKUP(locals u)key=FLOOKUP(locals s)key/\FLOOKUP(locals t)key=FLOOKUP(locals last)key/\memory t=memory last)by(intros key In;exact(Yb3U s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key Yb3S ->Ya s key w ->Ya u key w)by(intros key w In;unfold Ya;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key Yb3S ->Ya last key w ->Ya t key w)by(intros key w In;unfold Ya;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac Yhy:=cbn[Yb3S List.map In];auto 7.
destruct(YbPS u last a b qb x y tmp(path_mapped _ _ _ _ M Here)
(Enter(strlit "r0")_ ltac:(Yhy)A) (Enter(strlit "r1")_ ltac:(Yhy)B) (Enter(strlit "q")_ ltac:(Yhy)Q)
(Enter(strlit "s0")_ ltac:(Yhy)X) (Enter(strlit "s1")_ ltac:(Yhy)Y) (Enter(strlit "tmp")_ ltac:(Yhy)T) (proj1 St)Rot)as(At&Bt&Qt&Xt&Yt&Tt).
pose proof(proj2(proj2(Registers(strlit "r0")ltac:(Yhy))))as Mem.
assert(Cells:forall base,Yaik last t base)by(intros base j k J K;unfold YtG;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
constructor;try assumption;try solve[eapply Exit;[Yhy|assumption]].
- unfold YyF;rewrite Dom;exact Ab.
- unfold YyF;rewrite Dom;exact Aa.
- unfold YKA in*;tauto.
- apply Yb3W;exact Sy.
- apply Yb3W;exact St.
- apply Yb3W;exact Sx.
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
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa2i Qa6T Qa5 Qvy Qa0h Qa1b Qa24 QaG.
Local Opaque evaluate.
Import Qa5m Qa6U QCG Qa6d QQJ Qa6e Qa6f Qay QZ Qdr.
Import alignment.
Import QA2 Qpm Qbb Qa6d Qa6W QaL.
Local Opaque Yb3f.
Lemma YbPU {F} (target:prog 64) (s u:state 64 F)a b:Yb3e(Seq a b)=false ->caller_path Yb3e target u(Seq a b)s ->exists t,evaluate(a,s)=(None,t) /\ caller_path Yb3e target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End QaA2.
Module QtM.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Open Scope N_scope.
Import Ast.
Import Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa6W Qa6X.
Import alignment.
Import Qa6Y Qa6a Qa6X Qa6b.
Import alignment.
Import Qa6c Qa6Z Qbp Qa6C QbM QcS QaA1 Qa9s QaA0 Qa6e Qa6d Qa6f Qa6T QCG Qau QSV.
Import Parameters SourceSemantics.
Import alignment.
Import Qh0 QaA2 Qa6U Qvy QaL.
Lemma YL2 hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as(i&E&B).
change(i<3888119741)in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8)18446744073709551616)by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma YbPV {F} (s t:state 64 F)hp a b c d:mapped s ->Ya s(strlit "r0")hp ->evaluate(Yb32 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold Yb32 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
change(eval s(Yb30 0))with(FLOOKUP(locals s)(strlit "r0"))in Run;rewrite Ptr in Run.
change(eval s(Yb31 a b c d))with(Some(quad(n2w a)(n2w b)(n2w c)(n2w d)))in Run.
cbn[ValWord]in Run;destruct(mem_stores hp _ _ _)as[m|]eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp[panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m)in Stores.
cbn[mem_stores]in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _)as[Dom|Miss];[rewrite<-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem YbPW {F} (s u:state 64 F)hp:mapped s ->Ya s(strlit "r0")hp ->caller_path Yb3e Yb3f u Yb2x s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(YbPU _ _ _ Yb35 _ eq_refl P)as(st&Clear&Path).
destruct(YbPU _ _ _(Yb32 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255)_ eq_refl Path)as(mid&Store&_).
apply(YbPV st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255(YQ _ _ _ _ Clear M));[|exact Store].
unfold Ya;rewrite(Ybi(strlit "r0")Yb35 eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End QtM.
Module QbY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QT QU Qap QaG QaL QoM Qaw QaC QQ QaO QZ.
Open Scope N_scope.
Definition YbPX key off(p:prog 64):=match p with|Store a(Const _)=>bool_decide(Yyo key a=Some off)|_=>false end.
Fixpoint constructor_writes key off(p:prog 64):=match p with|Seq a b=>YaMa a&& (YbPX key off a|| (framed key a&&constructor_writes key off b))
|DecCall name _ _ _ b=>negb(bool_decide(name=key)) &&constructor_writes key off b|_=>false end.
Local Opaque evaluate.
Lemma YbPY {F} key off p:constructor_writes key off p=true ->forall(s t:state 64 F)base ret,mapped s ->Ya s key base ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn[constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A&H).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:Left.
{ injection Run as -> ->;exfalso;exact(Ymq _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite<-(proj2 M).
exact(proj1(YbK st u e(Const w)_ w(Yae5 _ _ _ _ _ Hit B)eq_refl Left)).
+apply andb_true_iff in Next as(Fr&Next);apply(IHp2 Next u t base ret(YQ _ _ _ _ Left M));[|exact Run].
unfold Ya;rewrite(Ybi _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff&H);apply Bool.negb_true_iff in Diff .
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&_&_&Call&Tail&_).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret(YQ _ _ _ _ Call M));[|exact Tail]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes(strlit "e")40 YaMb=true/\
constructor_writes(strlit "e")216 YaMb=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.
Import Parameters.
Import Qh0 QtM Qap QY.
Definition YdT(ev:word 64):=w2n ev+280<=dimword 64/\
forall i,40<=i<=216 ->i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma YkQ ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->YdT ev.
Proof.
intros First Last;destruct(YCp _ First)as(Low&_);destruct(YCp _ Last)as(_&High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(YCp _ First)as(L&H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase)with 2701131776 in L;change(heapEnd)with 33806089704 in H.
change(dimword 64)with 18446744073709551616 in*;change(40 mod 18446744073709551616)with 40 in L,H.
pose proof(w2n_lt ev)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40)with((w2n ev+40-18446744073709551616)+1*18446744073709551616)in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;lia).
pose proof(YL2 _ First)as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0)in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40)in Low;change(w2n ev+216+8<=33806089704)in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(ev+n2w i)%w)at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End QbY.
Module Qc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QQ QbH Qdk Qiy Qau QbI Qa5r Qap QU.
Open Scope N_scope.
Definition Yd8 cap(gs:fmap mlstring(panSem.v 64)):=exists fp sp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=cap.
Lemma YbPZ cap gs key v:YaD4 Global key=true ->Yd8 cap gs ->Yd8 cap(gs|+ (key,v)).
Proof.
intros H(fp&sp&Fp&Sp&Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Definition YbPa f:=bool_decide(f=strlit "scratch_alloc" \/f=strlit "frame_mem_alloc").
Lemma YbPb {F} cap:@YsC(Yd8 cap)F YbPa.
Proof.
intros f H vs p ls sh L s t v Map(fp&sp&Fp&Sp&Ord)Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yd2 _ _ _ _ _ _ _ _ YzS L)as(n&_&Arg& ->).
destruct(YyZ n(set_locals ls s)t v(proj1 Map)Arg Run)as(old&low&S&Fp' &Low&Room&_&_&G).
cbn[globals set_locals]in S;cbn[globals set_locals]in Fp'.
rewrite Sp in S;injection S as<-;rewrite Fp in Fp';injection Fp' as<-;specialize(Room(proj1 Ord)).
exists fp,(Yqi n sp);rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
destruct(YavQ(set_locals ls s)t v(proj1 Map)Run)as(old&q&_&_&_&G&high&S&Low).
cbn[globals set_locals]in S;rewrite Sp in S;injection S as<-.
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
Qed.
Definition YbPc:=List.fold_left Yqn[strlit "memzero";strlit "compute_jumpdests";strlit "lst_new_scratch";strlit "htab_new_scratch";strlit "htab_count"]YbPa.
Lemma YbPd {F} cap:@YsC(Yd8 cap)F YbPc.
Proof. exact(YoE _ _(YCP _(YbPZ cap)(F:=F))_ _(YbPb cap)). Qed.
Example constructor_order_checked:arena_check YbPc YaMb=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbPe {F} cap:@Y7c(Yd8 cap)F YaMb.
Proof. exact(YpQ _(YbPZ cap)_(YbPd cap)_ constructor_order_checked). Qed.
Import Qaw QaC QbY.
Theorem YbPf {F} (s t:state 64 F)ret:mapped s ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yd8(w2n child) (globals t) /\ YdT child.
Proof.
intros Map Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&m&u&last&_&_&Mark&Next& ->).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Mark Map).
destruct(Ybb _ _ _ _ _ _ _ _ Next)as(vs' &pc' &ls' &rt' &m' &v&last' &_&_&Mark' &Next' & ->).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Mark' Mu).
destruct(Ybb _ _ _ _ _ _ _ _ Next')as(args&b&locals' &sh&child&z&last'' &Args&Look&Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YzS in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(YQ _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(YyZ(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p&low&_&Fl&Above&_& -> &_&G).
set(child:=Yqi(n2w 280)p)in*.
assert(Order:Yd8(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists child;split.
- eapply(YYH _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(YbPe(w2n child)en last'' _ Mz Order Rest Logic.I)|apply YkQ].
+exact(YbPY _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+exact(YbPY _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest).
Qed.
End Qc7.
Module Qmy.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ QYC Qk5 QQ QnO QQJ QFf QbY Qgp Qc7 QbD.
Theorem YbPg {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdT child.
Proof.
intros Map Ev Cont K Msg E.
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yh(strlit "frame_new")=Some([(strlit "msg",One)],(Yi guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YbPf entry u val Map New)as(child& -> &Arena&Cells).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawi v z child parent kind msg ret Cv Arena(YaXa _ _ _ _(Cont:Yqo entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
destruct Position as(ptr&Cur&Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|exact(conj Gap Cells)]]].
Qed.
Theorem YbPh {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Proof. intros M E R K Msg Run;destruct(YbPg s t parent kind msg ret M E R K Msg Run)as(child&rec&Ret&Ev&Cur&Gap&_);exists child,rec;auto. Qed.
End Qmy.
Module QNd.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab.
Lemma YbPi {F}(s t:state 64 F)ev rec:Yy t=Yy s ->YpN s ev rec ->YpN t ev rec.
Proof. intros Eq R;apply YbMp;apply(YyX s t ev rec YUF Eq),YbMp,R. Qed.
End QNd.
Module QaA3.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Theorem YbPj {F}(s t:state 64 F)ev rec cap amount r:mapped s ->root_credit s ev rec cap ->Yjo ev rec[] ->Ya s(strlit "amount")amount ->evaluate(Yi guestFn_charge_gas,s)=(r,t) ->Yaf r ->root_credit t ev rec cap.
Proof.
intros M(Ch&Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YbNB s t ev rec[]amount ret M Ch Geo A Run)as(Ct&_);split;[exact Ct|].
destruct(Yj s ev 64)as[before]eqn:B;pose proof(proj1 Ch)as Ev.
destruct(Y05 s t ev before amount ret Ev A(YeI s ev 64 before Ev(Ycg s ev 64 M(proj1 Geo)ltac:(lia)eq_refl)B)Run)as(after&Cell&Debit).
destruct(YID s t ev ret Ev Run)as(_&Keep);pose proof(proj1(Yayc _ _ _ Geo))as Room.
unfold spendable,Ybj,Yj in*;rewrite Cell,Keep by(intro E;apply(f_equal w2n)in E;rewrite !YvZ in E by lia;lia);rewrite B in Gas;lia.
- exact(YyX s t _ _ _(YbND _ _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Lemma YbPk {F}(s:state 64 F)f xs p ls rt:code s=Yh ->(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->QJ.entry_call s f xs p ls rt ->exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs&Args&L&Tick).
assert(Fn:exists b,FLOOKUP Yh f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yi guestFn_charge_gas)|exists(Yi guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:K in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in K as(_&K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:_=shape_of ?arg|- _=>destruct(Yfh arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.
Theorem YbPl {F} root(start:state 64 F)site args ev rec cap:mapped start ->Yjo ev rec[] ->YcF root start(fun s=>root_credit s ev rec cap)site(strlit "charge_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Body End.
assert(Ms:mapped s)by(split;[exact(YP _ _(proj1 M)_ _ At)|rewrite(YbD _ _ _ _ At);exact(proj2 M)]).
destruct(YbPk s _ args p ls rt(proj1 Ms) (or_introl eq_refl)Enter)as(w&A).
destruct Enter as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
exact(YbPj(set_locals ls(dec_clock s))t ev rec cap w r Ms(YyX s(set_locals ls(dec_clock s))ev rec cap eq_refl Credit)Geo A Body End).
Qed.
End QaA3.
Module QaA4.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import Qd2 Qvo QGD QGh.
Theorem YbPm {F}(s t:state 64 F)ev rec tail offsets:YaM s ev rec tail ->Yjo ev rec tail ->globals t=globals s ->
(forall i,List.In i offsets ->i<280/\i<>104) ->
(forall addr,(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->spendable t ev<=spendable s ev ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch)Geo Gl R Writes Bound;destruct(Yayc _ _ _ Geo)as(Room&Head&Older).
assert(Keep:forall a,YaxR ev a ->memory t a=memory s a).
{ intros a H;apply Writes;intros i I;apply YSY;try assumption;exact(proj1(R i I)). }
assert(Flag:Ybj t ev 104=Ybj s ev 104).
{ unfold Ybj,Yj;rewrite Writes;[reflexivity|intros i I Eq;destruct(R i I)as(L&N);apply(f_equal w2n)in Eq;rewrite !YvZ in Eq by lia;lia]. }
assert(Bits:Ygh t ev rec=Ygh s ev rec).
{ unfold Ygh;rewrite Flag;unfold Ybj,Yj;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split;[split;[rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|]]|].
- apply(Yaxa s t ev rec _(YaxR ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YG0 t(ev,rec)+Ygt t tail<=YG0 s(ev,rec)+Ygt s tail).
rewrite(Y4C s t tail _ Older Keep);unfold YG0;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End QaA4.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QaA3 Q2w Qa9b Q4s QGh QaA4 Qmf Qap QaL QaG Qih.
Theorem YbPn {F}(s t:state 64 F)ev rec cap amount r:mapped s ->root_credit s ev rec cap ->Yjo ev rec[] ->Ya s(strlit "amount")amount ->evaluate(Yi guestFn_charge_state_gas,s)=(r,t) ->Yaf r ->root_credit t ev rec cap.
Proof.
intros M(Ch&Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YbO0 s t ev rec[]amount ret M Ch Geo A Run)as(Ct&_);split;[exact Ct|].
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 72)as[bank]eqn:B;destruct(Yj s ev 192)as[spill]eqn:S.
exact(N.le_trans _ _ _(YbNx s t ev reg bank spill amount ret(proj1 M) (proj1 Ch)A(YaMf s ev M(proj1 Geo)) (conj R(conj B S))Run)Gas).
- change(tag=strlit "EvmErr")in End;subst tag;exact(YyX s t _ _ _(YbO9 _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Theorem YbPo {F} root(start:state 64 F)site args ev rec cap:mapped start ->Yjo ev rec[] ->YcF root start(fun s=>root_credit s ev rec cap)site(strlit "charge_state_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Run End.
assert(Ms:mapped s)by(split;[exact(YP _ _(proj1 M)_ _ At)|rewrite(YbD _ _ _ _ At);exact(proj2 M)]).
destruct(YbPk s _ args p ls rt(proj1 Ms) (or_intror eq_refl)Enter)as(w&A).
destruct Enter as(vs&_&L&_);pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms) (gas_fee_lookup true)L)as ->.
set(en:=set_locals ls(dec_clock s))in*;exact(YbPn en t ev rec cap w r Ms(YyX s en _ _ _ eq_refl Credit)Geo A Run End).
Qed.
Definition YbPp:=panLang.Store(Yfs(strlit "ev")192)(panLang.Const(n2w 0)).
Lemma YbPq {F} root(start:state 64 F)ev rec cap:Yjo ev rec[] ->Yd0 root start(fun s=>root_credit s ev rec cap)YbPp.
Proof.
intros Geo s r t At(Ch&Gas)Run Flow.
assert(N:r=None).
{ destruct r as[[| | | |v|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(Ymq YbPp eq_refl _ _ _ Run)|exact(YbNC _ _ _ _ _ _ Run)]. }
subst r;destruct(Ybl _ _ _ _ Run)as(_&G).
destruct(YbK _ _ _ _ _ _(YdC s _ ev 192(proj1 Ch)) (eq_refl:eval s(panLang.Const(n2w 0))=_)Run)as(_&Zero&Keep).
pose proof(proj1(Yayc _ _ _ Geo))as Room.
assert(Other:memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w)by(apply Keep;intro E;apply(f_equal w2n)in E;rewrite !YvZ in E by lia;lia).
assert(S:spendable t ev<=spendable s ev)by(unfold spendable,Ybj,Yj;rewrite Other,Zero;cbn;lia).
split;[|lia];apply(proj1(YbPm s t ev rec[] [192]Ch Geo G ltac:(intros i[<-|[]];split;lia)ltac:(intros a Away;apply Keep;apply Away;left;reflexivity)S)).
Qed.
End QaA5.
Module QA0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbu QDU Qah QJ Qaf Qao QN QT QdN Qds Qir.
Fixpoint invariant_sites(leaf:prog 64->bool)(p:prog 64):list(prog 64):=if leaf p then[p]else match p with|Seq a b|If _ a b=>invariant_sites leaf a++invariant_sites leaf b|Dec _ _ _ b|While _ b=>invariant_sites leaf b|DecCall _ _ _ _ b=>p::invariant_sites leaf b|Call _ _ _=>[p]
|_=>[]end.
Theorem YbPr {F} root(start:state 64 F) (P:state 64 F->Prop)
(same:forall s t,Yy t=Yy s ->P s ->P t)leaf callee p:YeN leaf callee p=true ->
(forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->Yd0 root start P q) ->
(forall q f args,List.In q(invariant_sites leaf p) ->callee f=true ->YN q f args ->YcF root start P q f args) ->Yd0 root start P p.
Proof.
induction p;cbn[YeN invariant_sites];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ L _;exact(L q(or_introl eq_refl)H)|]end;try discriminate.
- intros Q L C;apply YbMe;[exact same|auto].
- rewrite andb_true_iff;intros(A&B)L C;apply YbMc;[apply IHp1|apply IHp2];try assumption;intros;eapply L||eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(A&B)L C;apply YbMd;[apply IHp1|apply IHp2];try assumption;intros;eapply L||eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(K&Q)L C;apply YbMj;[exact same|exact K|auto].
- destruct o as[[dst[h|]]|];try discriminate;rewrite andb_true_iff;intros(D&K)L C.
apply YbMg;[exact same|exact D|apply C;[left;reflexivity|exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K&Q)L C;apply YbMf;[exact same|apply C;[left;reflexivity|exact K|split;reflexivity]|].
apply IHp;[exact Q|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End QA0.
Module QgI.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QdN Qax Qag Qcc Qbt Qah QcD QA0 Qbe.
Definition YbPs f:=bool_decide(f=strlit "charge_gas").
Definition YbPt:=excludes_site(fun _=>false)(fun f=>negb(YbPs f)).
Definition YbPu(p:prog 64):=YbPt p&&Ypt p&&keeps_key(strlit "ev")Ymw p&&keeps_key(strlit "cur_cont")Ymw p.
Definition YbPv:=YeN YbPu Ymw.
Definition YbPw f:=match FLOOKUP Yh f with|Some(_,(p,_))=>YbPv p|None=>false end.
Definition Yhh:=Yi guestFn_run_precompile.
Definition Ylr:=arithmetic_read_only no_reads.
Definition YbPx:=YeN Ylr YbPw Yhh.
Example complete_precompile_funding_plan:YbPx=true.
Proof. vm_compute;reflexivity. Qed.
End QgI.
Module Q89.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QgI QdN QA0 Qbe QcD QaA3 Qbn.
Definition YbPy {F}(p:prog 64)(s:state 64 F)ev rec:=forall a,List.In a(YbOE ev rec) ->Ye0 p s a.
Lemma YbPz {F} root(start:state 64 F)p ev rec cap:code start=Yh ->Ylr p=true ->Yd0 root start(fun s=>root_credit s ev rec cap)p.
Proof.
intros C Q s r t At Fund E _;apply(YyX s t _ _ _);[|exact Fund].
exact(Ydq _(@Yhb F)p Q s t r(YP _ _ C _ _ At)E).
Qed.
Local Opaque Yh guestAst Yhh YbPv.
Local Opaque YbPw.
End Q89.
Module Qn3.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QdN Qax Qag Qcc Qbt Qah QcD QA0 Qbe.
Import words.
Import asm.
Import panLang.
Import Qdj Qak.
Open Scope N_scope.
Definition YbQ0(p:prog 64):=match p with panLang.Store(Op Add[Var Global name;Const i])(Const w)=>bool_decide(name=strlit "ev") &&bool_decide(i=n2w 192) &&bool_decide(w=n2w 0)|_=>false end.
Definition YDt f:=bool_decide(f=strlit "set_delegation") ||bool_decide(f=strlit "prepare_dispatch").
Definition YbQ1 f:=bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas").
Definition YbQ2 f:=negb(YDt f||YbQ1 f).
Definition YbQ3 p:=excludes_site YbQ0 YbQ2 p&&Ypt p&&keeps_key(strlit "ev")Ymw p&&keeps_key(strlit "cur_cont")Ymw p.
Definition YbQ4 p:=YbQ0 p||YbQ3 p.
Definition YbQ5:=YeN YbQ4 Ymw.
Definition YbQ6(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))f:=match FLOOKUP tab f with Some(_,(p,_))=>YbQ5 p|None=>false end.
Definition depth_call f:=if YDt f then YbQ6 Yh f else Ymw f.
End Qn3.
Module QaA6.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QdU Qay.
Local Opaque evaluate.
Import QbJ QaC Qg5 Qa5 Qa2P Qa3R QjU Qjb QP6 QZ QaG Qak QaL Qaw Qah QcD QcJ Qa3S Qa5q Qa5t QQ Qap.
Import Parameters.
Theorem YbQ7 {F}(s t:state 64 F)pc len r:mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->evaluate(YagU,s)=(r,t) ->
(r=None ->w2n len<=w2n pc+33*Yagk s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s)as k eqn:K;revert s K.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->pc t r M P N Run.
change(evaluate(While Yago YQ2,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Yago)as[[[flag]| | ]|]eqn:G;try solve[injection Run as<- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ injection Run as<- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn[Yago eval]in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0)eqn:Zero;[injection Run as<- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(YQ2,dec_clock s))as[[exit|]u]eqn:Step.
{ pose proof(Yiq YQ2 eq_refl _ _ _ Step)as Fall;destruct exit;try contradiction;injection Run as<- <-;split;discriminate. }
destruct(YavK(dec_clock s)u pc P Step)as(d&Width&Next).
pose proof(Yo2(strlit "n")YQ2 0 eq_refl(dec_clock s)len N)as Nu;rewrite Step,(proj1 WORD_ADD_0)in Nu.
assert(Lt:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Step)as C;cbn[clock dec_clock set_clock]in C;lia).
destruct(IH _ Lt u eq_refl(pc+d)%w t r(YQ _ _ _ _ Step M)Next Nu Run)as(Done&NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(Yagl(dec_clock s)u M Step)as Drop;change(Yagk(dec_clock s))with(Yagk s)in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le(w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qa5s QaY Qaw Qdr.
Theorem YbQ8 {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->evaluate(Yi guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite Yavb in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&u&last&Args&Look&Alloc&Body&End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact(YQ _ _ _ _ Alloc M).
assert(Le:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Yqx _ _ _ _ _ _ Body)as(vs2&p&local&sh&val&z&A&L&Clear&Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init&v& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(P:Ya st0(strlit "pc")(n2w 0) /\Ya st0(strlit "n")len)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0)by exact(YQ _ _ _ _ Clear Me).
change(evaluate(Seq YagU YavZ,st0)=(Some(panSem.Return ret),v))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(YagU,st0))as[r mid]eqn:ScanLoop.
destruct(YbQ7 st0 mid(n2w 0)len r M0(proj1 P)(proj2 P)ScanLoop)as(Bound&NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*Yagk st0)in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold Yagk;destruct(eval st0 Yagj)as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary YbQ9 {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->evaluate(Yi guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(YbQ8 s t len ret M L E)as Bound.
let bound:=eval vm_compute in(33*(heapEnd-sourceBase))in change(w2n len<=bound)in Bound.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End QaA6.
Module QiW.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 Qa5t Qa5q Qa5s QaA6 QQ Q0L QYC Qgp QnO Qk5 Qa8.
Lemma YbQA {F}(s t:state 64 F)msg len ret:mapped s ->Ya s(strlit "msg")msg ->Yj s msg 120=panSem.Word len ->evaluate(Y0V,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map)as C.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybe s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
exact(YbQ9 entry z len rv Map eq_refl Call).
Qed.
Theorem YbQB {F}(s t:state 64 F)msg fp sp len ret:mapped s ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj s msg 120=panSem.Word len ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(Yj s msg 40)as[gas]eqn:G;destruct(Yj s msg 48)as[bank]eqn:B.
destruct(YawO s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)as(u&last&e&_&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yj u msg 120=panSem.Word len).
{ unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len. }
exact(YbQA u last msg len ret(MapU Map)Mu Lu Run).
Qed.
Theorem YGE {F}(s t:state 64 F)ev msg fp sp len ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj s msg 120=panSem.Word len ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yh(strlit "frame_new")=Some([(strlit "msg",One)],(Yi guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
exact(YbQB entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End QiW.
Module QdJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qtl Qah Qaw Qay Qa4 Qc5.
Import extra.
Import option.
Import QeY QmJ QaK QaN Qe8 Qa4 QJ Qam Qat QaE QcS Qbp QCW Qfv Qaa QQ QaO Qhm Qbr QaY Qaw Qad Qap Qau QZ.
Import Parameters.
Fixpoint YbQC(key:mlstring) (p:prog 64):bool:=match p with|panLang.Return(Var Local k)=>bool_decide(k=key)
|Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&YbQC key b|Seq p q=>framed key p&&YbQC key p&&YbQC key q|If _ a b=>YbQC key a&&YbQC key b|_=>all_returns(fun _=>false)p end.
Lemma YbQD {F} key p:YbQC key p=true ->forall(s t:state 64 F)ret out,Ya s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn[YbQC];intro Q;intros st t ret out Ptr E;try solve[exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@YMo F(fun _=>false) (fun _=>False)ltac:(intros expr Impossible;discriminate Impossible)p Q st t ret E)end].
- apply Bool.andb_true_iff in Q as(D&B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&Tail&_);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr.
- apply Bool.andb_true_iff in Q as(A&B);apply Bool.andb_true_iff in A as(K&A).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold Ya;rewrite(Ybi key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as(A&B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as(D&B);apply bool_decide_spec in D.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&x&z&u&_&_&_&Tail&_);eapply(IHp B);[|exact Tail].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Ptr in E;destruct(_<=?_)in E;[injection E as<- _;reflexivity|discriminate E].
Qed.
Definition Y2N:=match Ybf with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:Ybf=Seq panLang.Skip(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y2N) /\
YbQC(strlit "out")Y2N=true.
Proof. vm_compute;auto. Qed.
Theorem YAW {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Ybf,s)=(Some(panSem.Return ret),t) ->exists out,ret=ValWord out/\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\
(w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&value&mid&u&Args&Look&Call&Tail&_).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(N:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(YdU entry mid(n2w 96)value C N Call)as(out&Heap&Room&Hi& -> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:Ya st(strlit "out")out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
pose proof(YbQD _ _(proj2 wrapper_allocation)_ _ _ out Ptr Tail)as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(Yab out(n2w 96)))in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End QdJ.
Module Qe9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qtl Qah Qaw Qay Qa4 Qc5.
Import extra.
Import option.
Import QeY QmJ QaK QaN Qe8 Qa4 QJ Qam Qat QaE QcS Qbp QCW Qfv Qaa QQ QaO Qhm Qbr QaY Qaw Qad Qap Qau QZ.
Import Parameters.
Import QdJ.
Definition YbQE {F} key(p:prog 64):=forall(s t:state 64 F)r w,Ya s key w ->evaluate(p,s)=(r,t) ->match r with None=>Ya t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.
Lemma YbQF {F} key tag name h f args:key<>name ->@YbQE F key h ->
@YbQE F key(Call(Some(None,Some(tag,(name,h))))f args).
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
Fixpoint checked_return depth key(p:prog 64):bool:=if YbQC key p&&framed key p then true else
match depth with O=>false|S d=>match p with|Seq a b|If _ a b=>checked_return d key a&&checked_return d key b|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q|Call(Some(None,Some(_,(k,q))))_ _=>bool_decide(key<>k)&&checked_return d key q|_=>false end end.
Lemma YbQG {F} depth key p:checked_return depth key p=true ->@YbQE F key p.
Proof.
revert p;induction depth as[|d IH];intros p;cbn[checked_return];destruct(YbQC key p&&framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as(A&B);destruct r as[res|];[destruct res;try exact Logic.I;eapply YbQD;eassumption|unfold Ya;rewrite(Ybi _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+intros Q;apply Bool.andb_true_iff in Q as(D&Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as[res|];[destruct res;try exact Logic.I|].
*destruct(returned_decl _ _ _ _ _ _ _ Run)as(newval&u&_&R&_);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
*destruct(YdV _ _ _ _ _ _ Run)as(newval&u&_&R& ->);apply YcI;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
+intros Q;apply Bool.andb_true_iff in Q as(A&B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection Run as<- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _(IH _ A _ _ None _ P L)Run)].
+intros Q;apply Bool.andb_true_iff in Q as(A&B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[b]| |]|];try solve[injection Run as<- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+destruct o as[[[dst|][[tag[name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as(D&Q);apply YbQF;[apply bool_decide_spec in D;exact D|apply IH,Q].
+intro Q;apply Bool.andb_true_iff in Q as(D&Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as[res|];[destruct res;try exact Logic.I|].
*destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&newval&z&u&_&_&_&R&_);eapply(IH _ Q _ _(Some(panSem.Return _))w);[|exact R].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
*destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&newval&z&u&_&_&_&R& ->);apply YcI;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact P.
Qed.
Definition YbQH:=match Yi guestFn_frame_open with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yay:=match Ycj with Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12(strlit "child")YbQH=true/\checked_return 12(strlit "child")Yay=true.
Proof. vm_compute;auto. Qed.
Definition YbQI {F} (s:state 64 F):=exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp/\w2n fp<=w2n sp/\w2n sp<=scratchEnd.
Lemma YbQJ {F} (s t:state 64 F)ret:code s=Yh ->YbQI s ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame/\YH frame.
Proof.
intros C(fp&sp&Fp&Sp&Low&Order&High)E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&z&_&Bind&_).
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&v&mid&u&_&Look&Call&Tail&_).
assert(D:FLOOKUP Yh(strlit "frame_new")=Some([(strlit "msg",One)],(Yi guestFn_frame_new,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yaj st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YaMe en mid fp sp v C Fp Sp Low Order High Call)as(frame& -> &Record&_).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YbQG 12(strlit "child")YbQH(proj1 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.
Theorem YbQK {F} (s t:state 64 F)ret:code s=Yh ->YbQI s ->evaluate(Ycj,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame/\YH frame.
Proof.
intros C Arena E;cbv[Ycj Yi guestFn_process_message body]in E;lazymatch type of E with evaluate(Seq ?p _,_) =_=>set(gate:=p)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s))as[[r|]a]eqn:Guard.
{ injection E as -> ->;exfalso;exact(@YMo F(fun _=>false) (fun _=>False)ltac:(intros expr Bad;discriminate Bad)gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try discriminate Guard end.
destruct(negb _)in Guard.
{ rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip)in Guard;injection Guard as<-.
rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(pv&z&_&B&_).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cv&z' &_&Bind&_).
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&v&mid&u&_&Look&Call&Tail&_).
assert(D:FLOOKUP Yh(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yi guestFn_frame_open,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yaj st _ _ _ _ _ _ _ _ C D Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
destruct(YbQJ en mid v C Arena Call)as(frame& -> &Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(YbQG 12(strlit "child")Yay(proj2 child_return_checks)st u(Some(panSem.Return ret))frame ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)end.
Qed.
End Qe9.
Module QlW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC.
Definition YbQL:=Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))root_open.
Definition YbQM:=Dec(strlit "parent")One(Var Global(strlit "ev"))YbQL.
Definition YbQN:=Seq panLang.Skip YbQM.
Definition YbQO:=Cmp asm.Lower(Const(n2w 1024))(panLang.Load One(Op asm.Add[loc "msg";Const(n2w 128)])).
Definition YbQP:=If YbQO(Raise(strlit "EvmErr")(Const(n2w 7)))panLang.Skip.
Definition YbQQ(p:prog 64):=match p with DecCall _ _ f[_;Const w]_=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition YbQR(p:prog 64):=match p with Dec _ _ _ b=>YbQQ b|_=>false end.
Definition YbQS(p:prog 64):=match p with Dec _ _ _ b=>YbQR b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>YbQS b|_=>false end.
Example root_parent_chain:YpW YbQQ YbQL/\YpW YbQR YbQM/\
YpW YbQS YbQN/\YpW guard_header Ycj.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque root_open.
Lemma YbQT {F}(s t:state 64 F):evaluate(YbQP,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[YbQP evaluate_body];destruct(eval s YbQO)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End QlW.
Module QoL.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QbC QgP QJm QaK Qdj Qat QaE Qaa QlW.
Definition YbQU {F}(s:state 64 F)msg:=Y8 s/\w2n msg+176<=scratchStart/\Ybj s msg 40<=200000000.
Lemma YbQV {F}(s t:state 64 F)msg:Yy t=Yy s ->YbQU s msg ->YbQU t msg.
Proof.
intros Eq((hp&fp&sp&Ptr&Ord) &Range&Gas);unfold Yy in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold YaK;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold Ybj,Yj in*;rewrite Mem;exact Gas]].
Qed.
End QoL.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import QgI QdN QA0 Qbe QcD QaA3 Qbn Qdj Qn3 QaA5 Q89 Qds QgP QoL.
Lemma YbQW p:YbQ0 p=true ->p=YbPp.
Proof.
intro H;unfold YbQ0 in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K&I) &W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
Local Opaque Yh YaY YbQ5.
End QaA7.
Module QQB.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab Qmy QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY.
Definition YbQX:prog 64:=Store(Yfs(strlit "ev")200)(Var Local(strlit "used")).
Definition YbQY:prog 64:=Store(increment(strlit "msg")(n2w 48))(Ya9(strlit "ev")72).
Import asm.
Import panLang.
Definition YbQZ(p:prog 64):=match p with Store(Op Add[Var Global e;Const i])(Var Local used)=>bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition YbQa(p:prog 64):=match p with Store(Op Add[Var Local m;Const i])(panLang.Load One(Op Add[Var Global e;Const j]))=>bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition YZh p:=Ylr p||(YbQZ p||YbQ0 p||YbQa p).
Import QaA7.
Lemma YbQb p:(YbQZ p||YbQ0 p||YbQa p)%bool=true ->p=YbQX \/p=YbPp \/p=YbQY.
Proof.
intros Q;apply orb_true_iff in Q as[Q|Q].
- apply orb_true_iff in Q as[Q|Q];[left|right;left;exact(YbQW p Q)].
unfold YbQZ in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as((A&B) &C);apply bool_decide_spec in A,B,C;subst;reflexivity.
- right;right;unfold YbQa in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as(((A&B) &C) &D);apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition YbQc f:=YDt f||bool_decide(f=strlit "frame_state_gas_used").
Example direct_prepare_plan:YeN YZh YbQc YaY=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbQd {F}(en:state 64 F)ev rec:=forall s msg,reached YaY en YbQY s ->YpN s ev rec ->Ya s(strlit "msg")msg ->(rec+n2w 16)%w<>(msg+n2w 48)%w.
Lemma YKn {F} a v(s t:state 64 F)r:evaluate(Store a v,s)=(r,t) ->YaX r ->r=None.
Proof. intros Run Flow;destruct r as[[| | | |x|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(Ymq(Store a v)eq_refl _ _ _ Run)|exact(YbNC _ _ _ _ _ _ Run)]. Qed.
Lemma YbQe {F} off value(s t:state 64 F)ev rec:mapped s ->YpN s ev rec ->w2n rec+104<=w2n ev ->YdT ev ->off<=216 ->evaluate(Store(Yfs(strlit "ev")off)value,s)=(None,t) ->YpN t ev rec.
Proof.
intros M(E&R&Tag)Gap(Room&Cells)Small Run;destruct(Ybl _ _ _ _ Run)as(_&G).
unfold YpN;rewrite G;split;[exact E|split;[exact R|unfold Yj]].
assert(L:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by lia;lia).
rewrite(Yr6 s t _ _ _(w2n ev)M(YdC s _ ev off E)L Run);[exact Tag|rewrite Yq by lia;lia].
Qed.
Lemma YbQf {F}(en s t:state 64 F)ev rec:mapped s ->YpN s ev rec ->YdT ev ->YbQd en ev rec ->reached YaY en YbQY s ->evaluate(YbQY,s)=(None,t) ->YpN t ev rec.
Proof.
intros M Root(_&Cells)Layout At Run;destruct Root as(E&R&Tag).
destruct(Yj s ev 72)as[w]eqn:V.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(YeI s ev 72 w E D V)as Read.
assert(Arg:exists msg,Ya s(strlit "msg")msg).
{ pose proof Run as A;unfold YbQY in A;rewrite evaluate_eqn in A;cbn[evaluate_body increment eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "msg"))as[[[m]| |]|]eqn:L;try discriminate A;exists m;exact L. }
destruct Arg as(msg&Msg);destruct(Ybl _ _ _ _ Run)as(_&G).
destruct(YbK s t _ _ _ _(Ybe s _ msg(n2w 48)Msg)Read Run)as(_&_&Keep).
unfold YpN;rewrite G;split;[exact E|split;[exact R|unfold Yj;rewrite Keep;[exact Tag|exact(Layout s msg At(conj E(conj R Tag))Msg)]]].
Qed.
End QQB.
Module QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend(d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint YNY(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with|[]=>mark p|d::rest=>match descend d p with Some q=>YNY rest mark q|None=>false end end.
Fixpoint unique_route(ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with|[]=>p=goal/\mark goal=true|d::rest=>match descend d p with Some q=>YpW(YNY rest mark)p/\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with|[]=>p=q/\ entry=last|d::rest=>exists b u,descend d p=Some b/\child_run p entry b u/\follows_route rest b u q last end.
Lemma YbQg ds mark p goal:unique_route ds mark p goal ->YNY ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn[unique_route YNY]in*;[destruct H as[->M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem YeG {F} ds mark body goal(start last:state 64 F):unique_route ds mark body goal ->code start=Yh ->reached QG.entry_call start goal last ->exists entry,reached QG.entry_call start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route]in H;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail).
destruct(IH b Tail C R)as(u&At&Steps).
destruct(Yko _ _ _ _ _ Parents C At(YbQg _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End QaX.
Module Qbw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC QaX QaO.
Fixpoint slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b|_,_=>false end.
Lemma Yma {F} rest mark key sh f args b target(s u:state 64 F):unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=Yh ->child_run(DecCall key sh f args b)s b u ->exists body ls rt val z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var key val(set_locals(locals s)z).
Proof.
intros(((Decl&_) &_) &Tail)C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb2W(YNY rest mark)YlH Decl _ _ _ _ _ _ C E(YbQg _ _ _ _ Tail))as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma Yfi {F} p(s:state 64 F)b u:code s=Yh ->child_run p s b u ->code u=Yh.
Proof. intros C Edge;exact(YP p s C _ _(reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque Yh guestAst evaluate.
Lemma Y2o(key name:mlstring) (v0:panSem.v 64)tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab|+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem Ymc {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->slot_route key ds p=true ->code s=Yh ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yh)by(exact(Yfi _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;apply andb_true_iff in Frame as(Safe&Next);rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(Ybi _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y2o;exact Safe.
+destruct(Yma _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y2o;exact Safe.
Qed.
End Qbw.
Module QaA8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw.
Section LocalReach.
Variable key:mlstring.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint scoped_slot(p:prog 64):bool:=match p with|Seq a b=>framed key a&&scoped_slot a&&scoped_slot b|If _ a b=>scoped_slot a&&scoped_slot b|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_slot b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k)) &&scoped_slot b|Store _ _=>true|_=>excludes_site mark allow p end.
Local Opaque Yh evaluate.
Theorem YbQh {F} p:scoped_slot p=true ->forall(s t:state 64 F)q,code s=Yh ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Check At);congruence];destruct(Ya2 _ _ _ _ At)as[(_& ->)|(a&u&Step&More)];try reflexivity;pose proof(Yfi _ _ _ _ C Step)as Cu;cbn[scoped_slot]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D&Ok);inversion Step;subst.
rewrite(IHp Ok _ _ _ Cu More Q);apply Y2o,D.
- inversion Step.
- destruct Check as((Fr&L) &R);inversion Step;subst.
+exact(IHp1 L _ _ _ Cu More Q).
+rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybi;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Allowed&D) &Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _ Cu Safe More);congruence.
+rewrite(IHp Ok _ _ _ Cu More Q);apply Y2o,D.
Qed.
End LocalReach.
End QaA8.
Module QjO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qax Qdj.
Open Scope N_scope.
Definition YbQi(p:prog 64):bool:=match p with|Raise tag e=>bool_decide(tag=strlit "EvmErr") &&match e with Const w=>bool_decide(w=n2w 1)|_=>true end|_=>false end.
Fixpoint source_callees(p:prog 64):list funname:=match p with Seq a b|If _ a b=>source_callees a++source_callees b|While _ b|Dec _ _ _ b=>source_callees b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::source_callees b|Call _ f _=>[f]|_=>[]end.
Definition YbQj names:=let kept f:=existsb(fun g=>bool_decide(f=g))names in
let calls:=flat_map(fun d=>if kept(fst d)then source_callees(fst(snd(snd d)))else[])(functions guestAst)in
filter(fun f=>kept f||existsb(fun g=>bool_decide(f=g))calls)(map fst(functions guestAst)).
Fixpoint grow_preparation k names:=match k with O=>names|S n=>grow_preparation n(YbQj names)end.
Definition YbQk:=Eval vm_compute in grow_preparation 30[strlit "depth0_prepare"].
Definition YbQl(f:funname):=existsb(fun g=>bool_decide(f=g))YbQk.
Example closed_preparation_members:forallb(YaG YbQi YbQl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example preparation_revert_source_check:excludes_site YbQi YbQl YaY=true.
Proof. vm_compute;reflexivity. Qed.
End QjO.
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
Import SourceSemantics Parameters.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU.
Local Opaque evaluate.
Import QpU.
Import QhO.
Import QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Local Opaque Yh.
Import Qap.
Import QcZ QYC QQ QnO QFf QQJ Qk5 Qdr Qc7 Qgp QbD QbH QbI QWv Qa5r QnL.
Lemma YbQm {F}:@YOp F YbPa.
Proof.
intros f H vs pc ls sh L s t ret M A Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yd2 _ _ _ _ _ _ _ _ YzS L)as(n&_&Arg& ->).
exact(YaBj(set_locals ls s)t n ret A(proj1 M)Arg Run).
- assert(Fn:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
exact(YazG(set_locals ls s)t ret(proj1 M)A Run).
Qed.
Definition YbQn:=List.fold_left Yqn[strlit "scratch_mark";strlit "frame_mem_mark"]YbPc.
Lemma YbQo {F}:@YOp F YbQn.
Proof. apply YaD9;apply YaD9;apply YbQm. Qed.
Example frame_new_arenas_checked:arena_check YbQn(Yi guestFn_frame_new)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbQp {F}:@YaD2 F(Yi guestFn_frame_new).
Proof. exact(Yv9 _ YbQo _ frame_new_arenas_checked). Qed.
Theorem YbQq {F} (s t:state 64 F)child parent kind msg ret:code s=Yh ->Y8 s ->child_arena s child ->Yqo s ->Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaMg,s)=(Some(panSem.Return ret),t) ->exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ scratchStart<=w2n rec.
Proof.
intros C(hp&f&high& (_&Fb&Sb) &_&_&Floor&_) (fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyZ(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=Yqi(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y48 v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(Yawh entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
exists rec;split;[exact Cur|];rewrite Fp in Fb;injection Fb as<-;exact(N.le_trans _ _ _ Floor Above).
Qed.
End QaA9.
Module QaAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qah QcD Qrx QlJ QoM QU Qg5 QbH.
Open Scope N_scope.
Import lemmas.
Import extra.
Import QtQ.
Fixpoint template_ceiling(limits:mlstring->option N) (p:template):option N:=match p with|literal n=>Some n|local k=>limits k|plus l r=>match template_ceiling limits l,template_ceiling limits r with|Some a,Some b=>Some(a+b)|_,_=>None end|product l r=>match template_ceiling limits l,template_ceiling limits r with|Some a,Some b=>Some(a*b)|_,_=>None end|lower _ _=>None end.
Definition YbQr {F} (s:state 64 F)limits:=forall k n w,limits k=Some n ->Ya s k w ->w2n w<=n.
Lemma YbQs {F} (s:state 64 F)limits:YbQr s limits ->forall pat n w,template_ceiling limits pat=Some n ->eval s(expression pat)=Some(ValWord w) ->w2n w<=n.
Proof.
intros Holds pat;induction pat;intros bound w C E;cbn[template_ceiling]in C;try discriminate.
- injection C as<-;injection E as<-;rewrite w2n_n2w;apply N.Div0.mod_le.
- exact(Holds _ _ _ C E).
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as<-.
change(eval s(Op Add[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X,
(eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord w))in E;injection E as<-.
rewrite(proj1 WORD_ADD_0);change(w2n(n2w(w2n x+w2n y):word 64)<=a+b).
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as<-.
change(eval s(Panop Mul[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X,
(eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x*y)%w)=Some(ValWord w))in E;injection E as<-.
change(w2n(n2w(w2n x*w2n y):word 64)<=a*b);rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.mul_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
Qed.
Definition YbQt(k:mlstring):option(bool*N):=if decide(k=strlit "q")then Some(true,216)else if decide(k=strlit "r")then Some(true,352)else if decide(k=strlit "vn")then Some(true,144)else if decide(k=strlit "un")then Some(true,0)else if decide(k=strlit "n")then Some(false,8)else if existsb(fun x=>bool_decide(k=strlit x)) ["i";"j";"m"]then Some(false,16)else None.
Definition YbQu(ws:N) (v:bool*N):=if fst v then ws+snd v else snd v.
Definition YbQv ws k:=option_map(YbQu ws)(YbQt k).
Fixpoint relative_ceiling(p:template):option(bool*N):=match p with|literal n=>Some(false,n)|local k=>YbQt k|plus l r=>match relative_ceiling l,relative_ceiling r with|Some(false,x),Some(b,y)|Some(b,x),Some(false,y)=>Some(b,x+y)|_,_=>None end|product l r=>match relative_ceiling l,relative_ceiling r with|Some(false,x),Some(false,y)=>Some(false,x*y)|_,_=>None end|lower _ _=>None end.
Lemma YbQw p b n ws:relative_ceiling p=Some(b,n) ->template_ceiling(YbQv ws)p=Some(YbQu ws(b,n)).
Proof.
revert b n;induction p;intros flag cap H;cbn[relative_ceiling]in H;try discriminate.
- injection H as<- <-;reflexivity.
- cbn[template_ceiling];unfold YbQv;rewrite H;reflexivity.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;injection H as<- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);cbn[YbQu fst snd];f_equal;lia.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;injection H as<- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);reflexivity.
Qed.
Definition YbQx pat:=match relative_ceiling pat with|Some(true,n)=>n+8<=?640|_=>false end.
Example division_addresses_fit:forallb YbQx YaeH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbQy {F} (s:state 64 F)ws pat dst:YbQr s(YbQv ws) ->List.In pat YaeH ->eval s(expression pat)=Some(ValWord dst) ->w2n dst+8<=ws+640.
Proof.
intros Bounds Member Addr;pose proof division_addresses_fit as Checked.
apply forallb_forall with(x:=pat)in Checked;[|exact Member].
unfold YbQx in Checked;destruct(relative_ceiling pat)as[[[]n]|]eqn:Cap;try discriminate.
apply N.leb_le in Checked.
pose proof(YbQs s _ Bounds pat _ dst(YbQw _ _ _ ws Cap)Addr)as Hi.
cbn[YbQu fst snd]in Hi;lia.
Qed.
End QaAA.
Module QaAB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qah QcD Qrx QlJ QoM QU Qg5 QbH.
Open Scope N_scope.
Import lemmas.
Import extra.
Import QtQ.
Import panProps.
Import Qpx QaO QbB QaAA QQ.
Definition YbQz:=fmap mlstring shape.
Definition YbR0 {F} (G:YbQz) (s:state 64 F):=forall k sh,FLOOKUP G k=Some sh ->YI7 s k=Some sh.
Lemma YbR1 {F} G(s u:state 64 F)k v sh:YbR0 G s ->shape_of v=sh ->YbR0(G|+ (k,sh))(set_var k v(set_locals(locals s)u)).
Proof.
intros Env Shape x h;unfold YI7;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[intros[= <-];cbn;congruence|apply Env].
Qed.
Lemma lexical_after {F} G p(s t:state 64 F)r:YbR0 G s ->shape_checked p=true ->evaluate(p,s)=(r,t) ->resumes r ->YbR0 G t.
Proof. intros Env Q E Ok k sh B;rewrite(YbFR k p Q _ _ _ E Ok);apply Env,B. Qed.
Definition YbR2(G:YbQz) (e:exp 64):bool:=if Yae6 e then true else match e with|Var Local k=>match FLOOKUP G k with Some One=>true|_=>false end|RField i(Var Local k)=>match FLOOKUP G k with Some(Comb[One;One])=>i<?2|_=>false end|_=>false end.
Lemma YbR3 {F} G e(s:state 64 F)v:YbR0 G s ->YbR2 G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YbR2;destruct(Yae6 e)eqn:Pure;[intros _;apply Yae7,Pure|].
destruct e;try discriminate.
- destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YI7 in Env;change(FLOOKUP(locals s)m=Some v)in E;rewrite E in Env;injection Env as S;apply Yfh,S.
- destruct e;try discriminate;destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate.
destruct sh as[|xs| ];try discriminate;destruct xs as[|x xs];try discriminate;destruct x;try discriminate;destruct xs as[|y xs];try discriminate;destruct y;try discriminate;destruct xs;try discriminate.
intros Small E;apply N.ltb_lt in Small;specialize(Env _ _ K);unfold YI7 in Env.
destruct(FLOOKUP(locals s)m)as[v0|]eqn:V;[|discriminate];injection Env as Shape.
destruct(YHR _ Shape)as(a&b& ->).
cbn[eval]in E;rewrite V in E;assert(n=0 \/n=1)by lia;destruct H as[->| ->];injection E as<-;eauto.
Qed.
Fixpoint typed_writes(G:YbQz) (p:prog 64):bool:=if arithmetic_body(arithmetic_function 4)p then true else match p with|Store a e=>YbR2 G e&&YaeI a e|Seq a b=>shape_checked a&&typed_writes G a&&typed_writes G b|If _ a b=>typed_writes G a&&typed_writes G b|While _ b=>shape_checked b&&typed_writes G b|Dec k sh _ b=>typed_writes(G|+ (k,sh))b|DecCall k sh f _ b=>arithmetic_function 4 f&&typed_writes(G|+ (k,sh))b|_=>false end.
Example division_stores_typed:typed_writes FEMPTY(Yi guestFn_divmnu)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate Yh arithmetic_function arithmetic_body.
Section Soundness.
Context {F:Type} (root:prog 64) (start:state 64 F) (cell:word 64).
Definition YbR4 G p:=forall s t r,reached root start p s ->YbR0 G s ->evaluate(p,s)=(r,t) ->memory t cell=memory s cell.
Lemma YbR5 G test body:shape_checked body=true ->YbR4 G body ->YbR4 G(While test body).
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
Hypothesis Code:code start=Yh.
Hypothesis Region:forall pat e s dst,List.In pat YaeH ->reached root start(Store(expression pat)e)s ->eval s(expression pat)=Some(ValWord dst) ->cell<>dst.
Lemma YbR6 p:forall G,typed_writes G p=true ->YbR4 G p.
Proof.
induction p;intros G Q.
all:cbn[typed_writes]in Q.
all:match type of Q with context[if arithmetic_body _ ?cmd then _ else _] =>destruct(arithmetic_body(arithmetic_function 4)cmd)eqn:Pure;
[intros st t r Site Env E;exact(f_equal(fun x=>fst x cell)(YTh _(@Ytn F 4)_ Pure _ _ _(YP _ _ Code _ _ Site)E))|]end.
all:try lazymatch type of Q with false=true=>discriminate Q end.
all:try match goal with|- YbR4 _(While _ _) =>apply andb_true_iff in Q as(Fr&Ok);apply YbR5;[exact Fr|apply IHp,Ok]end.
all:intros st t r Site Env E;pose proof(YP _ _ Code _ _ Site)as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
exact(IHp _ Q _ _ _(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ V S)) (YbR1 G st st _ _ _ Env(eq_sym S))B).
- apply andb_true_iff in Q as(Scalar&Addr);apply existsb_exists in Addr as(pat&Member&Match);apply YaeB in Match;subst e.
destruct(eval st(expression pat))as[[[dst]| | ]|]eqn:A;try solve[injection E as<- <-;reflexivity].
destruct(eval st e0)as[v|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(YbR3 _ _ _ _ Env Scalar V)as(w& ->).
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
pose proof(f_equal(fun x=>fst x cell)(Ytn 4 _ A _ _ _ _ L(set_locals ls(dec_clock st))u o C H))as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
destruct(_&&_)%bool eqn:Shapes;[|injection E as<- <-;exact Mem].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:U;injection E as<- <-.
exact(eq_trans(IHp _ B _ _ _(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry H S T)) (YbR1 G st u _ _ _ Env S)U)Mem).
Qed.
End Soundness.
Theorem YbR7 {F} (s t:state 64 F)ws cell r:code s=Yh ->ws+640<=w2n cell ->
(forall pat e u dst,List.In pat YaeH ->reached(Yi guestFn_divmnu)s(Store(expression pat)e)u ->eval u(expression pat)=Some(ValWord dst) ->YbQr u(YbQv ws)) ->evaluate(Yi guestFn_divmnu,s)=(r,t) ->memory t cell=memory s cell.
Proof.
intros C Bound Loc Run.
eapply(YbR6 _ _ _ C _ _ _ division_stores_typed _ _ _(reached_root _ s)_ Run).
Unshelve.
- intros pat e u dst In R A;pose proof(YbQy _ _ _ _(Loc _ _ _ _ In R A)In A);intro Eq;subst;lia.
- intros key sh;rewrite FLOOKUP_EMPTY;discriminate.
Qed.
End QaAB.
Module QVq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qpx QU QbB.
Open Scope N_scope.
Import QaAB.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Fixpoint scalar_store_scope(known:YbQz)(p:prog 64):bool:=match p with|Seq a b=>shape_checked a&&scalar_store_scope known a&&scalar_store_scope known b|If _ a b=>scalar_store_scope known a&&scalar_store_scope known b|Dec k sh _ b=>scalar_store_scope(known|+ (k,sh))b|DecCall k sh f _ b=>allow f&&scalar_store_scope(known|+ (k,sh))b|Store a e=>negb(mark p) ||YbR2 known e|_=>excludes_site mark allow p end.
Local Opaque evaluate Yh.
Theorem YKz {F} p:forall known,scalar_store_scope known p=true ->forall(s t:state 64 F)a e,code s=Yh ->YbR0 known s ->reached p s(Store a e)t ->mark(Store a e)=true ->forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;try solve[exfalso;pose proof(YaU mark allow closed _ _ _ _ C Q At);congruence];destruct(Ya2 _ _ _ _ At)as[(Eq& ->)|(a&u&Step&More)];try discriminate Eq;cbn[scalar_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Yfi;eassumption|apply(YbR1 _ st st);[exact Keys|reflexivity|| (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(YbR3 _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape&L) &R);inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|eapply Yfi;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L&R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed&Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaU mark allow closed _ _ _ _(Yfi _ _ _ _ C Step)Safe More);congruence.
+eapply IHp;[exact Ok|eapply Yfi;eassumption|eapply YbR1;[exact Keys|reflexivity||assumption]|exact More|exact W].
Qed.
End CheckedStores.
End QVq.
Module Qga.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Definition YWr(p:prog 64):=match p with|Store(Op Add[Var Local m;Const i])_=>bool_decide(m=strlit "msg") &&existsb(fun n=>bool_decide(i=n2w n))[104;112;120;168]
|_=>false end.
Definition YaI:=Yi guestFn_prepare_dispatch.
Definition YbR8:=match YaI with Dec _ _ _ b=>b|_=>Skip end.
Example dispatch_reads_message:YaI=Dec(strlit "msg")One(Ygp 112)YbR8.
Proof. reflexivity. Qed.
Definition YbR9:=Eval vm_compute in grow_preparation 12(source_callees YaI).
Definition Yob f:=existsb(fun g=>bool_decide(f=g))YbR9.
Example dispatch_writer_exclusion:forallb(YaG YWr Yob)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_stores_scoped:scoped_slot(strlit "msg")YWr Yob YbR8=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbR8.
Theorem YbRA {F}(en s:state 64 F)ev msg q:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->reached YaI en q s ->YWr q=true ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At Mark;rewrite dispatch_reads_message in At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(b&v&Step&Tail)];[discriminate Mark|].
inversion Step;subst;pose proof(YeI en ev 112 msg E D Cell)as Read.
match goal with H:eval en _=Some _|- _=>rewrite Read in H;injection H as<- end.
unfold Ya;rewrite(YbQh(strlit "msg")YWr Yob dispatch_writer_exclusion
YbR8 dispatch_stores_scoped(set_var(strlit "msg")(ValWord msg)en)s q C Tail Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import QVq.
Import Parameters.
Example dispatch_message_shapes:scalar_store_scope YWr Yob FEMPTY YaI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRB a e:YWr(Store a e)=true ->exists i,List.In i[104;112;120;168] /\ a=increment(strlit "msg")(n2w i).
Proof.
intro Q;unfold YWr in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem YbRC {F}(en s:state 64 F)ev msg addr a e dst value:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->reached YaI en(Store a e)s ->YWr(Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Extent Floor At Mark Dest Value.
pose proof(YbRA en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKz YWr Yob dispatch_writer_exclusion YaI
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w& ->).
destruct(YbRB a e Mark)as(i&In& ->).
rewrite(Ybe s _ msg _ M)in Dest;injection Dest as<-;split;[|exact Logic.I].
assert(B:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(unfold scratchStart in Extent;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qga.
Module Q1p.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qao QbX QT.
Import alignment.
Section WriterRegions.
Variable word_ok:exp 64->exp 64->bool.
Variable byte_ok:exp 64->exp 64->bool.
Variable called:prog 64->funname->bool.
Fixpoint site_writer_check(p:prog 64):bool:=match p with|Store a e=>word_ok a e|StoreByte a e=>byte_ok a e|Seq a b|If _ a b=>site_writer_check a&&site_writer_check b|While _ b|Dec _ _ _ b=>site_writer_check b|Call(Some(_,Some(_,(_,h))))f _=>called p f&&site_writer_check h|Call _ f _=>called p f|DecCall _ _ f _ b=>called p f&&site_writer_check b|_=>true end.
Context {F:Type} (root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Root:site_writer_check root=true.
Hypothesis Calls:forall p s f args b ls rt,reached root start p s ->YN p f args ->called p f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Lemma YbRD p s:reached root start p s ->site_writer_check p=true \/exists b en,Ye0 b en addr/\reached b en p s.
Proof.
intro R;induction R as[|p s q u At IH Step];[left;exact Root|].
destruct IH as[Q|(b&en&Safe&Inside)];[|right;exists b,en;split;[exact Safe|eapply reached_child;eassumption]].
destruct Step;cbn[site_writer_check]in Q;repeat rewrite Bool.andb_true_iff in Q;try solve[left;intuition].
- destruct(negb _);left;tauto.
- assert(K:called(Call kind f args)f=true)by(destruct kind as[[dst[[tag[key h]]|]]|];cbn[site_writer_check]in Q;tauto|| (apply Bool.andb_true_iff in Q;tauto)).
right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|exact K|eassumption]|apply reached_root].
- right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|tauto|eassumption]|apply reached_root].
Qed.
Theorem YbRE:
(forall a e s dst v,reached root start(Store a e)s ->word_ok a e=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)) ->
(forall a e s dst,reached root start(StoreByte a e)s ->byte_ok a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst) ->Ye0 root start addr.
Proof.
intros Words Bytes;split.
- intros a e s dst v At;destruct(YbRD _ _ At)as[Direct|(b&en& (Child&_) &Site)];[apply(Words _ _ _ _ _ At Direct)|apply(Child _ _ _ _ _ Site)].
- intros a e s dst At;destruct(YbRD _ _ At)as[Direct|(b&en& (_&Child) &Site)];[apply(Bytes _ _ _ _ At Direct)|apply(Child _ _ _ _ Site)].
Qed.
End WriterRegions.
Definition YbRF word_ok byte_ok(called:funname->bool):=site_writer_check word_ok byte_ok(fun _=>called).
Definition YbRG {F} word_ok byte_ok(called:funname->bool):=
@YbRE word_ok byte_ok(fun _=>called)F.
End Q1p.
Module QBc.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Definition Y27(p:prog 64):=match p with|Store(Op Add[Var Global key;Const i])_=>bool_decide(key=strlit "ev") &&existsb(fun n=>bool_decide(i=n2w n))[48;56;80]
|_=>false end.
Example dispatch_frame_shapes:scalar_store_scope Y27 Yob FEMPTY YaI=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_frame_nested:forallb(YaG Y27 Yob)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRH a e:Y27(Store a e)=true ->exists i,List.In i[48;56;80] /\a=Op Add[Var Global(strlit "ev");Const(n2w i)].
Proof.
intro Q;unfold Y27 in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Definition YbRI f:=existsb(fun g=>bool_decide(f=g))
(List.map strlit["charge_gas";"charge_state_gas";"compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Definition YbRJ:=Eval vm_compute in grow_preparation 12(List.map strlit["acct_is_empty";"alloc";"get_delegated_code_address";"is_warm_address";"u256_is_zero"]).
Definition YbRK f:=existsb(fun g=>bool_decide(f=g))YbRJ.
Definition Y0W(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example dispatch_readers_closed:forallb(YaG Y0W YbRK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbRL a e:=YWr(Store a e)||Y27(Store a e).
Example dispatch_keeps_ev:keeps_key(strlit "ev")Ymw YaI=true.
Proof. vm_compute;reflexivity. Qed.
End QBc.
Module QrE.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM.
Definition Yo4 f:=bool_decide(f=strlit "charge_gas")||bool_decide(f=strlit "charge_state_gas").
Definition fee_member f:=Yo4 f||bool_decide(f=strlit "add_sat").
Definition YbRM(a e:exp 64):=match a with|Op Add[Var Global k;Const i]=>bool_decide(k=strlit "ev")&&existsb(fun n=>bool_decide(i=n2w n))[64;72;184;192]&&Yae6 e|_=>false end.
Definition YbRN(p:prog 64):=match p with Store a e=>negb(YbRM a e)|StoreByte _ _=>true|_=>false end.
Example fee_store_table:forallb(YaG YbRN fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbRO(a e:exp 64):YbRM a e=true ->exists i,List.In i[64;72;184;192] /\a=Yfs(strlit "ev")i/\Yae6 e=true.
Proof.
intro Q;unfold YbRM in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Head&Sc);apply Bool.andb_true_iff in Head as(Name&Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i&In&Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Lemma YbRP {F}(s:state 64 F)f args b ls rt ev addr:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YdT ev ->w2n addr<w2n ev ->Yo4 f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yer YbRN fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Ymw b=true).
{ apply(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold Yo4 in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in*;split.
- intros a e q dst v At D V;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YbRM a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(YbRO a e Check)as(i&I& -> &Sc);destruct(Yae7 _ _ _ Sc V)as(w& ->).
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(YdC q _ ev i(eq_trans G Ev))in D;injection D as<-;split;[|exact Logic.I].
assert(B:i<=192)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
- intros a e q dst At;pose proof(YaU _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.
Import QBc.
Definition YxM f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma YbRQ f:YbRI f=true ->Yo4 f=true \/YxM f=true.
Proof.
unfold YbRI,Yo4,YxM;cbn[List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End QrE.
Module QaAC.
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
Import Qa5n Qa5m Qhi Qau QT QN QQ Qay Qdr QQJ QU QY QJ QaN Qam QbW QcJ Qa4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qbr QeM Qad Qaw QaN QcJ.
Lemma YbRR {F} root(start s t:state 64 F)key sh fn args q ret vs pc ls rt val mid:reached root start(DecCall key sh fn args q)s ->evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(Yyx _ _ _ _ _ _ _ _ _ _ R E)as(vs2&p2&ls2&rt2&v2&z&last&A2&L2&_&B2&Site&_).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-;exact Site.
Qed.
Lemma YbRS {F} root(start s t:state 64 F)fn args q ret vs pc ls rt value mid:reached root start(Seq(Call(Some(None,None))fn args)q)s ->evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args)in*;destruct(evaluate(call,s))as[[r|]u]eqn:Run.
{ injection E as -> <-;exfalso;exact(Yiq call eq_refl _ _ _ Run). }
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs2&pc2&ls2&sh2&v2&z&A2&L2&B2&_& ->).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End QaAC.
Module QsC.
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
Import Qa5n Qa5m Qhi Qau QT QN QQ Qay Qdr QQJ QU QY QJ QaN Qam QbW QcJ Qa4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qbr QaN QeM Qad Qaw.
Definition YbRT:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition YbRU:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]
(Seq YbRT(Dec(strlit "frame")One(Const(n2w 0))YdG)).
Example message_setup_shape:Ybf=Seq Skip YbRU.
Proof. reflexivity. Qed.
Local Opaque YdG guestAst Yh evaluate.
Lemma YbRV {F} (s z:state 64 F)base pc ls sh value:code s=Yh ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+96<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,YWO in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
intros j J;refine(Yaug 96 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room Clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import QaAC.
Theorem YbRW {F} (s t:state 64 F)base ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->aligned 3 base ->evaluate(Ybf,s)=(Some(panSem.Return ret),t) ->exists(route last:state 64 F),reached Ybf s YdG route/\Ya route(strlit "out")base/\Yj route base 80=panSem.Word(n2w 0) /\
Yj route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n Yz/\
code route=Yh/\evaluate(YdG,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached Ybf s YbRU s)by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&p&ls&rt&val&u&v&Args&Look&Body&Rest& ->).
pose proof(YbRR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body)as AllocReach.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body)as Cu.
apply(YdU _ _(n2w 96)_)in Body;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as(hp&At&Reserve&Ceiling& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in At;rewrite Hp in At;injection At as<-.
pose proof(Reserve Lim)as Fits;change(w2n(n2w 96:word 64))with 96 in Fits.
assert(Room:w2n base+96<=dimword 64)by(pose proof(w2n_lt Yz);lia).
set(nd:=set_var _ _ _)in Rest;destruct(Yqx _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&value&z&Args&L&Clear&Tail).
pose proof(YbRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear)as BeforeFrame.
cbn[extra.OPT_MMAP eval]in Args;unfold nd in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as<-.
assert(Cn:code nd=Yh)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(YbRV nd z base pc ls sh value Cn L Align Room Clear)as Words.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval shape_of]in Tail.
lazymatch type of Tail with context[evaluate(YdG,?st)]=>set(route:=st)in*end.
destruct(evaluate(YdG,route))as[r last]eqn:R;destruct(bool_decide _)in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=Yh);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cn).
Qed.
End QsC.
Module QZB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qtl Qah Qaw Qay Qa4 Qc5 QmJ QjL.
Definition YbRX:=copy_fields[(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).
Lemma YbRY {F} (s t:state 64 F)di si tail out frame value ret:Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame si=panSem.Word value ->evaluate(copy_fields[(di,si)]tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\Yj u out di=panSem.Word value/\
forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(YcO _ _ _ _ _ _ R)as(u&Store&Tail).
destruct(YtR _ _ _ _ Store)as(v&Read);pose proof(YbCs s frame si v value Frame Cell Read)as ->.
destruct(YbK _ _ _ _ _ _(Ybe s _ out(n2w di)O)Read Store)as(_&V&Keep).
exists u;exact(conj Tail(conj(proj1(Ybl _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem YbRZ {F} (s t:state 64 F)out frame scratch saved ret:Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->alignment.aligned 3 scratch ->YW8 scratch saved ->evaluate(YbRX,s)=(Some(panSem.Return ret),t) ->ret=ValWord out/\Yj t out 80=panSem.Word scratch/\
exists published,Yj t out 88=panSem.Word published/\YW8 scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(YbRY s t 80 208 _ out frame scratch ret O Frame S Run)as(u&Tail&L&SS&Keep).
assert(U:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact O).
assert(B:Ya u(strlit "frame")frame)by(unfold Ya;rewrite L;exact Frame).
assert(V:exists word,Yj u frame 224=panSem.Word word/\YW8 scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w))as[E|D].
- exists scratch;split;[unfold Yj;rewrite E;exact SS|].
destruct Safe as(Lo&Hi&_);unfold YW8;repeat split;try assumption;lia.
- exists saved;unfold Yj;rewrite Keep by exact D;auto. }
destruct V as(word&Cell&Valid).
destruct(YbRY u t 88 224 _ out frame word ret U B Cell Tail)as(last&End&Loc&Mem&Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Loc,U in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(Yds out 80 88 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End QZB.
Module QZP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qah Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO.
Definition YbRa:=match YbCq with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)YbRa=true/\YbCg(strlit "out")[72;16;24;8]YbRa=true/\
framed(strlit "frame")YbRa=true/\framed(strlit "out")YbRa=true.
Proof. vm_compute;auto. Qed.
Lemma YbRb {F} (s t:state 64 F)ret:evaluate(YbCq,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(YbRa,s)=(None,u) /\ evaluate(YbRX,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as(Flow&_);unfold YbRa in Flow.
lazymatch eval hnf in YbCq with Seq ?a(Seq ?b ?q)=>change(all_returns(fun _=>false)(Seq a b)=true)in Flow;cbn[all_returns]in Flow;apply andb_true_iff in Flow as[Fa Fb];intro E;change(evaluate(Seq a(Seq b YbRX),s)=(Some(panSem.Return ret),t))in E;destruct(Ydv a _ s t ret(YMo(fun _=>false)(fun _=>False)ltac:(intros;discriminate)a Fa)E)as(v&A&Last);destruct(Ydv b _ v t ret(YMo(fun _=>false)(fun _=>False)ltac:(intros;discriminate)b Fb)Last)as(u&B&Tail);exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail]end.
Qed.
Lemma YbRc {F} (s t:state 64 F)out frame scratch saved ret:Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->YW8 scratch saved ->evaluate(YbCq,s)=(Some(panSem.Return ret),t) ->ret=ValWord out/\Yj t out 80=panSem.Word scratch/\
exists published,Yj t out 88=panSem.Word published/\YW8 scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(YbRb _ _ _ Run)as(u&Prefix&End).
destruct mark_prefix_checked as(_&Foot&Frame&Out).
assert(Keep:forall i,List.In i[208;224] ->Yj u frame i=Yj s frame i).
{ intros i In;exact(proj2(YbCn _ _ _ Foot s u None out _ O(fun j J=>Sep i j In J) (or_introl eq_refl)Prefix)). }
apply(YbRZ u t out frame scratch saved ret).
- unfold Ya;rewrite(Ybi _ _ Out _ _ _ Prefix I);exact O.
- unfold Ya;rewrite(Ybi _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by(left;reflexivity);exact V.
- rewrite Keep by(right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End QZP.
Module QyE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD.
Definition YbRd {F} (s:state 64 F)out scratch ret:=ret=ValWord out/\Yj s out 80=panSem.Word scratch/\exists published,Yj s out 88=panSem.Word published/\YW8 scratch published.
Lemma YbRe {F} (s t:state 64 F)out frame scratch saved ret:code s=Yh ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->YW8 scratch saved ->evaluate(YbCp,s)=(Some(panSem.Return ret),t) ->YbRd t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape))in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&value&mid&u&_&Look&Body&Tail& ->).
assert(D:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(M:memory mid=memory s).
{ pose proof(@Yf7 F(fun _=>false)ltac:(intros f H;discriminate H) (Yi guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))mid _ C Body)as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(U:Ya entry(strlit "out")out/\Ya entry(strlit "frame")frame)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,Yj entry frame i=Yj s frame i)by(intro i;unfold Yj;change(memory mid(frame+n2w i)%w=memory s(frame+n2w i)%w);rewrite M;reflexivity).
exact(YbRc entry u out frame scratch saved ret(proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A)Sep Align Safe Tail).
Qed.
Lemma YbRf {F} rows q(s t:state 64 F)out ret:Ya s(strlit "out")out ->evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s/\locals u=locals s/\
forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as[|[d i]rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(YcO _ _ _ _ _ _ Run)as(mid&W&T).
destruct(YtR _ _ _ _ W)as(x&Read);destruct(Yg4 s _ x Read)as(w& ->).
destruct(YbK _ _ _ _ _ _(Ybe s _ out(n2w d)O)Read W)as(_&_&Keep).
pose proof(proj1(Ybl _ _ _ _ W))as L.
assert(Out:Ya mid(strlit "out")out)by(unfold Ya;rewrite L;exact O).
destruct(IH mid Out T)as(u&Q&C&Loc&Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i(or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem YbRg {F} (s t:state 64 F)out frame scratch saved ret:code s=Yh ->Ya s(strlit "out")out ->Ya s(strlit "frame")frame ->Yj s frame 208=panSem.Word scratch ->Yj s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->alignment.aligned 3 scratch ->YW8 scratch saved ->evaluate(YkN,s)=(Some(panSem.Return ret),t) ->YbRd t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape)in R.
destruct(YbRf _ _ _ _ _ _ O R)as(u&Tail&Cu&Lu&Kept).
assert(Keep:forall i,List.In i[208;224] ->Yj u frame i=Yj s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn[YbCo List.In]in In;repeat destruct In as[E|In];try contradiction;injection E as<- <-;lia. }
apply(YbRe u t out frame scratch saved ret(eq_trans Cu C));try(unfold Ya;rewrite Lu;assumption).
- rewrite Keep by(left;reflexivity);exact S.
- rewrite Keep by(right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn[List.In]in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End QyE.
Module QzF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QbD QZ.
Definition Ys6:=match create_branch with DecCall _ _ _ _(Seq(If _ p _)_)=>p|_=>Skip end.
Fixpoint write_output(rows:list(N*exp 64)) :prog 64:=match rows with|[]=>panLang.Return(Var Local(strlit "out"))
|(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest)end.
Definition YWh:list(N*exp 64):=[
(32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48)));
(64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:Ys6=write_output YWh.
Proof. reflexivity. Qed.
Lemma YbRh {F} rows(s t:state 64 F)base ret:Ya s(strlit "out")base ->Ybh s ->
(forall d e,List.In(d,e)rows ->scalar_field[]e) ->evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->ret=ValWord base/\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as[|[d e]rest IH];intros s Out Empty Fields Run.
- cbn[write_output]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Out in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate].
- destruct(YcO _ _ _ _ _ _ Run)as(mid&W&Tail).
destruct(YtR _ _ _ _ W)as(v&V).
destruct(YawW[]s e v ltac:(intros k H;contradiction)Empty(Fields d e(or_introl eq_refl))V)as(w& ->).
destruct(YbK _ _ _ _ _ _(Ybe s _ _(n2w d)Out)V W)as(_&_&Other).
destruct(Ybl _ _ _ _ W)as(L&G).
destruct(IH mid ltac:(unfold Ya;rewrite L;exact Out)ltac:(unfold Ybh;rewrite G;exact Empty)ltac:(intros j x H;apply(Fields j x(or_intror H)))Tail)as(Ret&Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem YbRi {F} (s t:state 64 F)base ret:Ya s(strlit "out")base ->Ybh s ->w2n base+96<=dimword 64 ->evaluate(Ys6,s)=(Some(panSem.Return ret),t) ->ret=ValWord base/\forall i,List.In i[80;88] ->Yj t base i=Yj s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)YWh ->scalar_field[]e).
{ intros d e H;cbn[YWh List.In]in H;repeat destruct H as[E|H];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbRh _ _ _ _ _ Out Empty Flds Run)as(Ret&Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YWh List.In]in D;repeat destruct D as[E|D];try contradiction;injection E as<- <-;auto. }
apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
Qed.
End QzF.
Module QcH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv.
Local Opaque Ybf YdG YkN evaluate Yh guestAst.
Import QzF QbD QcJ Qe9 QbB Qap.
Definition Yn9(name:mlstring)(p:prog 64):=match p with|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=Yi guestFn_process_create_message.
Definition YbRj name root:=match prefix_target(Yn9 name)[]root with|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yjr:=YbRj(strlit "process_message")creation_body.
Example creation_child_site:prefix_target(Yn9(strlit "process_message"))[]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjr).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child")Yjr=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yo8 {F} key fn es q(s t:state 64 F)ret vs pc ls rt v z:evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as(X&Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma YbRk {F} k sh fn args q(s t:state 64 F)ret vs b ls rt val mid last:evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs2&b2&l2&r2&v2&m2&u&A2&L2&B2&Q2& ->).
rewrite A in A2;injection A2 as<-;rewrite L in L2;injection L2 as<- <- <-;rewrite B in B2;injection B2 as<- <-;rewrite Q in Q2;injection Q2 as<-;reflexivity.
Qed.
Theorem YbRl {F} root(start s t:state 64 F)p name args ps callee tail ret:code s=Yh ->reached root start p s ->prefix_target(Yn9 name)[]p=Some(DecCall(strlit "child")One name args tail) ->FLOOKUP Yh name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists child entry mid body_start last,ret=ValWord child/\reached root start callee entry/\
evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start/\
memory body_start=memory mid/\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(YgK _ _ _ _ Prefix _ _ _ _ _ Site Run)as(b&end_&P&At&_&E).
destruct(YrC _ _ _ _ _ P _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
assert(Cb:code b=Yh)by(rewrite(Ylt _ _ _ _ At),<-(Ylt _ _ _ _ Site);exact C).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(Yfh v(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(child& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st)in*end.
pose proof(YbQG 12(strlit "child")tail Check body_start last(Some(panSem.Return ret))child ltac:(unfold body_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Exec)as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory end_)in M;rewrite M.
exact(YbRk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End QcH.
Module Qdm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QlW QcV Qa4.
Definition invokes_name fn(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition YbRm fn(f:funname):=bool_decide(f=fn).
Definition YbRn(p:prog 64):=match p with Seq(If(Cmp asm.Lower(Const w)_) (Raise _ _)_) (Seq panLang.Skip(Dec k _ _ _))=>bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition YbRo(p:prog 64):=match p with DecCall k _ f[] (Dec d _ _(Seq(Call _ g _)_))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition YbRp(p:prog 64):=match p with Seq panLang.Skip(DecCall k _ f[Const n] (Seq(Call _ g _) (Dec d _ _ _)))=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition Yrb f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition Ye5:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]Yjr.
Definition Yhl:=match prefix_target Ym6[] (Yi guestFn_process_unchecked_system_transaction)with Some q=>q|None=>panLang.Skip end.
Definition YUj fn:=YeY(invokes_name fn)QG.entry_call.
Definition YbRq mark fn body(arg:mlstring) (sites:list(prog 64)):=YzL mark YlH(YbRm fn) /\mark body=true/\mark QG.entry_call=false/\
excludes_site(YhY mark YlH)(fun _=>true)QG.entry_call=true/\
FLOOKUP Yh fn=Some([(strlit "msg",One)],(body,One)) /\YUj fn=sites/\
List.Forall(fun site=>YN site fn[Var Local arg])sites.
Example process_callers:YbRq YbRn(strlit "process_message")Ycj(strlit "msg") [Ye5;Yrb(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:YbRq YbRo(strlit "process_create_message")creation_body(strlit "msg") [Yrb(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:YbRq YbRp(strlit "process_message_call") (Yi guestFn_process_message_call) (strlit "m") [Yhl;YcP].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque Yh guestAst.
Theorem YbRr {F} mark fn body arg sites(start en:state 64 F)msg:YbRq mark fn body arg sites ->code start=Yh ->reached QG.entry_call start body en ->Ya en(strlit "msg")msg ->exists p s,List.In p sites/\reached QG.entry_call start p s/\Ya s arg msg/\Yy en=Yy s.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R Ptr.
destruct(Yf2 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbRm in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc4 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUj fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate].
unfold Ya in Ptr;cbn[set_locals locals]in Ptr;change(Some v=Some(ValWord msg))in Ptr;injection Ptr as ->.
exists p,s;auto.
Qed.
End Qdm.
Module Qfn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QlW QcV Qa4 Qdm QaX.
Definition YbRs f(p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition YbRt(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition YbRu:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition YYV:=YbRu++[conditional_no].
Definition YbRv:=YbRu++[conditional_yes;binding_tail;seq_second].
Definition YbRw:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition Yho:=Yi guestFn_process_message_call.
Example ordinary_route_checked:unique_route YYV(YbRs(strlit "process_message"))Yho(Yrb(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route YbRv(YbRs(strlit "process_create_message"))Yho(Yrb(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route YbRw YbRt creation_body Ye5.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qfn.
Module QaAD.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qpm QaG.
Definition YbRx byte k:prog 64:=if byte:bool then StoreByte(YaXM k)(panLang.Const(n2w 0))else Store(YaXM k)(panLang.Const(n2w 0)).
Inductive clear_block(d:N):prog 64->Prop:=
|clear_advance:clear_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
|clear_write byte k tail:k<d ->clear_block d tail ->clear_block d(Seq(YbRx byte k)tail).
Lemma YbRy {F} d p:clear_block d p ->forall(s t:state 64 F)dst x size,Ya s(strlit "dst")dst ->Ya s(strlit "i") (n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 ->evaluate(p,s)=(None,t) ->YdH s t(w2n dst)size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct(YcY _ _ _ _ E)as(? &_& ->);intros a R;reflexivity.
- destruct(Ya3 _ _ _ _ E)as(u&Put&Tail).
pose proof(YaXN s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
assert(Post:locals u=locals s/\ YdH s u(w2n dst)size).
{ destruct byte;cbn[YbRx]in Put.
- destruct(YEV _ _ _ _ _ _ _ A Inside Put)as(L&_&O);auto.
- split;[exact(proj1(Ybl _ _ _ _ Put))|intros a R].
destruct(YbK _ _ _(panLang.Const(n2w 0))_(n2w 0)A eq_refl Put)as(_&_&Other);apply Other;intros ->;lia. }
destruct Post as(L&O);assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite L;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite L;exact X).
intros a Range;rewrite(IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first[apply clear_advance|lazymatch goal with|-clear_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ true k)
| |-clear_block _(Seq(StoreByte _ _)_)=>apply(clear_write _ true 0)
| |-clear_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(clear_write _ false k)
| |-clear_block _(Seq(Store _ _)_)=>apply(clear_write _ false 0)end;[lia|check_clear_block]].
Lemma YbRz {F} dst size full d p:clear_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d -> (full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->
@YaXP F dst size(While(chunk_guard(strlit "i") (strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t(x&Bound&Cur&D).
remember(size-x)as rem;revert x Heqrem s t Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YY9 _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as<-;split;[exists x;auto|intros a R;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Ya3b p(dec_clock s)Ordinary)as R;rewrite B in R;destruct r;contradiction||discriminate E. }
destruct Cur as[I Narg];pose proof(YbRy d p Shape(dec_clock s)u dst x size D I Go Cap B)as Mem.
pose proof(Yo2 _ _ _ Step(dec_clock s)_ I)as I';rewrite B in I';cbn[YuN]in I';rewrite word_add_n2w in I'.
pose proof(Yo2 _ _ _ Out(dec_clock s)_ D)as D';rewrite B in D';cbn[YuN]in D';rewrite(proj1 WORD_ADD_0)in D'.
pose proof(Yo2 _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B in N';cbn[YuN]in N';rewrite(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(C&M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma YbS0 {F} (s t:state 64 F)dst size ret:Ya s(strlit "dst")dst ->Ya s(strlit "n") (n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->evaluate(Yi guestFn_memzero,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n dst)size.
Proof.
intros D Len Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Run& ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
assert(C:Y5b start dst size)by(exists 0;split;[lia|];unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(YdH start last(w2n dst)size).
eapply(YaXV dst size);[| |exact C|exact Run].
2:{ apply YaXV;[|apply YaXV;[|intros st en v _ R;rewrite(Ypj _ _ _ R);intros a H;reflexivity]].
all:split;[apply YaXS;reflexivity|].
all:first[apply(YbRz dst size true 8)|apply(YbRz dst size false 1)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room]. }
apply YaXU,YaXT.
all:split;[apply YaXS;reflexivity|].
all:first[apply(YbRz dst size true 32)|apply(YbRz dst size true 8)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End QaAD.
Module Qnh.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qpm QaG QaAD Qdr QdI Qi6 QgA Qac.
Lemma YbS1 {F}:@Qi6.global_frame F(Yi guestFn_memzero).
Proof. apply Yabk;repeat first[apply Yabi|apply Yabj|apply(@Ya8g F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition YFt dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma YPC {F} (s t:state 64 F)dst len base size:code s=Yh ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(YFt dst len,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n base)size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn[YFt evaluate_body extra.OPT_MMAP]in E;rewrite D,N in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,YWO in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yi guestFn_memzero,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as<-].
split;[reflexivity|split].
- exact(YbS1 entry u _ C R).
- exact(YbS0 entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qnh.
Module QmT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Definition YXr {F}(s:state 64 F)msg:=exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\w2n msg+176<=w2n hp/\Ybj s msg 40<=200000000.
Lemma YbS2 {F}(s:state 64 F)msg:YXr s msg ->YbQU s msg.
Proof. intros(hp&fp&sp&Ptr&Ord&End&Cap);split;[exists hp,fp,sp;auto|split;[unfold Ybz in Ord;lia|exact Cap]]. Qed.
Definition YoK:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition YbS3:=YFt(loc "out")(Const(n2w 96)).
Definition YbS4:=Dec(strlit "frame")One(Const(n2w 0))YdG.
Definition YbS5:=Seq YbS3 YbS4.
Definition YbS6:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]YbS5.
Lemma YbS7:Yho=Seq panLang.Skip YbS6.
Proof. reflexivity. Qed.
Lemma YGZ {F} ds rest p(s:state 64 F)q t:follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u/\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b&u&D&E&R);destruct(IH _ _ R)as(c&v&L&S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque YdG evaluate Yh guestAst.
Lemma YbS8 {F} (s t:state 64 F)q msg:code s=Yh ->Ya s(strlit "msg")msg ->YXr s msg ->follows_route YoK Yho s q t ->q=YdG/\Ya t(strlit "msg")msg/\YXr t msg.
Proof.
intros C Msg(hp&fp&sp&P&O&End&Gas)H;rewrite YbS7 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS6 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS5 in Clear;inversion Clear;subst.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS3,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YPC st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS4 in Decl;inversion Decl;subst;split;[reflexivity|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+exists(Yab hp(n2w 96)),fp,sp;split;[unfold YaK;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold Ybj,Yj in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
*cbn[set_var set_locals memory]in*;rewrite Mem;exact Gas.
*left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YbS9 {F}(s t:state 64 F):follows_route[seq_first;conditional_no]YdG s(Yrb(strlit "process_message"))t ->t=s.
Proof.
intros H;rewrite(proj2 Yq1)in H.
destruct H as(p&u& [= <-] &First&q&last& [= <-] &Branch&_& <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma YVo {F} (entry u:state 64 F)p:code entry=Yh ->follows_route YoK Yho entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=YdG.
Proof.
intros C Prefix;rewrite YbS7 in Prefix.
destruct Prefix as(o&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&tail& [= <-] &Decl&Q&T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS6 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- unfold YbS5 in Clear;inversion Clear;subst;unfold YbS4 in Decl;inversion Decl;subst.
match goal with E:evaluate(YbS3,_)=(None,_) |- _=>pose proof(QaO.Ybi(strlit "msg")YbS3 eq_refl _ _ _ E Logic.I)as Keep end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QmT.
Module QiV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU.
Definition YpF {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\w2n msg+176<=w2n hp.
Lemma Y0i {F}(s t:state 64 F)msg:globals t=globals s ->YpF s msg ->YpF t msg.
Proof. intros G(hp&fp&sp&Ptr&Ord&Range);exists hp,fp,sp;split;[unfold YaK;rewrite G;exact Ptr|auto]. Qed.
Lemma YbSA {F}(s:state 64 F)msg:YpF s msg ->Ybj s msg 40<=200000000 ->YXr s msg.
Proof. intros(hp&fp&sp&Ptr&Ord&Range)Gas;exists hp,fp,sp;auto. Qed.
Theorem YbSB {F}(s t:state 64 F)ret:code s=Yh ->Y8 s ->evaluate(Yi guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg/\YpF t msg.
Proof.
intros C(hp&fp&sp&Ptr&Ord)E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)u hp fp sp _ C Ptr Ord L B)as(-> &Room&New&Order&Mem).
change(w2n hp+176<=w2n(Yab hp(n2w 176)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yqx _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
destruct(YaGm entry z hp _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)L2 ltac:(unfold Ybz in Ord;tauto)ltac:(pose proof(w2n_lt(Yab hp(n2w 176)));lia)Clear)as(G&_).
pose proof(Yt3 _ _ _ _ End)as V;change(Ya entry(strlit "m")hp)in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YLk in End;subst last;exists hp;split;[reflexivity|].
exists(Yab hp(n2w 176)),fp,sp;split;[unfold YaK;change(YaK z(Yab hp(n2w 176))fp sp);unfold YaK;rewrite G;exact New|auto].
Qed.
End QiV.
Module QaAE.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qat Qa1 QaE QcL.
Open Scope N_scope.
Section Analysis.
Variable charge:prog 64 ->N.
Variable allowance:mlstring ->N.
Definition YbSC(p:prog 64) :=match p with|Call _ _ _|DecCall _ _ _ _ _|Store _ _=>charge p|_=>0 end.
 
Fixpoint event_quote(p:prog 64) :option N:=match p with|Seq x y=>YoM(event_quote x) (event_quote y)
|If _ x y=>YzA N.max(event_quote x) (event_quote y)
|Dec _ _ _ b=>event_quote b|While _ b=>match event_quote b with Some 0=>Some 0|_=>None end|Call(Some(_,Some(_,(_,h))))f _|DecCall _ _ f _ h=>Yji(YbSC p+allowance f) (event_quote h)
|Call _ f _=>Some(YbSC p+allowance f)
|_=>Some(YbSC p)end.
Definition YbSD(f:mlstring) (p:prog 64) :=match event_quote p with Some n=>n<=?allowance f|None=>false end.
Definition table_ok(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) :=forall f args p sh,FLOOKUP tab f=Some(args,(p,sh)) ->YbSD f p=true.
Lemma YbSE rows tab:forallb(fun row=>YbSD(fst row) (fst(snd(snd row))))rows=true ->table_ok tab ->table_ok(FUPDATE_LIST tab rows).
Proof.
revert tab;induction rows as[|[f[args[p sh]]]rows IH];intros tab Q T;[exact T|].
apply Bool.andb_true_iff in Q as[B Q]. apply IH;[exact Q|].
intros fn ps body ret L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[->|].
- injection L as<- <- <-;exact B.
- eapply T;exact L.
Qed.
Hypothesis guest_checked:table_ok Yh.
Section Soundness.
Context {F:Type}.
Local Opaque Yh evaluate.
End Soundness.
End Analysis.
End QaAE.
Module QaAF.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qat Qa1 QaE QcL.
Open Scope N_scope.
Import QaAE.
Definition system_entry:=strlit "process_unchecked_system_transaction".
Definition YbSF(p:prog 64) :N:=match p with|Call _ f _|DecCall _ _ f _ _=>if decide(f=system_entry)then 1 else 0|_=>0 end.
Definition body_allowance(f:mlstring) :N:=if decide(f=strlit "process_checked_system_transaction")then 1 else
if decide(f=strlit "process_general_purpose_requests")then 4 else
if existsb(fun n=>bool_decide(f=n))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]then 6 else 0.
Definition YbSG:table_ok YbSF body_allowance Yh.
Proof. apply YbSE;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End QaAF.
Module QeG.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QaAF QaAE QaE QT QN Qa3D.
Open Scope N_scope.
Definition YbSH(bank:bool) :N:=if bank then 97920*16 else 30000000.
Definition YbSI(bank:bool) :exp 64:=if bank then
Panop Mul[Const(n2w 97920);Const(n2w 16)]else Const(n2w 30000000).
Definition YbSJ(bank:bool) :prog 64:=Store(Op Add[Var Local(strlit "m");Const(n2w(if bank then 48 else 40))]) (YbSI bank).
Lemma YbSK {F} bank(s:state 64 F) :eval s(YbSI bank)=Some(ValWord(n2w(YbSH bank))).
Proof. destruct bank;reflexivity. Qed.
End QeG.
Module Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QlW QcV Qa4 Qdm QaX QeG.
Fixpoint spine_route(mark:prog 64->bool)(p:prog 64):list lexical_edge:=if mark p then[]else match p with|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[]end.
Definition YMh(p:prog 64):=match p with DecCall _ _ f _(Seq panLang.Skip(Seq(Call _ g _)_))=>bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition YOj(p:prog 64):=match p with DecCall _ _ f _(Dec k _ _ _)=>bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition YbSL:=match find_binding(strlit "m")(Yi guestFn_process_unchecked_system_transaction)with Some p=>p|None=>panLang.Skip end.
Definition YYW:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition YbSM:=spine_route YMh YbSL.
Definition YbSN:=spine_route YOj YYW.
Example system_constructor_route:unique_route YbSM YMh YbSL Yhl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route YbSN YOj YYW YcP.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdg.
Module QqM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs.
Definition YbSO {F}(paid:bool)(s:state 64 F)msg:=mapped s/\Ya s(strlit "m")msg/\YpF s msg/\
(paid=true ->Yj s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F)msg,YbSO paid s msg ->follows_route ds p s Yhl last ->YbSO true last msg.
Definition YbSP {F} paid next p:=forall(s t:state 64 F)msg,YbSO paid s msg ->evaluate(p,s)=(None,t) ->YbSO next t msg.
Lemma YbSQ {F} paid next a b ds:a<>b ->@YbSP F paid next a ->
@system_phase F next ds b ->@system_phase F paid(seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact(q&u& [= <-] &Edge&Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma YbSR {F} paid next s t msg off rhs:YbSO paid(s:state 64 F)msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->Yj t msg 40=panSem.Word(n2w 30000000)) ->YbSO next t msg.
Proof.
intros(Map&M&Region&_)W Keep;destruct(Ybl _ _ _ _ W)as(L&G).
split;[eapply YQ;eassumption|split;[unfold Ya;rewrite L;exact M|split;[exact(Y0i s t msg G Region)|exact Keep]]].
Qed.
Lemma YbSS {F} off rhs:@YbSP F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply YbSR;[exact H|exact W|discriminate]. Qed.
Lemma YbST {F}:@YbSP F false true(YbSJ false).
Proof.
intros s t msg H W;eapply YbSR;[exact H|exact W|intro _H].
exact(proj1(proj2(YbK _ _ _ _ _ _(Ybe _ _ _ _(proj1(proj2 H))) (YbSK false s)W))).
Qed.
Lemma YbSU {F} off e:40<off<176 ->@YbSP F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply YbSR;[exact H|exact W|intro _H].
destruct H as(Map&M& (hp&fp&sp&Ptr&Ord&End) &Gas).
specialize(Gas eq_refl);unfold Yj in Gas|-*;rewrite<-Gas.
assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(Yr6 s t _ _(msg+n2w off)%w(w2n msg+off)Map(Ybe _ _ _ _ M)ltac:(rewrite Yq by lia;lia)W).
rewrite Yq by lia;lia.
Qed.
Lemma YbSV {F}:@YbSP F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as<-;exact H. Qed.
Lemma YbSW {F}:@system_phase F true[]Yhl.
Proof. intros s last msg H(_& <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>Yi guestFn_htab_new ->
@system_phase F true ds b ->@system_phase F true(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg(Map&M& (hp&fp&sp&Ptr&Ord&End) &Paid) (q&u& [= <-] &Edge&Steps).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);exfalso;apply Dist;exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(proj1(YbDF _ _ _ _ _ _ _(msg+n2w 40)%w L Map B))as Frame;pose proof(YQ _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next&P&O&Grow&Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End QqM.
Module QpN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM.
Definition system_fields:=match YbSL with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YMh system_fields.
Lemma YbSX:YbSL=DecCall(strlit "m")One(strlit "msg_new")[]system_fields/\YbSM=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma YbSY {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first[exact YbSW|eapply YbSQ;[discriminate|first[apply YbST|apply YbSS|apply YbSU;split;reflexivity|apply YbSV]|]|apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps Yhl Yh.
End QpN.
Module QaAG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QN Qah QQ.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect(p:prog 64):bool:=match p with|Seq a b=>(YlJ allow a&&single_effect b)||(single_effect a&&YlJ allow b)
|If _ a b=>single_effect a&&single_effect b|Dec _ _ _ b=>single_effect b|DecCall _ _ f _ b=>allow f&&single_effect b|Call(Some(None,None))f _=>allow f||bool_decide(f=writer)
|_=>YlJ allow p end.
Context {F:Type} (env:@read_env F allow).
Local Opaque Yh evaluate YlJ.
End SingleEffect.
End QaAG.
Module QaAH.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN Qah QcD Qa2f Qio QQ QT.
Lemma YbSZ {F}:@Y3U F(Yi guestFn_precompile_index).
Proof.
apply(@Yf7 F(grant(strlit "is_zero_bytes")no_reads)).
- apply Ya8j;[apply Yhb|].
apply(Ya8i no_reads _ _ _ _ YaUl Yhb);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma YbSa:FLOOKUP Yh(strlit "precompile_index")=Some([(strlit "addr",One)],(Yi guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
End QaAH.
Module QaAI.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO Qgw QcY QdG Qa6q QbD QaAH.
Lemma frame_values_preserved {F} (s t:state 64 F):Yy t=Yy s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yy in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in*;rewrite Mem,Gl;auto 8.
Qed.
End QaAI.
Module QaAJ.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import QJ QQ Qah QcD QN.
Open Scope N_scope.
 
Fixpoint needs_call_data(p:prog 64):bool:=match p with|panLang.Skip|panLang.Return _=>false|Seq a b=>needs_call_data a||needs_call_data b|_=>true end.
Section Context.
Context {F:Type} (P:state 64 F->Prop)
(keep:forall s t,Yy t=Yy s ->P s ->P t)
(allow:mlstring->bool) (env:@read_env F allow).
End Context.
End QaAJ.
Module QW1.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaAI QaAJ QaAH QdG Qa2j QJ QcB Q67 QT QN Qa6q QQ QcT QbM QUR Qah QcD Qa6C Qat.
Open Scope N_scope.
Local Opaque Yh.
Definition YbSb:=grant(strlit "precompile_index")no_reads.
Lemma YbSc {F} f ps b sh:FLOOKUP Yh f=Some(ps,(b,sh)) -> @Y3U F b -> @Y11 F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_&&_)%bool;[injection L as<- _ _;exact B|discriminate L].
Qed.
Lemma YbSd {F}:@read_env F YbSb.
Proof.
apply Ya8j;[exact Yhb|].
exact(YbSc _ _ _ _ YbSa YbSZ).
Qed.
Import QmB.
Local Opaque Yagx Yh Ykq.
End QW1.
Module QaAK.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QZ Qih QWG QaL Qap QjU QbD Qui QaG Qah Qaw.
Lemma YbSe {F} (s t:state 64 F)ev rec tail offset:YaM s ev rec tail ->Yjo ev rec tail ->offset<280 ->~List.In offset YaxW ->globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)=Ygt s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Chain)Place Bound Unused G Write;destruct(Yayc _ _ _ Place)as(Room&Head&Stack).
assert(Outer:forall a,YaxR ev a ->a<>(ev+n2w offset)%w)by(intros a Far;exact(YSY _ _ _ Far Room Bound)).
assert(Cells:YUV((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f[<-|In].
- split.
+intros i I Eq;apply(f_equal w2n)in Eq;assert(i<280)by(cbn[YaxW List.In]in I;intuition lia).
cbn[fst]in Eq;rewrite !Yq in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+intros i I;apply Outer;exact(Head i I).
- exact(Yayb tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(Yaxa _ _ _ _ _ _ Chain(fun f I=>proj2(Cells f I))Write).
- exact(Y4C _ _ _ _ Cells Write).
Qed.
Lemma YbSf {F} (s t:state 64 F)ev rec tail offset e r:YaM s ev rec tail ->Yjo ev rec tail ->offset<280 ->~List.In offset YaxW ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(Store(Yfs(strlit "ev")offset)e,s)=(r,t) ->locals t=locals s/\YaM t ev rec tail/\Ygt t((ev,rec)::tail)=Ygt s((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YdC s _ ev offset(proj1 Ch))in E.
destruct(eval s e)as[v|]eqn:V in E;[|injection E as _<-;auto].
destruct(Scalar v V)as(w& ->);cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec _)in E;injection E as _<-;[|auto].
split;[reflexivity|];lazymatch goal with|-YaM ?u _ _ _/\ _=>apply(YbSe s u ev rec tail offset Ch Place Bound Unused eq_refl)end.
intros a Apart;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End QaAK.
Module QaAL.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QZ Qih QWG QaL Qap QjU QbD QaG Qah Qaw QaAK QcX Qgy QcD Qe5 Qui Qa9S.
Definition YbSg {F} ev rec tail cap(s:state 64 F):=YaM s ev rec tail/\Ygt s((ev,rec)::tail)<=cap.
Definition YbSh {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Lemma YbSi {F} key keys(s t:state 64 F)w:YbSh keys s ->YbSh(key::keys) (set_var key(ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key))as[->|Dif].
- exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as[Eq|In];[congruence|];destruct(K x In)as(v&W);exists v;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys(e:exp 64):bool:=match e with|Var Local k=>existsb(fun x=>bool_decide(x=k))keys|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma YbSj {F} keys(s:state 64 F)e:YbSh keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn[word_value]in Check;try discriminate Check.
- injection Read as<-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as(x&In&Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In)as(w&W);cbn[eval]in Read;rewrite W in Read;injection Read as<-;eauto.
- destruct s0;try discriminate Check;exact(Yg4 _ _ _ Read).
- exact(Yxh _ _ _ _ Read).
Qed.
Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@YbSg F ev rec tail cap.
Lemma YbSk(s t:state 64 F):Yy t=Yy s ->ok s ->ok t.
Proof. intros Eq[Ch B];destruct(Ysm s t _ _ _ Eq Ch)as(Ct&W);split;[exact Ct|lia]. Qed.
Hypothesis Place:Yjo ev rec tail.
Definition YbSl(allow:mlstring->bool):=forall f vs b ls sh(s t:state 64 F)r,allow f=true ->lookup_code Yh f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma YbSm {f} : @Y11 F f ->forall vs b ls sh(s t:state 64 F)r,lookup_code Yh f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M[Ch B]Run.
pose proof(Pure vs b ls sh L(set_locals ls(dec_clock s))t r(proj1 M)Run)as Same.
destruct(Ysm s t _ _ _ Same Ch)as(Ct&W);split;[exact Ct|lia].
Qed.
Lemma YbSn vs b ls sh(s t:state 64 F)r:lookup_code Yh(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M[Ch B]Run;unfold lookup_code in L.
assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool eqn:A in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in A as[_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v])by(inversion T as[|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as[v ->];destruct(YayN _ _ T)as(amount& ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(Ysm s st _ _ _ eq_refl Ch)as(Ch' &Same);destruct(YbNG st t ev rec tail amount r M Ch' Place eq_refl Run)as(Ct&W);change(Ygt st((ev,rec)::tail))with(Ygt s((ev,rec)::tail))in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End QaAL.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QZ Qih QWG QaL Qap QjU QbD QaG Qah Qaw QaAK QcX Qgy QcD Qe5 Qui Qa9S QaAL QbU.
Definition write_field keys offsets(a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets&&word_value keys e|None=>false end.
Definition YbSo calls keys offsets(p:prog 64):=match p with|Store a e=>write_field keys offsets a e|Call(Some(None,None))f _=>calls f|_=>false end.
Fixpoint cap_check calls keys offsets(p:prog 64):bool:=match p with|Dec k One _ b=>cap_check calls(k::keys)offsets b|DecCall k One f _ b=>calls f&&cap_check calls(k::keys)offsets b|Seq a b=>YbSo calls keys offsets a&&cap_check calls keys offsets b|If _ a b=>cap_check calls keys offsets a&&cap_check calls keys offsets b|panLang.Return _|panLang.Skip|Raise _ _=>true|_=>YbSo calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=Yfs(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold Yfs;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@YbSg F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:Yjo ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280/\~List.In i YaxW.
Hypothesis Env:@YbSl F ev rec tail cap calls.
Ltac YbSp st H:=eapply(YbSk ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:YbSo calls keys offsets p=true ->forall(s t:state 64 F)r,mapped s ->YbSh keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t/\(r=None ->locals t=locals s).
Proof.
destruct p;cbn[YbSo];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr)as[off|]eqn:Addr in Q;[pose proof(field_address _ _ Addr)as Eq;subst addr|discriminate Q]end;apply Bool.andb_true_iff in Q as[A S];apply existsb_exists in A as(i&In&Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off)in*.
destruct(Off i In)as(B&Unused);destruct Ch as(Chain&Limit).
destruct(YbSf start fin ev rec tail i _ r Chain Place B Unused(YbSj keys start _ K S)E)as(Loc&Ct&Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as[[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;split;[YbSp start Ch|discriminate]].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;split;[YbSp start Ch|discriminate]].
destruct(clock start=?0);[injection E as<- <-;split;[YbSp start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as<- <-;split;[YbSp u Cu|discriminate]].
destruct(negb _)in E;injection E as<- <-;split;try(YbSp u Cu);auto;discriminate.
Qed.
Theorem YbSq p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F)r,mapped s ->YbSh keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(Yf7 _ Yhb pc eq_refl start fin r(proj1 M)E)as Same;exact(YbSk ev rec tail cap start fin Same Ch)end].
- destruct s;cbn[cap_check YbSo]in Q;try discriminate;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[v|];[|injection E as _<-;exact Ch];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as _<-;exact Ch].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[out u]eqn:B;injection E as<- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st)by(YbSp start Ch);pose proof(IHp _ Q st u out M(YbSi _ _ start start w K)Cs B)as Cu;YbSp u Cu end.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start))as[out u]eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B)as(Cu&Loc).
destruct out;[injection E as _<-;exact Cu|];refine(IHp2 keys D u fin r(YQ _ _ _ _ B M)_ Cu E).
intros k In;destruct(K k In)as(w&W);exists w;unfold Ya;rewrite Loc;auto.
- cbn[cap_check]in Q;apply Bool.andb_true_iff in Q as[A D];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval start e)as[[[w]| | ]|];try solve[injection E as _<-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn[cap_check YbSo]in Q;try discriminate;apply Bool.andb_true_iff in Q as[A D].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _<-;exact Ch].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as _<-;exact Ch].
destruct(clock start=?0);[injection E as _<-;YbSp start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[out u]eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B)as Cu.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;YbSp u Cu].
destruct(_&&_)%bool eqn:S;[apply Bool.andb_true_iff in S as[S _];apply bool_decide_spec in S|injection E as _<-;YbSp u Cu].
destruct v as[[w]| | ];try discriminate S.
destruct(evaluate(p,_))as[o y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st)by(YbSp u Cu);pose proof(IHp _ D st y o(YQ _ _ _ _ B M) (YbSi _ _ start u w K)Cs Y)as Cy;YbSp y Cy end.
Qed.
End Check.
End QaAM.
Module Q8Q.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QZ Qih QWG QaL Qap QjU QbD QaG Qah Qaw QaAK QcX Qgy QcD Qe5 Qui Qa9S QaAL.
Definition arithmetic_reads:=grant(strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma YbSr {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@Y11 F(strlit "add_sat")).
{ apply(Ya8i no_reads _[(strlit "a",One);(strlit "b",One)] (Yi guestFn_add_sat)One);[vm_compute;reflexivity|exact Yhb|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads))by(apply Ya8j;[exact Yhb|exact A]).
assert(B:@Y11 F(strlit "ceil32")).
{ apply(Ya8i(grant(strlit "add_sat")no_reads)_[(strlit "v",One)] (Yi guestFn_ceil32)One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)))by(apply Ya8j;assumption).
unfold arithmetic_reads;apply Ya8j;[exact E2|].
apply(Ya8i(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))_[(strlit "n",One)] (Yi guestFn_words_of)One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition YbSs:=grant(strlit "charge_gas")arithmetic_reads.
Lemma YbSt {F} ev rec tail cap:Yjo ev rec tail ->
@YbSl F ev rec tail cap YbSs.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold YbSs,grant in A.
destruct(decide _)as[<-|Other].
- exact(YbSn ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(YbSm ev rec tail cap(YbSr f A)vs b ls sh s t r L M Ch Run).
Qed.
End Q8Q.
Module QaAN.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qbl Qa8 QaAG QW1 QUR Qe5 Qa2j QcD.
Fixpoint precompile_target p(plan:pre_plan p)idx:option mlstring:=match plan with|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p(plan:pre_plan p):bool:=match plan with Last q=>YlJ no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End QaAN.
Module QaAO.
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
Import QnG Qdf QU QN QBV QBw Qa1M QbM QcL QbR Qat QT QQ Qfi QmB QaE.
Open Scope N_scope.
Import asm.
Import Qyo Qa1N Qa1O QaO Qa0I QbJ Qa1P Qji Qab QcT Qsz Qa0Y QoP.
Definition outer_step(p:prog 64):=match p with Seq(Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit(p:prog 64) :option(prog 64) :=match p with|While _ b=>if outer_step b then Some p else outer_visit b|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit(Yi guestFn_divmnu)with Some p=>p|_=>panLang.Skip end.
Definition YbSu:=match outer_loop with While _(Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape:outer_loop=While(positive_guard(strlit "j")) (Seq(Yw3(strlit "j"))YbSu).
Proof. reflexivity. Qed.
Definition YbSv n:=1+(YI(Yw3(strlit "j"))+declaration_work YbSu n).
Lemma YbSw {F} n:Yb4f=Some n ->
@Yci F YI(Seq(Yw3(strlit "j"))YbSu) (YbSv n).
Proof.
intros Price s r t k M E ok W.
refine(YsL s _ _(YI(Yw3(strlit "j")))_ _ _ r t k E ok W).
- intros out fin v;apply(Ye8 _ YaIs(Yw3(strlit "j"))_ eq_refl s out fin v M).
- intros u Run;apply YWn.
pose proof(YQ _ _ _ _ Run M)as U.
cbn[YbSu outer_loop outer_visit outer_step Yi guestFn_divmnu body after_declarations];intros a _ b _ c _ q _ rh _.
intros out fin v;apply(Yb4h n Price(set_var(strlit "rhat")rh(set_var(strlit "qhat")q(set_var(strlit "ujn2")c(set_var(strlit "ujn1")b(set_var(strlit "ujn")a u)))))out fin v U).
Qed.
Definition YbSx g p:=if outer_step p then option_map(fun n=>
(YI(While g p)+YbSv n)*YaIt)Yb4f
else division_loop_extra 2 g p.
Definition YbSy:=normal_quote_using YbSx YaIr(Yi guestFn_divmnu).
Lemma YbSz {F} extra:YbSx(positive_guard(strlit "j")) (Seq(Yw3(strlit "j"))YbSu)=Some extra ->
@Yci F YI outer_loop(YI outer_loop+extra).
Proof.
unfold YbSx;change(outer_step(Seq(Yw3(strlit "j"))YbSu))with true.
destruct Yb4f as[n|]eqn:Price;[intros[= <-]|discriminate].
rewrite outer_shape;apply YaIv;[reflexivity|apply YbSw,Price].
Qed.
Lemma YbT0 {F}:@loop_obligations YbSx F(Yi guestFn_divmnu).
Proof.
cbv[Yi guestFn_divmnu body];cbn[loop_obligations];repeat split.
all:first[exact(@YbSz F)|unfold YbSx;apply YaIw;[division_obligations|division_iterations]].
Qed.
Theorem YbT1 {F} n:YbSy=Some n ->
@Yci F YI(Yi guestFn_divmnu)n.
Proof. apply YBq;[apply YaIs|apply YbT0]. Qed.
Example revised_divider_checked:YbSy=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.
Import QcB Qqd Qoe Qbk.
Definition YbT2:Yos:=FEMPTY|+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma YbT3 {F}:@Ydt F(YaW YbT2).
Proof.
assert(D:FLOOKUP Yh(strlit "divmnu")=Some(map(fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(Yi guestFn_divmnu,One)))by(vm_compute;reflexivity).
refine(@Ymx F _ _ _ _ _ _ _ D(YbT1 _ revised_divider_checked)).
intros f args p sh n L Q;apply(YaK1 _ _ _ _ _ L);unfold YaW in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition YbT4:=map strlit["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition YbT5:=List.fold_left YaK5 YbT4 YbT2.
Lemma YbT6 {F}:@Ydt F(YaW YbT5).
Proof.
unfold YbT5;generalize(@YbT3 F);generalize YbT2;induction YbT4 as[|f rest IH];intros m S;[exact S|apply IH,YaK7,S].
Qed.
End QaAO.
Module QaAP.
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
Import QnG Qdf QU QN QBV QBw Qa1M QbM QcL QbR Qat QT QQ Qfi QmB QaE.
Open Scope N_scope.
Import asm.
Import Qyo Qa1N Qa1O QaO Qa0I QbJ Qa1P Qji Qab QcT Qsz Qa0Y QoP QaAO QCr Qa5s.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add[Op Sub[local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition YbT7:prog 64:=Assign Local(strlit "j")count_expr.
Definition YbT8 {F} (s:state 64 F) (m n:word 64):=mapped s/\ Ya s(strlit "m")m/\ Ya s(strlit "n")n.
Definition YbT9 {F} (p:prog 64)m n price:=forall s:state 64 F,YbT8 s m n ->QcT.YbM s p price.
Lemma YbTA {F} (s t:state 64 F)m n:Ya s(strlit "m")m ->Ya s(strlit "n")n ->evaluate(YbT7,s)=(None,t) ->Ya t(strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct(YcY _ _ _ _ E)as(x&X& ->).
cbn[count_expr local_arg eval extra.OPT_MMAP]in X;rewrite M,Nw in X.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x)in X;rewrite(proj1 WORD_ADD_0)in X;injection X as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value(m n:word 64):w2n n<=w2n m ->w2n m+1<dimword 64 ->w2n((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616)in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by(apply WORD_LS;exact A).
change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[reflexivity|change(w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition YbTB m n:=YI outer_loop+
(YI outer_loop+YbSv 1752440687144141325498)*(m-n+1).
Lemma YbTC {F} (s t:state 64 F)m n:YbT8 s m n ->w2n n<=w2n m ->w2n m+1<dimword 64 ->evaluate(YbT7,s)=(None,t) ->QcT.YbM t outer_loop(YbTB(w2n m) (w2n n)).
Proof.
intros(Map&M&Nw)A B Init;pose proof(YbTA s t m n M Nw Init)as J.
intros r z k Run NT W;unfold YbTB;rewrite outer_shape in*.
rewrite<-(count_value m n A B),<-(Ywj w2n _ _ _ J).
eapply(Ynt YI _ _(fun st j=>mapped st/\ j=YuD w2n st(strlit "j")) (YbSv 1752440687144141325498));
[|exact(conj(YQ _ _ _ _ Init Map)eq_refl)|exact Run|exact NT|exact W].
intros st j v res u[S ->]G nz clk Step ok;split.
- intros h H;exact(YbSw _ region_price_checked(dec_clock st)res u h S Step ok H).
- destruct(Ya7Y _ _ _ G nz)as(w&Slot&Pos).
rewrite(Ywj _ _ _ _ Slot);destruct res as[res|];[destruct res|];try exact Pos.
all:pose proof(Ya7d(strlit "j")YbSu(dec_clock st)u w _ eq_refl Slot Step ltac:(auto))as After;exists(YuD w2n u(strlit "j"));split;
[rewrite(Ywj _ _ _ _ After),word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n w);lia]
|split;[exact(YQ _ _ _ _ Step S)|reflexivity]].
Qed.
Definition YbTD:=normal_quote_using(division_loop_extra 2)YaIr.
Definition YbTE(p:prog 64):=match p with Seq _(Seq(While _ b)_)=>outer_step b|_=>false end.
Definition YbTF:=match Yi guestFn_divmnu with|Dec _ _ _(Dec _ _ _(Seq _ long))=>let fix tail(p:prog 64):=if YbTE p then match p with Seq _(Seq _ b)=>b|_=>panLang.Skip end
else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long|_=>panLang.Skip end.
Definition YbTG:=Seq YbT7(Seq outer_loop YbTF).
Definition start_price m n tail:=1+(YI YbT7+(1+(YbTB m n+tail))).
Lemma YbTH {F} m n tail:w2n n<=w2n m ->w2n m+1<dimword 64 ->
@Yci F YI YbTF tail -> @YbT9 F YbTG m n(start_price(w2n m) (w2n n)tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as(M&A&B);apply YsL.
- intros r t k;apply(Ye8 _ YaIs YbT7 _ eq_refl s r t k M).
- intros u E;apply YsL.
+exact(YbTC s u m n(conj M(conj A B))Le Cap E).
+intros z L r t k;apply(Tail z r t k(YQ _ _ _ _ L(YQ _ _ _ _ E M))).
Qed.
Definition YbTI k:=negb(bool_decide(k=strlit "m") ||bool_decide(k=strlit "n")).
Lemma YbTJ {F} (s t:state 64 F)k v m n:YbTI k=true ->YbT8 s m n ->mapped t ->YbT8(set_var k v(set_locals(locals s)t))m n.
Proof.
intros Good(Map&A&B)Mt;split;[exact Mt|].
unfold YbTI in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[Km Kn].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct(decide _)as[Same|Diff];try assumption;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in*;discriminate.
Qed.
Lemma YbTK {F} p tail m n a b:framed(strlit "m")p=true ->framed(strlit "n")p=true ->
@Yci F YI p a -> @YbT9 F tail m n b ->
@YbT9 F(Seq p tail)m n(1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s(M&A&B);apply YsL.
- intros r t k;exact(Paid s r t k M).
- intros u E;apply Tail;split;[exact(YQ _ _ _ _ E M)|].
unfold Ya;rewrite(Ybi _ _ Mfr _ _ _ E Logic.I),(Ybi _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma YbTL {F} k sh e tail m n b:YbTI k=true -> @YbT9 F tail m n b ->
@YbT9 F(Dec k sh e tail)m n(YI(Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine(Yq4 _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact(YbTJ s s k v m n Fresh Inputs(proj1 Inputs)).
Qed.
Lemma YbTM {F} k sh f args tail m n a b:YbTI k=true ->YaIr f=Some a -> @YbT9 F tail m n b ->
@YbT9 F(DecCall k sh f args tail)m n(YI(DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply(YavW _ _ _ _ _ a b s(fun _=>True));[exact(proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact(YaIs _ _ _ _ _ L Price(set_locals ls(dec_clock s))r t h(proj1 Inputs)).
- intros u v Map _;apply Tail;exact(YbTJ s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n(p:prog 64):option N:=if YbTE p then option_map(start_price m n) (YbTD YbTF)else
match p with|Seq a b=>Yji 1(YoM(YbTD a) (packed_quote m n b))
|Dec _ _ _ b=>Yji(YI p) (packed_quote m n b)
|DecCall _ _ f _ b=>Yji(YI p) (YoM(YaIr f) (packed_quote m n b))
|_=>None end.
Fixpoint spine_checks {F} (p:prog 64) :Prop:=if YbTE p then p=YbTG/\ @loop_obligations(division_loop_extra 2)F YbTF else
match p with|Seq a b=>framed(strlit "m")a=true/\ framed(strlit "n")a=true/\
@loop_obligations(division_loop_extra 2)F a/\ @spine_checks F b|Dec k _ _ b|DecCall k _ _ _ b=>YbTI k=true/\ @spine_checks F b|_=>False end.
Lemma YbTN {F} m n p price:w2n n<=w2n m ->w2n m+1<dimword 64 ->
@spine_checks F p ->packed_quote(w2n m) (w2n n)p=Some price -> @YbT9 F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn[spine_checks]in C;cbn[packed_quote]in Q;match type of C with context[if YbTE ?cmd then _ else _]=>destruct(YbTE cmd)eqn:Mark end;try solve[destruct C as(Eq&Checks);rewrite Eq;destruct(YbTD YbTF)as[b|]eqn:T;[injection Q as<-|discriminate];apply YbTH;[exact Le|exact Cap|exact(YBq _ _ YaIs _ _ Checks T)]];try contradiction.
- destruct C as(Fresh&Chk);destruct(packed_quote _ _ p)as[b|]eqn:B;[injection Q as<-|discriminate].
apply YbTL;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as(M&Nw&Chk&Rest);destruct(YbTD p1)as[a|]eqn:A,(packed_quote _ _ p2)as[b|]eqn:B;try discriminate.
injection Q as<-;apply YbTK;[exact M|exact Nw|exact(YBq _ _ YaIs _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as(Fresh&Rest);match type of Q with context[YaIr ?f]=>destruct(YaIr f)as[a|]eqn:A end;destruct(packed_quote _ _ p)as[b|]eqn:B;try discriminate.
injection Q as<-;apply YbTM;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma YbTO {F}:@spine_checks F(Yi guestFn_divmnu).
Proof.
cbv[Yi guestFn_divmnu body];cbn[spine_checks YbTE outer_step];repeat split;first[reflexivity|division_obligations|unfold YbTF;cbn[Yi guestFn_divmnu body YbTE outer_step];division_obligations].
Qed.
Definition YbTP:list N:=[0;1;2;3;4;5;6;7;8].
Lemma YbTQ n:n<=8 ->List.In n YbTP.
Proof. cbn[YbTP List.In];lia. Qed.
Definition YbTR:=39660499759751141272831.
Definition YbTS:=forallb(fun m=>forallb(fun n=>if n<=?m then
match packed_quote m n(Yi guestFn_divmnu)with Some price=>price<=?YbTR|_=>false end
else true)YbTP)YbTP.
Example packed_prices_checked:YbTS=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbTT {F} (s:state 64 F)m n:YbT8 s m n ->w2n n<=w2n m ->w2n m<=8 ->QcT.YbM s(Yi guestFn_divmnu)YbTR.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold YbTS in Check.
apply forallb_forall with(x:=w2n m)in Check;[|apply YbTQ;lia].
apply forallb_forall with(x:=w2n n)in Check;[|apply YbTQ;lia].
rewrite(proj2(N.leb_le _ _)Le)in Check.
destruct(packed_quote _ _ _)as[p|]eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof(YbTN m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia)YbTO Price s Inputs r t k E NT W);lia.
Qed.
Import QJ.
End QaAP.
Module QGL.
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
Import QnG Qdf QU QN QBV QBw Qa1M QbM QcL QbR Qat QT QQ Qfi QmB QaE.
Open Scope N_scope.
Import asm.
Import Qyo Qa1N Qa1O QaO Qa0I QbJ Qa1P Qji Qab QcT Qsz Qa0Y QoP QaAO QCr Qa5s QaAP Qxs QJ QHC QcS QcB.
Local Opaque evaluate Yh.
Lemma YbTU {F} (s:state 64 F)key sh f args tail a b:
(forall p ls rt,entry_call s f args p ls rt ->let entry:=set_locals ls(dec_clock s)in
QcT.YbM entry p a/\
forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->QcT.YbM(set_var key value(set_locals(locals s)mid))tail b) ->QcT.YbM s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection W as<-;lia].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args pc ls rt)by(exists vs;auto).
destruct(Paid pc ls rt Entry)as(Body&Tail).
set(st:=set_locals ls(dec_clock s))in*;destruct(evaluate(pc,st))as[out u]eqn:R.
assert(Ok:out<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI pc st)as(j&J);rewrite J in W.
pose proof(Body _ _ _ R Ok J)as BP;destruct out as[exit|];[destruct exit|];try solve[injection W as<-;lia].
destruct(_&&_)%bool;[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry]=>set(next:=entry)in*end.
destruct(YaL YI tail next)as(h&H);rewrite H in W.
destruct(evaluate(tail,next))as[res z]eqn:T;injection E as<- _.
pose proof(Tail _ _ eq_refl _ _ _ T Nt H);injection W as<-;lia.
Qed.
Definition YbTV k ptr len p a b:=YI(Yaza k ptr len p)+(a+b).
Lemma YbTW {F} (s:state 64 F)key ptr len p(count:word 64)b:mapped s ->eval s len=Some(ValWord count) ->w2n count<=8 ->
(forall(mid:state 64 F)w,mapped mid ->w2n w<=w2n count ->QcT.YbM(set_var(strlit key)(ValWord w)(set_locals(locals s)mid))p b) ->QcT.YbM s(Yaza key ptr len p) (YbTV key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply YbTU;intros pc ls rt Entry st.
destruct(YazZ s _ _ _ _ _ _(proj1 M)Read Entry)as(-> &Slot).
split;[intros r t k E ok W;pose proof(YazY st t count r k Slot E ok W);lia|].
intros v u E;destruct(YazX st u count v Slot E)as(w& -> &B);apply Tail;[exact(YQ _ st u _ E M)|exact B].
Qed.
Definition YbTX {F} (s:state 64 F) (mm n:word 64):=mapped s/\ Ya s(strlit "mm")mm/\ Ya s(strlit "n")n.
Lemma YbTY {F} (s:state 64 F)mm n:YbTX s mm n ->w2n n<=w2n mm ->w2n mm<=8 ->QcT.YbM s YXJ(YI YXJ+YbTR).
Proof.
intros(Map&MM&Nw)Le Cap;apply YaXC;intros vs pc ls rt A L.
destruct(Yazi s n mm vs Nw MM A)as(q&r&u&v& ->).
assert(D:FLOOKUP Yh(strlit "divmnu")=Some(Yazh,(Yi guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ D L)as(-> &DM&DN).
exact(YbTT(set_locals ls(dec_clock s))mm n(conj Map(conj DM DN))Le Cap).
Qed.
Definition wrapper_quote:=YdL(YaW YbT5).
Definition YbTZ:=match scan_suffix with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition YbTa:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition YbTb:=match division_tail with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Example YaO0:scan_suffix=Dec(strlit "i")One(panLang.Const(n2w 0))
(Seq YbTZ(Seq shorter(Seq YbTa(Seq YbTb(Seq YXJ Yazg))))).
Proof. reflexivity. Qed.
Lemma YbTc {F} p(s t:state 64 F)mm n:framed(strlit "mm")p=true ->framed(strlit "n")p=true ->YbTX s mm n ->evaluate(p,s)=(None,t) ->YbTX t mm n.
Proof.
intros A B(Map&M&Nw)E;split;[exact(YQ _ _ _ _ E Map)|].
unfold Ya;rewrite(Ybi _ _ A _ _ _ E Logic.I),(Ybi _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma YbTd {F} (s:state 64 F)p k:wrapper_quote p=Some k ->mapped s ->QcT.YbM s p k.
Proof. intros Q M r t h;exact(Ye8 _ YbT6 _ _ Q s r t h M). Qed.
Lemma YbTe {F} (s t:state 64 F)mm n:YbTX s mm n ->evaluate(shorter,s)=(None,t) ->t=s/\ w2n n<=w2n mm.
Proof.
intros(_&M&Nw)E;rewrite evaluate_eqn in E;cbn[shorter evaluate_body below local_arg eval]in E;rewrite M,Nw in E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n mm) (w2n n)).
- change(evaluate(panLang.Call None(strlit "digits_to_u256") [local_arg "u"],s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[o|]z];[destruct o|];try discriminate;destruct(negb _)in E;discriminate.
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto.
Qed.
Definition YbTf:=1+((YI YXJ+YbTR)+46).
Definition YbTg:=1+(2+(1+(132+YbTf))).
Definition YbTh:=2+(1+(260+(1+(50+YbTg)))).
Local Opaque YbTR YbT5.
Lemma YbTi {F} (s:state 64 F)mm n:YbTX s mm n ->w2n mm<=8 ->QcT.YbM s scan_suffix YbTh.
Proof.
intros(Map&M&Nw)Cap;rewrite YaO0;intros r t k E NT W;refine(Yq4 _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set(u:=set_var(strlit "i")v s).
assert(U:YbTX u mm n)by(split;[exact Map|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine(YsL u _ _ 260 _(YbTd u YbTZ 260 eq_refl Map)_ out rstate cost).
intros z Q;pose proof(YbTc YbTZ u z mm n eq_refl eq_refl U Q)as Z.
apply(YsL z _ _ 50 YbTg(YbTd z shorter 50 eq_refl(proj1 Z))).
intros zz Fall;destruct(YbTe z zz mm n Z Fall)as(-> &Le).
apply(YsL z _ _ 2 _(YbTd z YbTa 2 eq_refl(proj1 Z))).
intros y Reset;pose proof(YbTc YbTa z y mm n eq_refl eq_refl Z Reset)as Y.
apply(YsL y _ _ 132 YbTf(YbTd y YbTb 132 eq_refl(proj1 Y))).
intros w Clear;pose proof(YbTc YbTb y w mm n eq_refl eq_refl Y Clear)as I.
apply(YsL w _ _ _ 46(YbTY w mm n I Le Cap)).
intros fin Divide;exact(YbTd fin Yazg 46 eq_refl(YQ _ _ _ _ Divide(proj1 I))).
Qed.
Definition pair_price:=YbTV "n" "v" (panLang.Const(n2w 8))
(Yaza "mm" "u" (local_arg "m")scan_suffix)183(YbTV "mm" "u" (local_arg "m")scan_suffix 183 YbTh).
Lemma YbTj {F} (s:state 64 F)m:mapped s ->Ya s(strlit "m")m ->w2n m<=8 ->QcT.YbM s Yazb pair_price.
Proof.
intros Map M Cap;apply(YbTW s _ _ _ _(n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set(u:=set_var(strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert(Read:eval u(local_arg "m")=Some(ValWord m))by(unfold u,local_arg;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply(YbTW u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply(YbTi _ mm n);[|lia].
split;[exact Mz|];unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition YbTk:prog 64:=panLang.Call(Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].
Definition YbTl:=declaration_work scan_body(1+(75+pair_price)).
Lemma YbTm {F} (s:state 64 F)m:mapped s ->Ya s(strlit "m")m ->w2n m<=8 ->QcT.YbM s scan_body YbTl.
Proof.
intros Map M Cap;apply YWn.
cbn[scan_body Yi guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set(u:=set_var(strlit "v")v(set_var(strlit "r")r(set_var(strlit "q")q s))).
apply(YsL u YbTk Yazb 75 pair_price(YbTd u YbTk 75 eq_refl Map)).
intros z Run;apply(YbTj z m(YQ _ _ _ _ Run(Map:mapped u)));[|exact Cap].
unfold Ya;rewrite(Ybi(strlit "m")YbTk eq_refl _ _ _ Run Logic.I).
unfold u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.
Import Qqd Qbk.
Definition YbTn(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote(p:prog 64) :option N:=match p with|Seq a b=>Yji 1(YoM(wrapper_quote a) (u256_quote b))
|Dec _ _ _ b=>Yji(YI p) (u256_quote b)
|DecCall _ _ f _ b=>Yji(YI p)
(if YbTn p then YoM(Some YbTl) (wrapper_quote b)else YoM(YaW YbT5 f) (u256_quote b))
|_=>wrapper_quote p end.
Definition YbTo:FLOOKUP Yh(strlit "digits_divmod")=Some(Yazj,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YbTp {F} key sh p b:wrapper_quote p=Some b ->
@Yci F YI(DecCall key sh(strlit "digits_divmod")Yazl p)
(YI(DecCall key sh(strlit "digits_divmod")Yazl p)+(YbTl+b)).
Proof.
intros Tail s r t k M;refine(YbTU s _ _ _ _ _ _ _ _ r t k);intros pc ls rt(args&A&L&_)st.
destruct(Yazm s args A)as(u&d& ->);rewrite(proj1 M)in L.
destruct(Yazk _ _ _ _ _ _ _ _ YbTo L)as(-> &Len).
split;[exact(YbTm st(n2w 8)M Len ltac:(reflexivity))|].
intros v z E;apply YbTd;[exact Tail|exact(YQ _ st z _ E M)].
Qed.
Fixpoint literal_sites(p:prog 64):Prop:=match p with|Seq _ b|Dec _ _ _ b=>literal_sites b|DecCall _ _ f args b=>if YbTn p then f=strlit "digits_divmod" /\ args=Yazl else literal_sites b|_=>True end.
Lemma YbTq {F} p n:literal_sites p ->u256_quote p=Some n -> @Yci F YI p n.
Proof.
revert n;induction p;intros price Check Q;cbn[u256_quote]in Q;try solve[apply Ye8 with(callee:=YaW YbT5);[exact YbT6|exact Q]].
- destruct(u256_quote p)as[n|]eqn:N;[injection Q as<-|discriminate].
intros st r t k M E NT W;refine(Yq4 _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact(IHp n Check eq_refl(set_var m v st)o u h M).
- destruct(wrapper_quote p1)as[a|]eqn:A,(u256_quote p2)as[b|]eqn:B;try discriminate.
injection Q as<-;intros st r t k M;refine(YsL st _ _ _ _(YbTd st p1 a A M)_ r t k).
intros u Run o fin h;exact(IHp2 b Check eq_refl u o fin h(YQ _ _ _ _ Run M)).
- cbn[literal_sites]in Check;destruct(YbTn _)eqn:Is in Check,Q.
+destruct Check as(-> & ->);destruct(wrapper_quote p)as[b|]eqn:B;[injection Q as<-|discriminate].
apply YbTp,B.
+destruct(YaW YbT5 m0)as[a|]eqn:A,(u256_quote p)as[b|]eqn:B;try discriminate Q.
injection Q as<-;intros st r t k M;refine(YavW _ _ _ _ _ a b st(fun _=>True)M _ _ r t k).
*intros ps pc rt ls D;split;[|auto];intros o u h;exact(YbT6 _ _ _ _ _ D A(set_locals ls(dec_clock st))o u h M).
*intros u v Map _ o fin h;exact(IHp b Check eq_refl(set_var m v(set_locals(locals st)u))o fin h Map).
Qed.
Definition YbTr:=u256_quote(Yi guestFn_u256_divmod).
Example u256_sites_checked:literal_sites(Yi guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition YbTs:Yos:=FEMPTY|+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:YbTr=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition YbTt:=List.fold_left YaK5 YbT4 YbTs.
Lemma YbTu {F}:@Ydt F(YaW YbTt).
Proof.
assert(D:FLOOKUP Yh(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yi guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
assert(Seed:@Ydt F(YaW YbTs)).
{ refine(@Ymx F _ _ _ _ _ _ _ D(YbTq _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply(YaK1 _ _ _ _ _ L);unfold YaW in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold YbTt;generalize Seed;generalize YbTs;induction YbT4 as[|f rest IH];intros table Env;[exact Env|apply IH,YaK7,Env].
Qed.
End QGL.
Module QEh.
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
Import Qgd QeU QY QiO QaY Qak Qa5 QcY QU QN QT Qx3 Qaw Qsk Qbk QcB QGL QaAO QaE Qat QQ QtQ QaC.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YbTv:=Comb[One;One;One;One].
Lemma YFi:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,YbTv)).
Proof. vm_compute;reflexivity. Qed.
Definition YbTw(p:prog 64):=match YaTD p with Some(exist _(w,_)_)=>Some w|None=>None end.
Fixpoint stack_debit(p:prog 64) :option(word 64):=match p with|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then stack_debit q else None|Seq _ _=>YbTw p|_=>None end.
Definition YbTx(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=match YaTB leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end|_=>None end.
Local Opaque YfU dispatcher YbTx.
End QEh.
Module QpS.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 Qjo QCo QCp Qba QFH QGK Qju Qyi QJ QQ QiD QP1 Qa62 QRE QBO QTP QbD QGW.
Import alignment.
Import Parameters SourceSemantics.
Import QZ Qap QbV Qd2 Qbl.
Lemma YbTy parent prev rest floor:Yjo parent prev rest ->floor<=w2n prev ->YUV((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros((Lo&Hi&Al) &Below&Tail)Low;change(w2n parent+280<=2965299200)in Hi.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros f[<-|In].
- split;cbn[fst snd];intros i I.
+assert(i<=192)by(cbn[YaxW List.In]in I;intuition lia);rewrite Yq by lia;lia.
+assert(i<=40)by(cbn[YaxV List.In]in I;intuition lia);rewrite Yq by lia;lia.
- refine(Yayb _ _ _ _ Tail f In);intros a[_ H];lia.
Qed.
End QpS.
Module QdH.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ QaJ Qac Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QZ Qih QWG QaL Qap QjU QbD Qui QaG Qah Qaw.
Import QpS Qdd.
Definition YlI(lo size:N) (a:word 64):=w2n a<lo \/lo+size<=w2n a.
Lemma YbTz(ws:list(word_lab 64))addr dom m m':w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->forall a,YlI(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m Room E a Out;cbn[mem_stores]in E;[injection E as<-;reflexivity|].
cbn[List.length]in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _)in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8)by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply Yq;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia)E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[unfold YlI in Out;lia|reflexivity]|unfold YlI in*;rewrite Next;lia].
Qed.
Lemma YLG {F} a e(s t:state 64 F)r dst size:eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 ->
(forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->evaluate(Store a e,s)=(r,t) ->globals t=globals s/\
(forall x,YlI(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s e)as[v|]eqn:V in E;[|injection E as _<-;auto].
cbn[ValWord]in E;destruct(mem_stores _ _ _ _)as[mem|]eqn:Write in E;injection E as _<-;[|auto].
split;[reflexivity|intros x Out];apply(YbTz(flatten v)dst(memaddrs s) (memory s)mem ltac:(pose proof(Width v V);lia)Write);unfold YlI in*;pose proof(Width v V);lia.
Qed.
Definition YbU0 ev rec tail(base:word 64)count:=w2n base+32*count<dimword 64/\YUV((ev,rec)::tail) (YlI(w2n base)(32*count)).
Lemma YbU1 {F} (s t:state 64 F)ev rec tail(base dst:word 64)count i a e r:YaM s ev rec tail ->YbU0 ev rec tail base count ->i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Store a e,s)=(r,t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)=Ygt s((ev,rec)::tail).
Proof.
intros(Ev&Cur&Ch) (Room&Cells)Range Addr A Width E.
destruct(YLG a e s t r dst 32 A ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)E)as(G&Write).
assert(Safe:forall x,YlI(w2n base)(32*count)x ->memory t x=memory s x)by(intros x H;apply Write;unfold YlI in*;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(Y4C _ _ _ _ Cells Safe)].
exact(Yaxa _ _ _ _ _ _ Ch(fun f I=>proj2(Cells f I))Safe).
Qed.
End QdH.
Module QaAQ.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY.
Definition YbU2:list N:=[0;16;120;128].
Lemma YbU3 i:List.In i YbU2 ->i<280/\~List.In i YaxW.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];split;cbn[YaxW List.In];intuition lia. Qed.
Definition YbU4:=grant(strlit "pc_add")YbSs.
Lemma YbU5 {F} ev rec tail cap:Yjo ev rec tail ->@YbSl F ev rec tail cap YbU4.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold YbU4,grant in A;destruct(decide _)as[<-|Other].
- assert(Fn:FLOOKUP Yh(strlit "pc_add")=Some([(strlit "n",One)],(Yi guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Q:cap_check YbSs[]YbU2(Yi guestFn_pc_add)=true)by(vm_compute;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>exact(YbSq ev rec tail cap YbSs YbU2 Place YbU3(YbSt _ _ _ _ Place)_[]Q st t r M(fun k In=>False_rect _ In) (YbSk _ _ _ _ s st eq_refl Ch)Run)end.
- exact(YbSt _ _ _ _ Place _ _ _ _ _ _ _ _ A L M Ch Run).
Qed.
Lemma YbU6 {F} (s t:state 64 F)ev rec tail ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->evaluate(Yi guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place Run;destruct(Yj s ev 16)as[sp]eqn:Cell.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycg _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YEH s t ev sp ret(proj1 Ch) (YeI s ev 16 sp(proj1 Ch)D Cell)Run)as(G&_&Writes).
exact(YbSe s t ev rec tail 16 Ch Place ltac:(lia)ltac:(cbn[YaxW List.In];intuition lia)G Writes).
Qed.
Definition YbU7 p:=match YaTD p with|Some(exist _(w,q)_)=>if cap_check YbU4[]YbU2 q then Some w else None|None=>None end.
Fixpoint paid_body(p:prog 64):option(word 64):=match p with|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then paid_body q else None|Seq _ _=>YbU7 p|_=>None end.
Theorem YbU8 {F} p w:paid_body p=Some w ->forall(s t:state 64 F)ev rec tail ret,mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\
Ygt t((ev,rec)::tail)+w2n w<=Ygt s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Run;try discriminate Q.
- change(YbU7(Seq p1 p2)=Some w)in Q;unfold YbU7 in Q.
destruct(YaTD(Seq p1 p2))as[[[amount q]Shape]|]eqn:S in Q;[|discriminate Q].
destruct(cap_check YbU4[]YbU2 q)eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;destruct(YaSx _ _ _ _ _ q start fin ret(proj1 M) (YaTE w)Run)as(val&paid&Pay&Rest).
lazymatch type of Pay with evaluate(_,?st)=_=>destruct(Ysm start st _ _ _ eq_refl Ch)as(Ce&Before);destruct(YbNB st paid ev rec tail w val M Ce Place eq_refl Pay)as(Cp&Debit)end.
set(cap:=Ygt paid((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(YbSq ev rec tail cap YbU4 YbU2 Place YbU3(YbU5 _ _ _ _ Place)_[]Check st fin _(YQ _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (YbSk _ _ _ _ paid st eq_refl(conj Cp(N.le_refl cap)))Rest)as(Cf&End)end.
unfold cap in End;split;[exact Cf|lia].
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then paid_body p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&L&Pop&End& ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YFi L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Ysm start st _ _ _ eq_refl Ch)as(Cs&Initial);destruct(YbU6 st z ev rec tail _ M Cs Place Pop)as(Cz&After)end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(Ysm z st _ _ _ eq_refl Cz)as(Ce&Enter);destruct(IHp Q st u ev rec tail _(YQ _ _ _ _ Pop M)Ce Place End)as(Cu&Paid)end.
lazymatch goal with|-YaM ?last _ _ _/\ _=>destruct(Ysm u last _ _ _ eq_refl Cu)as(Cf&Final);split;[exact Cf|lia]end.
Qed.
End QaAQ.
