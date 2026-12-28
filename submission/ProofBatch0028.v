From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0014 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0016 ProofBatch0020 ProofBatch0021 ProofBatch0010 ProofBatch0015 ProofBatch0008 ProofBatch0022 ProofBatch0009 ProofBatch0007 ProofBatch0003 ProofBatch0023 ProofBatch0026 ProofBatch0027 ProofBatch0012 ProofBatch0011 ProofBatch0006 ProofBatch0004 ProofBatch0024 ProofBatch0025 ProofBatch0001 ProofBatch0013.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Guest Require Ast GasLimit.
From InitE.Baseline Require Submission.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module Qq1.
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
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Q6b Qdx Qu6 QA7 Qrp.
Definition Yf2s {F} (s:state 64 F):=exists ev rec,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
Yj s rec 16=panSem.Word(n2w 0) /\Ybh s ev 64+Ybh s ev 192<=200000000.
End Qq1.

Module QrV.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate Yi.
Definition root_credit {F}(s:state 64 F)ev rec bound:=YaK s ev rec[] /\spendable s ev<=bound.
Lemma YF2 {F}(s t:state 64 F)ev rec bound:
Yx t=Yx s ->root_credit s ev rec bound ->root_credit t ev rec bound.
Proof.
intros Eq(Ch & Gas);split;[exact(proj1(YrG _ _ _ _ _ Eq Ch))|].
pose proof(f_equal fst Eq)as Mem;change(memory t=memory s)in Mem;unfold spendable,Ybh,Yj in *;rewrite Mem;exact Gas.
Qed.


Lemma YgYu {F}(s t:state 64 F)ev rec err rv bound:
mapped s ->Ybd s ->root_credit s ev rec bound ->Yi9 ev rec[] ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros M Em(Ch & Gas)Place Err E.
destruct(Ydyi s t ev rec[]err rv M Em Ch Place Err E)as(Ct & Paid).
split;[exact Ct|];change(spendable t ev+1+YgO t ev rec+0+YgO s ev rec<=spendable s ev+1+YgO s ev rec+0)in Paid;lia.
Qed.
Lemma YgYI {F}(s t:state 64 F)ev rec rv bound:
root_credit s ev rec bound ->Yi9 ev rec[] ->
evaluate(Y9g,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros(Ch & Gas)Place Run;split;[exact(proj1(YljP _ _ _ _ _ _ Ch Place Run))|].
destruct(YIT _ _ _ _(proj1(proj2 Ch))Run)as(_ & [Mem|(_ & Keep)]).
- unfold spendable,Ybh,Yj;rewrite Mem;exact Gas.
- pose proof(proj1(Yag3 _ _ _ Place))as Room;pose proof(proj1(proj2 Place))as Gap.
unfold spendable,Ybh,Yj;rewrite !Keep;[exact Gas| |];intros Eq;apply(f_equal w2n)in Eq;rewrite !YvO in Eq by lia;lia.
Qed.
Definition YasC(r:option(panSem.result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Theorem YiQs {F}(s t:state 64 F)ev rec ret bound:
mapped s ->Ybd s ->Yi9 ev rec[] ->
(forall entry z r,Yl entry=Yl s ->YasC r ->evaluate(prologue,entry)=(r,z) ->root_credit z ev rec bound) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->root_credit t ev rec bound.
Proof.
intros M Em Geo Pro Run;destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
apply(YF2 last t _ _ _ End), (YgYI before last _ _ ret _);try assumption.
destruct Path as[(value & Body & Eq)|(exn & handler & Body & Err & Eq & Hcode & Catch)].
- exact(YF2 z before _ _ _ Eq(Pro en z(Some(panSem.Return value))Entry Logic.I Body)).
- pose proof(Pro en z(Some(Exception(strlit "EvmErr")exn))Entry eq_refl Body)as Credit.
destruct(Yg9 handler before exn Hcode Err Catch)as(err & ls & u & rv & _ & Local & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand;assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(split;[exact C|change(memaddrs(Yl en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z)by exact(YP _ _ _ _ Body Men).
assert(Mst:mapped st)by(split;[exact Hcode|change(memaddrs(Yl st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:Ybd en)by(change(Ybd(Yl en));rewrite Entry;exact Em).
assert(Ez:Ybd z)by exact(YsF _ _ _ _(strlit "evm_empty")Een Body).
assert(Est:Ybd st)by(change(Ybd(Yl st));rewrite Hst;exact Ez).
apply(YF2 u before _ _ _(f_equal(@Yx F)Res)).
exact(YgYu st u ev rec err rv bound Mst Est(YF2 z st _ _ _(f_equal(@Yx F)Hst)Credit)Geo Local Hand).
Qed.
End QrV.

Module QmT.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Definition YVV:=strlit "frame_mem_ptr".
Definition YiPH:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"charge_with_memory";"copy_from_buffer";"execute_block";"extend_memory";"finish_child";"frame_mem_alloc";"frame_mem_release";"frame_new";"frame_open";"generic_call";"generic_create";"main";"mem_init";"op_call";"op_callcode";"op_calldatacopy";"op_codecopy";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_keccak";"op_log";"op_mcopy";"op_mload";"op_mstore";"op_mstore8";"op_return";"op_returndatacopy";"op_revert";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition YaB9 f:=negb(existsb(fun k=>bool_decide(f=k))YiPH).
Example closed_frame_ptr:forallb(entry_ok YVV YaB9)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yaze {F} p(s t:state 64 F)r:code s=Yi ->
keeps_key YVV YaB9 p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)YVV=FLOOKUP(globals s)YVV.
Proof. intros C Q E;exact(Yao _ _ closed_frame_ptr(p,s)C Q r t E). Qed.
End QmT.

Module Qce.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Import QmT QdW.
Import Qow.
Definition YhwU:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"frame_open";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition Yme f:=negb(existsb(fun k=>bool_decide(f=k))YhwU).
Example active_writer_table:forallb(entry_ok(strlit "ev")Yme)(functions guestAst)=true /\forallb(entry_ok(strlit "cur_cont")Yme)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example finish_dispatch_check: keeps_key(strlit "ev")Yme YdO=true /\keeps_key(strlit "cur_cont")Yme YdO=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YaNS {F} (s t:state 64 F)r:code s=Yi ->evaluate(YdO,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(Yao _ _(proj1 active_writer_table)(YdO,s)C(proj1 finish_dispatch_check)r t E)|exact(Yao _ _(proj2 active_writer_table)(YdO,s)C(proj2 finish_dispatch_check)r t E)].
Qed.
End Qce.

Module QxT.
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
Import QgB Qmo.

Import Qgg Qag QbF QQ.
Import list.
Import QbME Qa8 QaM Qe7 Qaa QbK QJ.






Definition Yhal:=List.map(fun k=>(strlit k,One))["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Example Ybli:FLOOKUP Yi(strlit "start_child")=Some(Yhal,(Yh guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YaEr {F} (s:state 64 F)vals pc ls rt:
code s=Yi ->lookup_code(code s)(strlit "start_child")vals=Some(pc,(ls,rt)) ->
YiE(set_locals ls(dec_clock s))Yfw.
Proof.
intros C L;unfold lookup_code in L;rewrite C,Ybli in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv[Yhal List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
repeat match goal with H: snd(_,One)=shape_of ?v |- _=>destruct(Ye4 v(eq_sym H))as(? & ->);clear H end.
intros key Inside;cbn[Yfw List.map List.In]in Inside;repeat destruct Inside as[<-|Inside];try contradiction;eexists;reflexivity.
Qed.
End QxT.

Module QvP.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Definition sk:=strlit "child_mark".
Definition fk:=strlit "child_mem_mark".
Inductive phase:=unseen|scratch_read|both_read.
Definition is_mark(k:mlstring)sh(f:mlstring) (args:list(exp 64))key name:=match sh,args with One,[]=>bool_decide(k=key /\ f=name)|_,_=>false end.
Definition YdjB phase k sh f args:=
if is_mark k sh f args sk(strlit "scratch_mark")then scratch_read else match phase with
|scratch_read=>if is_mark k sh f args fk(strlit "frame_mem_mark")then both_read else unseen
|both_read=>if bool_decide(k<>sk /\k<>fk)then both_read else unseen|unseen=>unseen end.
Definition admissible phase f(args:list(exp 64)):=if bool_decide(f=strlit "start_child")then match phase,args with
|both_read,[a;b;Var Local x;Var Local y;c;d;e;z]=>bool_decide(x=sk /\y=fk)|_,_=>false end else true.
Fixpoint checked phase(p:prog 64):=match p with
|Dec _ _ _ q|While _ q=>checked unseen q
|If _ a b=>checked unseen a &&checked unseen b
|Seq a b=>checked phase a &&checked unseen b
|DecCall k sh f args q=>admissible phase f args &&checked(YdjB phase k sh f args)q
|panLang.Call(Some(_,Some(_,(_,q))))f args=>admissible phase f args &&checked unseen q
|panLang.Call _ f args=>admissible phase f args
|_=>true end.
Definition check_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example guest_start_pairs:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F)f args b ls sh:code s=Yi ->
QJ.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C(vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_start_pairs as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Definition YeIw name key:=FLOOKUP Yi name=Some([],(panLang.Return(Var Global key),One)) .
Example scratch_decl:YeIw(strlit "scratch_mark")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_decl:YeIw(strlit "frame_mem_mark")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
Lemma Yctu {F} (s t:state 64 F)name key pc ls sh ret:
code s=Yi ->YeIw name key ->QJ.entry_call s name[]pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\FLOOKUP(globals s)key=Some ret.
Proof.
intros C D(vs & A & L & _)B;injection A as <-;unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in B.
destruct(FLOOKUP(globals s)key)eqn:Ptr;[|discriminate];destruct(_<=?_)in B;[injection B as -> <-;auto|discriminate].
Qed.
Lemma Ygnl k sh f args key name:is_mark k sh f args key name=true ->k=key /\sh=One /\f=name /\ args=[].
Proof. destruct sh,args;try discriminate;cbn[is_mark];intro H;apply bool_decide_spec in H;intuition. Qed.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition Yegg(s:state 64 F):=exists tail,reached root start(DecCall sk One(strlit "scratch_mark")[]tail)s.
Lemma YjCj(s t:state 64 F)f args b ls rt r:QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->clock t<clock s.
Proof. intros(_ & _ & _ & T)E;pose proof(evaluate_clock _ _ _ _ E)as L;change(clock t<=clock s-1)in L;lia. Qed.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|scratch_read=>exists old w,Yegg old /\clock s<clock old /\globals s=globals old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\Ya s sk w
|both_read=>exists old w v,Yegg old /\clock s<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord v) /\Ya s sk w /\Ya s fk v end.
Lemma YhJ9 mode k sh f args q(s mid:state 64 F)body ls rt val:
code s=Yi ->reached root start(DecCall k sh f args q)s ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh ->
observed mode s ->observed(YdjB mode k sh f args)(set_var k val(set_locals(locals s)mid)).
Proof.
intros C Site Call B Shape Old;pose proof(YjCj _ _ _ _ _ _ _ _ Call B)as Time;unfold YdjB;destruct(is_mark k sh f args sk(strlit "scratch_mark"))eqn:A.
- destruct(Ygnl _ _ _ _ _ _ A)as(-> & -> & -> & ->);destruct(Ye4 val Shape)as(w & ->).
destruct(Yctu _ _ _ _ _ _ _ _ C scratch_decl Call B)as(G & V).
exists s,w;split;[exists q;exact Site|split;[exact Time|split;[exact G|split;[exact V|]]]]. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct mode;[exact I| |].
+ destruct(is_mark k sh f args fk(strlit "frame_mem_mark"))eqn:A2;[|exact I].
destruct(Ygnl _ _ _ _ _ _ A2)as(-> & -> & -> & ->);destruct(Ye4 val Shape)as(v & ->).
destruct(Yctu _ _ _ _ _ _ _ _ C frame_decl Call B)as(_ & V).
destruct Old as(prev & w & P & Earlier & G & S & W);rewrite G in V;exists prev,w,v;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact P|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
+ destruct(bool_decide _)eqn:K;[apply bool_decide_spec in K|exact I].
destruct Old as(prev & w & v & R & Earlier & S & V & W & Vm);exists prev,w,v;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try solve[exfalso;intuition congruence];split;[exact R|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
Qed.
Theorem YeWj p s:code start=Yi ->reached root start p s ->exists phase,checked phase p=true /\observed phase s.
Proof.
intros C Path;induction Path.
- exists unseen;split;reflexivity.
- destruct IHPath as(mode & Q & Ob);pose proof(YN _ _ C _ _ Path)as Code;destruct H;cbn[checked]in Q.
+ exists unseen;exact(conj Q I).
+ exists mode;apply andb_true_iff in Q;tauto.
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists(YdjB mode key sh f args);apply andb_true_iff in Q;split;[tauto|eapply YhJ9;eassumption].
Qed.
End Reach.
End QvP.

Module QEy.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Lemma YeD1 phase args:admissible phase(strlit "start_child")args=true ->
phase=both_read /\exists a b c d e z,args=[a;b;Var Local sk;Var Local fk;c;d;e;z].
Proof.
unfold admissible;rewrite(proj2(bool_decide_spec _)eq_refl);destruct phase;try discriminate.
destruct args as[|a[|b[|x rest]]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
destruct rest as[|y rest];try discriminate;destruct y;try discriminate;destruct v;try discriminate.
destruct rest as[|c[|d[|e[|z[|more rem]]]]];try discriminate.
intros H;apply bool_decide_spec in H as(-> & ->);split;[reflexivity|exists a,b,c,d,e,z;reflexivity].
Qed.
Lemma YhJQ {F} (s:state 64 F)a b c d e z args pc ls sh scratch frame:
code s=Yi ->Ya s sk scratch ->Ya s fk frame ->
OPT_MMAP(eval s)[a;b;Var Local sk;Var Local fk;c;d;e;z]=Some args ->
lookup_code(code s)(strlit "start_child")args=Some(pc,(ls,sh)) ->
Ya(set_locals ls(dec_clock s))sk scratch /\Ya(set_locals ls(dec_clock s))fk frame.
Proof.
intros C S Fm A L;cbn[OPT_MMAP eval]in A;rewrite S,Fm in A.
repeat match type of A with context[eval s ?x]=>destruct(eval s x)eqn:? in A;[|discriminate A]end;injection A as <-.
unfold lookup_code in L;rewrite C,Ybli in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
split;reflexivity.
Qed.
End QEy.

Module QeS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Definition YwO(gs:fmap mlstring(panSem.v 64)) :=
match FLOOKUP gs(strlit "heap_ptr")with
|Some(Val(Word p))=>if w2n p<=?w2n Yy then w2n Yy-w2n p else 1+w2n Yy
|_=>1+w2n Yy end.
Lemma YcSP gs:YwO gs<=2952790017.
Proof.
unfold YwO;change(w2n Yy)with 2952790016;
destruct(FLOOKUP gs _)as[[[p]| |]|];try reflexivity;destruct(_<=?_);lia.
Qed.
Lemma Yex2 {F} bytes pc ls rt(s t:state 64 F)val:
code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord bytes]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->
YwO(globals t)<=YwO(globals s) /\
(w2n bytes<>0 ->YwO(globals t)<YwO(globals s)).
Proof.
intros C L E;unfold lookup_code in L;rewrite Yet in L;
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(YdK _ _ bytes val)in E;[|exact C|reflexivity].
destruct E as(p & Old & Room & Cap & _ & _ & Writes).
unfold YwO;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yaa p bytes))(w2n Yy));[|lia].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within)|];split;intros;lia.
Qed.
End QeS.

Module QdK.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qaw QiZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbP.
Import finite_map.
Import string.
Section Invariant.
Variable holds:fmap mlstring(panSem.v 64)->Prop.
Hypothesis unrelated:forall gs key v,YaZF Global key=true ->holds gs ->holds(gs |+ (key,v)).
Definition Y5i {F} p := forall(s t:state 64 F)r,mapped s -> holds(globals s) ->
evaluate(p,s)=(r,t) -> successful r -> holds(globals t).
Definition YfLu {F} f := forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->
forall(s t:state 64 F)v,mapped s -> holds(globals s) -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> holds(globals t).
Definition YtB {F} allow := forall f,allow f=true -> @YfLu F f.
Lemma Yhsg {F} k key v(s:state 64 F) :
YaZF k key=true -> holds(globals s) -> holds(globals(set_kvar k key v s)).
Proof. destruct k;[auto|apply unrelated]. Qed.
Lemma YjaS {F} p : inert_primitive p=true -> @Y5i F p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
unfold sh_mem_load in E;
repeat first[solve[injection E as <- <-;exact A]|
solve[injection E as <- <-;exact(Yhsg _ _ _ s H A)]|
match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma YlLM {F} g b : @Y5i F b -> @Y5i F(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(bool_decide _);[injection E as <- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as <- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok || exact I];try solve[injection E as <- <-;contradiction].
all: exact(IH(clock u)ltac:(lia)u eq_refl t r(YP _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.

Lemma Yp8 {F} allow : @YtB F allow -> forall p,arena_check allow p=true -> @Y5i F p.
Proof.
intros Env p;induction p;cbn[arena_check];try apply YjaS;try apply IHp;try(intros Check;apply YlLM,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;exact A];destruct(bool_decide _);[|injection E as <- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as <- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YP _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all: try apply Bool.andb_true_iff in Check as[Check Safe].
all: destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
all: pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;first[exact Post|exact(Yhsg _ _ _(set_locals(locals st)u)Safe Post)].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YP _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.

Lemma YCI {F} allow f : @YtB F allow -> @YtB F(Yp4 allow f).
Proof.
intros Env;unfold Yp4;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(arena_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Yp8 allow Env body Check st t _ M A Run I)end.
Qed.
End Invariant.
End QdK.

Module Qhp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Definition YK9 f:=bool_decide(f=strlit "alloc").
Definition YcQd:=map strlit["_node_needs_rlp";"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";
"rlp_bytes_encoded_len";"rlp_value_encoded_len";"_node_rlp_begin";"mpt_fail";"node_ref_len";"rlp_list_header_len";
"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";"memcpy";"rlp_encode_bytes";"memzero";"keccak_f1600";
"keccak_absorb_block";"keccak256";"node_hash_cached";"node_write_ref";"_node_rlp_finish"].
Definition Yeth:=fold_left Yp4 YcQd YK9.
End Qhp.

Module Qmf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.




Definition YXy:=match Yj0 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _
(Seq _(If _ p _)))))=>p|_=>panLang.Skip end.
Definition Y5w:=match Yj0 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _
(Seq _(If _ _ p)))))=>p|_=>panLang.Skip end.
Definition YbGF:=match Yj0 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _
(Seq _(If e _ _)))))=>e|_=>Const(n2w 0)end.
Definition YbeJ:=match YXy with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example fill_push_code:YXy=DecCall(strlit "cf")One(strlit "scratch_alloc")[Const(n2w 48)]YbeJ.
Proof. reflexivity. Qed.
End Qmf.

Module Qil.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Lemma YxH {F} root(start:state 64 F)k sh e p(s t:state 64 F):
reached root start(Dec k sh e p)s -> evaluate(Dec k sh e p,s)=(None,t) ->
exists v last,eval s e=Some v /\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(None,last) /\t=YcP s last k.
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(p,_))as[r last]eqn:R in E;injection E as -> <-.
exists v,last;split;[exact V|split;[eapply reached_child;[exact Site|apply dec_run;assumption]|auto]].
Qed.
Definition Yksc {F} root(start s t:state 64 F)rv:=exists(args:list(panSem.v 64))ls sh(entry last:state 64 F),
reached root start(Yh guestFn_htab_del)entry /\ lookup_code(code s) (strlit "htab_del")args=Some(Yh guestFn_htab_del,(ls,sh)) /\
Yl entry=Yl s /\ locals entry=ls /\
evaluate(Yh guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ Yl t=Yl last /\ (forall tab,Ya s(strlit "t")tab -> Ya entry(strlit "t")tab).
Lemma Yd8D {F} root(start s t:state 64 F):reached root start truncate_body s ->code s=Yi ->
evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\ exists rv,Yksc root start s t rv /\ (rv<>ValWord(n2w 1) -> t=set_clock(clock t)s).
Proof.
intros Site C E;destruct(YxH _ _ _ _ _ _ _ _ Site E)as(pos & u & _ & R1 & Tail & ->).
destruct(YxH _ _ _ _ _ _ _ _ R1 Tail)as(leaf & z & _ & R2 & Call & ->).
lazymatch type of Call with evaluate(_,?q)=_=>set(arg_state:=q)in * end.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A in Call;try discriminate Call.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in Call;try discriminate Call.
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
assert(Code:code arg_state=Yi)by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(clock arg_state=?0)eqn:Clock in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(?p,?st)]=>set(entry:=st)in *;destruct(evaluate(p,entry))as[[r|]last]eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct(negb _)in Call;try discriminate Call;injection Call as <-.
lazymatch goal with |- locals ?t=locals s /\ _=>set(finish:=t)end.
assert(Loc:locals finish=locals s).
{ unfold finish;apply YcED with(v:=pos);apply YcED with(v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;split;[eapply reached_child;[exact R2|eapply called_run with(rt:=One);exists args;split;[exact A|split;[exact L|apply N.eqb_neq;exact Clock]]]|];repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn[extra.OPT_MMAP]in A.
assert(Ta:FLOOKUP(locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change(FLOOKUP(locals arg_state) (strlit "t"))with(eval arg_state(Var Local(strlit "t")))in Ta.
rewrite Ta in A;cbn[option.OPTION_BIND Basics.compose]in A.
lazymatch type of A with context[eval arg_state ?k]=>destruct(eval arg_state k)eqn:Key in A end;[|discriminate A].
cbn[option.OPTION_BIND Basics.compose]in A;injection A as <-;reflexivity.
- intro Miss;apply YaYU;[exact Loc|exact(Ya07 entry last v C B Miss)].
Qed.
End Qil.

Module Qb1w.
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
Import Qa7 QpH Q48 QaEo Qat Qbho QaFw Qaw QhP Qae QaEQ QT.
Local Opaque Yi evaluate.
Lemma Ye1X {F} g args tail(s t:state 64 F)out:
code s=Yi ->
evaluate(Seq(If g(panLang.Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst w;reflexivity.
- cbn[negb]in E;destruct(evaluate(panLang.Call _ _ _,s))as[[r|]u]eqn:R;[injection E as -> ->|];exfalso;exact(Y8e _ _ _ _ C R I).
Qed.
Theorem YiHP {F} (s t:state 64 F)hp fp sp arr p n np nl flag out:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(Ybrs,s)=(Some(panSem.Return out),t) ->
exists q,out=Yvq q /\memory t(q+n2w 64)%w=panSem.Word np /\memory t(q+n2w 72)%w=panSem.Word nl /\0<w2n nl.
Proof.
intros C Ptr Ord A P Narg Cn E.
pose proof(Ye1X _ _ _ s t out C E)as Guard.
cbn[eval]in Guard;rewrite Cn in Guard;cbn[ValWord word_cmp]in Guard.
assert(Pos:0<w2n nl).
{ destruct(N.eq_dec(w2n nl)0)as[Zero|Pos];[|lia].
assert(Z:nl=n2w 0)by(rewrite <-Zero;apply eq_sym,n2w_w2n).
subst nl;cbn in Guard;discriminate. }
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in
w2n q+88<=dimword 64 ->evaluate(Y3p(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\(memory u(q+n2w 64)%w=panSem.Word np /\memory u(q+n2w 72)%w=panSem.Word nl) /\
(forall a,YwE q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Trace:store_trace entry q(Yvq q) (YbeC arr p n np nl) (Y3p(strlit "rec"))).
{ apply(Ybru entry q arr p n np nl flag);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(Yah4 _ _ _ _ _ _ _ _ eq_refl Trace Run)as(Val & _ & Mem).
split;[exact Val|split].
- split;[rewrite Mem,YSp;[reflexivity|vm_compute;reflexivity|repeat constructor]|rewrite Mem,YSp;[reflexivity|vm_compute;reflexivity|repeat constructor]].
- intros a Away;rewrite Mem;apply Yhsx;[repeat constructor|exact Fit|exact Away]. }
destruct(Ya9e(strlit "rec")s t hp fp sp out(fun u q=>memory u(q+n2w 64)%w=panSem.Word np /\ memory u(q+n2w 72)%w=panSem.Word nl)
C Ptr Ord Ready E)as(q & u & Val & Mem & Cell & _);exists q;rewrite Mem;tauto.
Qed.
End Qb1w.

Module QbFo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import Qgk Qae Q48.
Import Parameters.
Import QhD QpH.
Import QaEQ Qdr QaEo QhP Qa7 QaBv QiC.
Import QaFw Qaon QaMb Qbho Qb1w.
Definition YaYS {F} (t:state 64 F)out :=
forall q,out=Yvq q -> memory t(q+n2w 8)%w=Word(n2w 1) ->
exists nib len,memory t(q+n2w 64)%w=Word nib /\ memory t(q+n2w 72)%w=Word len /\ 0<w2n len.
Lemma YhPe {F} (s t:state 64 F)hp fp sp br arr p n out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
w2n br+176<=w2n hp -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
Yuy s t(w2n sp) /\ YaYS t out.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ memory u(q+n2w 8)%w=Word(n2w 2) /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q /\ Ya entry(strlit "br")br /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as(Q & Br & Arr & Src & Len).
destruct(Yb1h entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val & _ & Fields & High).
split;[exact Val|split;[exact(proj1(proj2 Fields))|exact High]]. }
destruct(Ya9e(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 8)%w=Word(n2w 2))C Ptr O Ready E)as(q & u & Val & Mem & Node & High).
split;[exact High|intros r R Kind];rewrite Val in R;injection R as <-;rewrite Mem,Node in Kind;discriminate.
Qed.

Theorem YhO8 {F} (s t:state 64 F)hp fp sp arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
Yuy s t(w2n sp) /\ YaYS t out.
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(Yaqk input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaBj input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_ & _ & Low & Order & _);lia).
destruct Fresh as(-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Fields:Ya entry(strlit "br")hp /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as(B & Arr & Src & Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
destruct(YhPe entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame)as(High & Slice).
split;[|exact Slice];intros a Above;change(memory u a=memory s a);rewrite High by exact Above;apply Other;right;clear -Above Room Limit Floor;lia.
Qed.

Lemma YiHO {F} (s t:state 64 F)hp fp sp arr p n np nl flag out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(Ybrs,s)=(Some(panSem.Return out),t) -> Yuy s t(w2n sp) /\ YaYS t out.
Proof.
intros C Ptr O A P Narg Cn E.
destruct(YiHP s t hp fp sp arr p n np nl flag out C Ptr O A P Narg Cn E)as(r & V & Nib & Len & Pos).
split;[|intros x X Kind;rewrite V in X;injection X as <-;exists np,nl;auto].
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ True /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:Yb8m entry u q out ExtensionFrame).
{ apply(Yb1l entry u q arr p n np nl flag out);try assumption;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as(Val & _ & _ & High);auto. }
destruct(Ya9e _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E)as(q & u & Val & Mem & _ & High).
exact High.
Qed.


Theorem Yj5h {F} (s t:state 64 F)hp fp sp arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
Yuy s t(w2n sp) /\ YaYS t out.
Proof.
intros M Ptr O A P Narg E.
destruct(YemH s t hp fp sp arr p n out M Ptr O A P Narg E)
as(u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Src & Size & Cn & G & Mem & Finish).
assert(After:Yuy u final(w2n sp) -> YaYS final out ->
Yuy s t(w2n sp) /\ YaYS t out).
{ intros H Slice;split;[intros a Lo;rewrite Mem,H,High by exact Lo;reflexivity|unfold YaYS in *;rewrite Mem;exact Slice]. }
destruct(Yb5R u final out Finish)as[Leaf|Ext].
- destruct(YbFj u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf)as(Val & Room & Pt & Ot & Kept).
apply After;[exact Kept|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(YiHO u final next fp sp arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Au Src Size Cn Ext)as[H S];auto.
Qed.


Theorem YjuA {F} (s t:state 64 F)hp fp sp p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
Yuy s t(w2n sp) /\ YaYS t out.
Proof.
intros M Ptr O P Narg E.
destruct(YdqP s t hp fp sp out M Ptr O E)as(count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> & Pair)|(-> & Branch)];destruct Frame as(_ & Alloc & Ord & _ & High).
- destruct(Yj5h entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair)as[Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold YaYS in *;rewrite Mem;exact Slice].
- destruct(YhO8 entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch)as[Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold YaYS in *;rewrite Mem;exact Slice].
Qed.
End QbFo.

Module QbMG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QbFo QaK0.
Theorem Yimz {F} (s t:state 64 F)hp fp sp p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
Yuy s t(w2n sp) /\ YaYS t out.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0 & u & It & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaMa _ _ _ _ entry v _(proj1 M)R2)as(args & block & ls & rt & val & z & Args & L & Run & Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaOc _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in * end.
destruct(YbUr _ _ body_entry v out(proj1 Mz)Tail)as[(Val & ->)|List].
- split;[exact High|intros q Eq;rewrite Val in Eq;discriminate].
- assert(Src:Ya body_entry(strlit "p")p /\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YjuA body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List)as(Kept & Slice).
split;[intros a Lo;change(memory v a=memory s a);rewrite Kept by exact Lo;apply High,Lo|exact Slice].
Qed.

Corollary Yimk {F} args pc ls rt(s t:state 64 F)hp fp sp out :
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
Yuy s t(w2n sp) /\ YaYS t out.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(Yimz _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- Ya _ ?key ?w => change(FLOOKUP(FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbMG.

Module Qbyw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaBQ QaFN.
Definition saved_slice(mem:word64->word_lab 64) (rec nib len:word64) :=
mem(rec+n2w 64)%w=Word nib /\ mem(rec+n2w 72)%w=Word len.
End Qbyw.

Module Qcpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Lemma YjPZ {F} (s t:state 64 F)root lo hi f fs guard :
Ya s YbF root -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
Yuy s t(w2n root+88).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(v & Val).
destruct(YDM _ _ _ _ Val)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Run)as(_ & _ & Other).
intros a Above;apply Other;intros ->;destruct Chain as(_ & _ & High & _);rewrite Yq in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;intros a Above;reflexivity.
Qed.

Lemma YhyH {F} (s t:state 64 F)root lo hi slot fs :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YalX,s)=(None,t) -> Yuy s t(w2n root+88).
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya3 _ _ _ _ Run)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false /\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya3 _ _ _ _ Test)as(v & Store & Assigns).
assert(TU:Ya u YbF root).
{ unfold u,Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybc u _ _(n2w 32)TU)as Addr;unfold increment,YbF in Addr.
destruct(YbE u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_ & W & Other).
pose proof(YcEP(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybi _ _ _ _ Store)as(L & G).
destruct(Ya3 _ _ _ _ Assigns)as(z & S & M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YMQ _ _ _ _ _ IV S)as ->.
destruct(YcU _ _ _ _ M)as(m & [= <-] & ->).
intros a Above;change(memory v a=memory s a);apply Other;intros ->;destruct Chain as(_ & _ & High & _);rewrite Yq in Above by lia;lia.
Qed.

Lemma Yjn4 {F} (s t:state 64 F)hp fp sp hi br root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w 15) ->
Ya s Yw6 br -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YalX,s)=(None,t) -> Yuy s t(w2n root+88).
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya3 _ _ _ _ E)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(Ybgz,start)=(None,t))in Test.
assert(Words:Ya start YbF root /\ Ya start Yw6 br /\ Ya start Yhp(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].

pose proof Chain as Live;destruct Chain as(_ & Low & Hi & Fields & prev & Link & Ch).
destruct(YeDQ start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test)as(_ & High).
intros a Above;apply High;lia.
Qed.
End Qcpu.

Module QbFp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Import Qcfn.
Import Qcpu Qbyw.
Lemma YhPr {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w slot) -> Ya s Yw6 br ->
Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YbDc,s)=(None,t) -> Yuy s t(w2n root+88).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya3 _ _ _ _ E)as(u & Child & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & Occ & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _(Ybcy s br slot Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as(L & G).
assert(High:Yuy s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
pose proof(YjPZ u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(Ycdo u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv & Gv & Cv).
assert(Keep:forall key w,Ya s key w -> Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
assert(End:Yuy v t(w2n root+88)).
{ destruct(N.ltb_spec slot 15)as[Small|Last].
- exact(YhyH v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor).
- assert(slot=15)by lia;subst slot;apply(Yjn4 v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply YP;[exact Occ|eapply YP;[exact Child|exact M]].
+ unfold YaL;rewrite Gv,G;exact P. }
intros a Above;rewrite End,Middle by exact Above;apply High;destruct Chain as(_ & Low & _);lia.
Qed.
Lemma YkLU {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(Yax4,s)=(None,t) -> Yuy s t(w2n root+88).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdH _ _ _ _ _ _ E)as(b & u & Loaded & B & ->).
rewrite(YPb _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdH _ _ _ _ _ _ B)as(i & v & Read & Updates & ->).
assert(T:Ya start YbF root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YPb start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbF root /\ Ya entry(strlit "i") (n2w slot) /\
Ya entry Yw6 br /\ Ya entry(strlit "result")rv /\ Ya entry Yhp(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as(T' & I & Br & R & Md).

exact(YhPr entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem Yfw8 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd YmS,s)=(None,t) -> Yuy s t(w2n root+88).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YbDb z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(YkLU z u hp fp sp hi br root rv slot fs(YP _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Yhp(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
intros a At;change(memory u a=memory s a);rewrite Resume by exact At;apply Above;destruct Chain as(_ & Low & _);lia.
Qed.
End QbFp.

Module Qbfx.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN QaFN Qa2F QaP Qa7.
Import QbFo QbMG QaK1 Qbyw.
Lemma YcpO {F} (s t:state 64 F)tag q top :
FLOOKUP(locals s)(strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
Ya s YbF top ->
evaluate(Ybs9,s)=(None,t) -> memory t q=Word top /\ forall a,a<>q -> memory t a=memory s a.
Proof.
intros D Top E.
destruct(Ya3 _ _ _ _ E)as(u & Link & Tail).
assert(Addr:eval s(Op Add[YaYt;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaYt eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbE s u _(Var Local YbF)q top Addr Top Link)as(_ & Stored & Other).
destruct(Ya3 _ _ _ _ Tail)as(v & AssignTop & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & Choose & Mode).
destruct(YcU _ _ _ _ AssignTop)as(p & _ & ->).
destruct(YcU _ _ _ _ Mode)as(m & _ & ->).
assert(Keep:memory z=memory u).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval _ _)as[[[w]| | ]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose;destruct(YcU _ _ _ _ Choose)as(v & _ & ->);reflexivity. }
cbn[set_var set_locals memory];rewrite Keep;split;[exact Stored|exact Other].
Qed.

Theorem YbXl {F} (s t:state 64 F)hp fp sp root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s Yhp(n2w 1) ->
witness_chain(memory s) (w2n sp)scratchEnd root fs -> branch_owners(memory s)root fs(w2n hp) ->
evaluate(snd YmS,s)=(None,t) ->
Yuy s t(w2n sp) /\
((Ya t Yhp(n2w 0) /\ Ya t YbF root) \/ exists q,Ya t YbF q /\ Ya t Yhp(n2w 2) /\ memory t q=Word root /\ w2n q+88<=w2n sp /\
(memory t(q+n2w 8)%w=Word(n2w 1) -> exists nib len,saved_slice(memory t)q nib len /\ 0<w2n len)).
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite(YaU7 s Mode)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YbFk _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next & Rise & Post).
destruct(Yimk _ _ _ _(dec_clock s)z hp fp sp val L M Ptr O Run)as[High Slice].
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbF root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
Yuy s(YcP s u(strlit "d")) (w2n sp) /\ (Ya(YcP s u(strlit "d"))Yhp(n2w 0) /\ Ya(YcP s u(strlit "d"))YbF root)).
{ intros child V;rewrite V in D;rewrite(YaTU entry u child D Tail).
split;[exact High|split];apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|discriminate|unfold Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top]. }
destruct Post as[(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]].
- destruct(Child(n2w 0)V);auto.
- destruct(Child child V);auto.
- rewrite V in D;pose proof(Ybju entry u q D Tail)as Install.
pose proof(YcpO entry u(ValWord(n2w 1))q root D T Install)as[Stored Keep].
assert(Lim:w2n sp<=scratchEnd)by(destruct O as(_ & _ & _ & _ & B & _);exact B).
destruct(Ybge entry u(ValWord(n2w 1))q root(w2n fp) (w2n sp)scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate)Fields Ch Install)
as(_ & Top' & Mode' & _).
split.
+ intros a Lo;change(memory u a=memory s a);rewrite Keep by(intro Eq;subst;lia);apply High,Lo.
+ right;exists q;split;[apply YcI;[discriminate|exact Top']|split;[apply YcI;[discriminate|exact Mode']|]].
split;[exact Stored|split;[exact Room|]].
assert(Away:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i B Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt sp);lia);lia. }
intros K;change(memory u(q+n2w 8)%w=Word(n2w 1))in K;rewrite Keep in K by(apply Away;lia).
destruct(Slice q V K)as(nib & len & Nib & Len & Pos).
exists nib,len;split;[|exact Pos];change(saved_slice(memory u)q nib len);unfold saved_slice;rewrite !Keep by(apply Away;lia);auto.
Qed.
End Qbfx.

Module QbMH.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN QaFN Qa2F QaP Qa7.
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Definition Ykb9(mem:word64->word_lab 64)root :=
mem(root+n2w 8)%w=Word(n2w 1) -> exists nib len,saved_slice mem root nib len /\ 0<w2n len.
Inductive sliced_stack(mem:word64->word_lab 64) : word64 -> Prop :=
| sliced_empty : sliced_stack mem(n2w 0)
| sliced_push root prev : root<>n2w 0 -> mem root=Word prev -> Ykb9 mem root ->
sliced_stack mem prev -> sliced_stack mem root.
End QbMH.

Module Qdh1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Lemma YjP1 {F} (s t:state 64 F)root lo hi f fs guard :
Ya s YbF root -> hi<=dimword 64 -> witness_chain(memory s)lo hi root(f::fs) ->
evaluate(If guard(panLang.Store(increment YbF(n2w 40))
(Op Add[panLang.Load One(increment YbF(n2w 40));panLang.Const(n2w 1)]))panLang.Skip,s)=(None,t) ->
memory t root=memory s root.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s guard)as[[[b]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(Yuk _ _ _ _ Run)as(v & Val).
destruct(YDM _ _ _ _ Val)as(x & y & _ & _ & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Top)Val Run)as(_ & _ & Other).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_ & _ & High & _);rewrite Yq in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Lemma YhyJ {F} (s t:state 64 F)root lo hi slot fs :
slot<15 -> Ya s YbF root -> Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YalX,s)=(None,t) -> memory t root=memory s root.
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya3 _ _ _ _ Run)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false /\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya3 _ _ _ _ Test)as(v & Store & Assigns).
assert(TU:Ya u YbF root).
{ unfold u,Ya,YbF;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybc u _ _(n2w 32)TU)as Addr;unfold increment,YbF in Addr.
destruct(YbE u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_ & W & Other).
pose proof(YcEP(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybi _ _ _ _ Store)as(L & G).
destruct(Ya3 _ _ _ _ Assigns)as(z & S & M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YMQ _ _ _ _ _ IV S)as ->.
destruct(YcU _ _ _ _ M)as(m & [= <-] & ->).
apply Other;intro Eq;apply(f_equal w2n)in Eq;destruct Chain as(_ & _ & High & _);rewrite Yq in Eq by lia;lia.
Qed.

Lemma Yjn6 {F} (s t:state 64 F)hp fp sp hi br root fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w 15) ->
Ya s Yw6 br -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame 15::fs) ->
evaluate(YalX,s)=(None,t) -> exists prev,memory s root=Word prev /\ Ya t YbF prev.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct(Ya3 _ _ _ _ E)as(u & Inc & Test).
destruct(YcU _ _ _ _ Inc)as(i & I & ->).
pose proof(Ybc s _ _(n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set(start:=set_var(strlit "i") (ValWord(n2w 16))s)in *.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya start(strlit "i") (n2w 16))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(15+1)with 16 in Test;fold start in Test;rewrite IU in Test.
change(evaluate(Ybgz,start)=(None,t))in Test.
assert(Words:Ya start YbF root /\ Ya start Yw6 br /\ Ya start Yhp(n2w 0)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as[T[B Md]].

pose proof Chain as Live;destruct Chain as(_ & Low & Hi & Fields & prev & Link & Ch).
destruct(YeDQ start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test)as(Prev & _).
exists prev;auto.
Qed.
End Qdh1.

Module QbMI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Import Qcfn.
Import Qcpu Qbyw.
Import Qdh1 QbMH QaHN QbFp.
Definition cursor_link {F} (s t:state 64 F)root slot :=
if slot <? 15 then Ya t YbF root /\ memory t root=memory s root
else exists prev,memory s root=Word prev /\ Ya t YbF prev.
Lemma YhPt {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "i") (n2w slot) -> Ya s Yw6 br ->
Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(YbDc,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert(Valid:slot<16)by exact(proj1(proj1(proj2(proj2(proj2 Chain))))).
destruct(Ya3 _ _ _ _ E)as(u & Child & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & Occ & Cursor).
destruct(YbE s u child_address(Var Local(strlit "result"))_ _(Ybcy s br slot Br Idx)Rv Child)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Child)as(L & G).
assert(High:Yuy s u(w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite Yq in Bound by(pose proof(w2n_lt sp);lia);lia. }
assert(Cu:witness_chain(memory u) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia;intros a[B _];apply High,B. }
assert(Tu:Ya u YbF root)by(unfold Ya;rewrite L;exact Top).
pose proof(YjP1 u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as Middle.
destruct(Ycdo u v root(w2n sp)hi _ fs _ Tu Cap Cu Occ)as(Lv & Gv & Cv).
assert(Keep:forall key w,Ya s key w -> Ya v key w)by(intros key w V;unfold Ya;rewrite Lv,L;exact V).
assert(Base:memory v root=memory s root)by(rewrite Middle;apply High;exact(proj1(proj2 Chain))).
unfold cursor_link;destruct(N.ltb_spec slot 15)as[Small|Last].
- split;[exact(proj1(Yd9d v t root(w2n sp)hi slot fs 0 Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor))|].
rewrite <-Base;exact(YhyJ v t root(w2n sp)hi slot fs Small(Keep _ _ Top) (Keep _ _ Idx)Cap Cv Cursor).
- assert(slot=15)by lia;subst slot.
destruct(Yjn6 v t hp fp sp hi br root fs ltac:(eapply YP;[exact Occ|eapply YP;[exact Child|exact M]])
ltac:(unfold YaL;rewrite Gv,G;exact P)O(Keep _ _ Top) (Keep _ _ Idx) (Keep _ _ Br) (Keep _ _ Md)Room Cap Cv Cursor)as(prev & Link & Top').
exists prev;rewrite <-Base;auto.
Qed.
Lemma YkLW {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(Yax4,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct(YdH _ _ _ _ _ _ E)as(b & u & Loaded & B & ->).
rewrite(YPb _ _ _ _ _ Top Payload Loaded)in B.
set(start:=set_var(strlit "br") (ValWord br)s)in B.
destruct(YdH _ _ _ _ _ _ B)as(i & v & Read & Updates & ->).
assert(T:Ya start YbF root)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof(proj2(proj2(proj1(proj2(proj2(proj2 Chain))))))as Cursor.
rewrite(YPb start root 32 _ _ T Cursor Read)in Updates.
set(entry:=set_var(strlit "i") (ValWord(n2w slot))start)in Updates.
assert(Words:Ya entry YbF root /\ Ya entry(strlit "i") (n2w slot) /\
Ya entry Yw6 br /\ Ya entry(strlit "result")rv /\ Ya entry Yhp(n2w 0)).
{ unfold entry,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as(T' & I & Br & R & Md).

pose proof(YhPt entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates)as End.
unfold cursor_link in *;destruct(slot <? 15).
- destruct End as[Top' Same];split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Top']]|exact Same].
- destruct End as(prev & Link & Top');exists prev;split;[exact Link|apply YcI;[discriminate|apply YcI;[discriminate|exact Top']]].

Qed.

Theorem Yfw9 {F} (s t:state 64 F)hp fp sp hi br root rv slot fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
memory s(root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(BranchFrame slot::fs) ->
evaluate(snd YmS,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact(proj1(proj2(proj1(proj2(proj2(proj2 Chain)))))). }
pose proof(YbDb z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(BranchFrame slot::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(YkLW z u hp fp sp hi br root rv slot fs(YP _ _ _ _ Update M)
Pz O Tz(Words(strlit "result")rv ltac:(discriminate)R) (Words Yhp(n2w 0)ltac:(discriminate)Md)
ltac:(rewrite Copy by lia;exact Br)Room Cap Cz Run)as Resume.
assert(Base:memory z root=memory s root)by(apply Above;exact(proj1(proj2 Chain))).
unfold cursor_link in *;destruct(slot <? 15).
- destruct Resume as[Top' Same];split;[apply YcI;[discriminate|exact Top']|change(memory u root=memory s root);rewrite Same;exact Base].
- destruct Resume as(prev & Link & Top');exists prev;split;[rewrite <-Base;exact Link|apply YcI;[discriminate|exact Top']].
Qed.
End QbMI.

Module QbRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QaY QaJ QaF QiC QalL QbN Qa7.
Import asm.
Import lemmas.
Local Opaque Yi evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qae QbcQ QaGp.
Import QaBv Q48 QbmE.

Import QaPI.
Import Qak Qfb QbMw QauV QbvE QbMx.
Import Qcfn.
Import Qcpu Qbyw.
Import QbMI QbMH QaHN.
Theorem YfWL {F} (s t:state 64 F)hp fp sp hi root rv fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
evaluate(snd YmS,s)=(None,t) ->
exists prev,memory s root=Word prev /\ Ya t YbF prev /\ Yuy s t(w2n sp).
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YcmE z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

destruct Chain as(_ & Low & Hi & _ & old & Link & Ch).
assert(Saved:memory z root=Word old)by(rewrite Above by exact Low;exact Link).
destruct(YcmG z u hp fp sp root old(YP _ _ _ _ Update M)Pz O Tz Saved Low Run)as(Tu & H).
exists old;split;[exact Link|split;[apply YcI;[discriminate|exact Tu]|]].
intros a At;change(memory u a=memory s a);rewrite H by exact At;apply Above,At.
Qed.
End QbRx.

Module QbRy.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QaK0 QaBQ Qfx Q8D QaC QaY QbN QaFN Qa2F QaP Qa7.
Import QbFo QbMG QaK1 Qbyw.
Import QbFp QaHN Qbfx.
Import QbMH QbMI QbRx.






 
Inductive witness_prefix {F} (start:state 64 F) : state 64 F -> Prop :=
| prefix_start : witness_prefix start start
| prefix_iteration s t v : witness_prefix start s -> eval s(fst YmS)=Some(ValWord v) ->
v<>n2w 0 -> clock s<>0 -> evaluate(snd YmS,dec_clock s)=(None,t) -> witness_prefix start t.










Import Qaix.
End QbRy.

Module QaUZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import QRB Qd3 Qdz QaKt Qiz QfX.
Import SourceSemantics.
Import alignment.
Import QA2 QbN.
Import Qbc QhD Qdr Qgk.
Import Parameters.
Import QaLC.
Definition YTx {F} (s t:state 64 F) (hp:word 64):=
forall a,w2n a+8<=w2n hp -> memory t a=memory s a.
Theorem Yh62 {F} (s t:state 64 F)hp fp sp p n val :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Yh guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
YTx s t hp.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn_compact_to_nibbles body]in E.
apply after_mpt_guard in E;[|exact(proj1 M)].
Ltac heap_decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct(returned_decl _ _ _ _ _ _ _ E)as(name & u & V & B & ->);clear E;rename B into E.
heap_decl E byte0 Byte;heap_decl E first_nibble First;heap_decl E leaf Leaf.
destruct(Yxb _ _ _ _ Leaf)as(flag & ->).
heap_decl E odd Odd;match type of E with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Words:Ya start(strlit "p")p /\ Ya start(strlit "n")n /\ Ya start(strlit "is_leaf")flag).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as(Ps & Ns & Fl).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & b & ls & rt & base & allocated & z & Size & L & Run & Init & ->).
cbn[extra.OPT_MMAP eval]in Size;rewrite Ns in Size;injection Size as <-.
assert(C:code start=Yi)by exact(proj1 M);rewrite C in L.
destruct(YAB(n2w 2*n)%w b ls rt(dec_clock start)allocated hp fp sp base C Ptr O L Run)as(-> & Room & Pt & Ot & Mem).
heap_decl Init k0 K0;injection K0 as <-.
match type of Init with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:Ya entry(strlit "out")hp /\ Ya entry(strlit "k") (n2w 0) /\
Ya entry(strlit "p")p /\ Ya entry(strlit "n")n /\ Ya entry(strlit "is_leaf")flag).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Keys as(D & K & Pe & Ne & Fe).
destruct(Ydl _ _ _ _ _(YeiZ _ _)Init)as(u & Write & Tail).
destruct(compact_first_byte _ _ entry u hp D K Write)as(k & Max & Ku & Loc & G & High).
assert(Kept:forall key w,key<>strlit "k" -> Ya entry key w -> Ya u key w)
by(intros key w Dif V;unfold Ya;rewrite Loc by exact Dif;exact V).
pose proof(Kept(strlit "p")p ltac:(discriminate)Pe)as Pu.
pose proof(Kept(strlit "n")n ltac:(discriminate)Ne)as Nu.
pose proof(Kept(strlit "out")hp ltac:(discriminate)D)as Du.
pose proof(Kept(strlit "is_leaf")flag ltac:(discriminate)Fe)as Fu.
destruct(Yp5 _ _ _ u _ _ Tail)as(vs & pc & ls2 & sh & result0 & done0 & Args & Look & Convert & Ret).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as <-.
repeat rewrite(proj1 WORD_ADD_0)in Look.
assert(Mu:mapped u)by(eapply YP;[exact Write|exact(YP _ _ _ _ Run M)]).
rewrite(proj1 Mu)in Look.
pose proof(YeiX(ValWord(p+n2w 1)%w)n(ValWord(hp+n2w k)%w)pc ls2 sh(dec_clock u)done0 result0 Mu Look Convert)as(NZ & Fits & Width).
rewrite Width in Room.
assert(Sub:w2n(n-n2w 1)%w=w2n n-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);reflexivity).
assert(Plus:w2n(hp+n2w k)%w=w2n hp+k)by(apply Yq;pose proof(w2n_lt(Yaa hp(n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct(YerX _ _ _ _ _ _(dec_clock u)done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof(w2n_lt(Yaa hp(n2w 2*n)%w));clear -NZ Room H Max;lia)Convert)as(Gt & Mt).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP set_locals locals]in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn[option.OPTION_BIND]in Ret;repeat rewrite(proj1 WORD_ADD_0)in Ret.
match type of Ret with context[if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
intros a Before;change(memory done0 a=memory s a).
rewrite Mt by(left;rewrite Plus;lia).
change(memory u a=memory s a);rewrite High by(left;exact Before).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.

Corollary YfFT {F} p n pc ls sh(s t:state 64 F)hp fp sp val :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
lookup_code Yi(strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> YTx s t hp.
Proof.
assert(D:FLOOKUP Yi(strlit "compact_to_nibbles")=
Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_compact_to_nibbles,Comb[One;One;One])))
by(vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply Yh62 in E;[exact E|exact M|exact P|exact O| |];
match goal with |- Ya _ ?key ?word => change(FLOOKUP(FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord word))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaUZ.

Module QcBB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import Qgk Qae Q48.
Import Parameters.
Import QhD QpH.
Import QaEQ Qdr QaEo QhP Qa7 QaBv QiC.
Import QaMb Qbho QaUZ Qak QaLC QZ QaJ QaF.
Lemma Yg2O {F} key(s t:state 64 F)hp fp sp out(property:state 64 F->word 64->Prop) :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
(forall(z u:state 64 F)q,let entry:=set_var key(ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p key,entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ property u q /\ (forall a,YwE q 88 a -> memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
YTx s t hp.
Proof.
intros C Ptr Ord Ready E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & b & ls & rt & v & z & u & [= <-] & L & Run & Tail & ->).
rewrite C in L;destruct(Yf48 _ _ _(dec_clock s)z v C L Run)as(sp0 & fp0 & q & S & Fp & Floor & Room & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite(proj2(proj2 Ptr))in S;injection S as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0))in Fp;rewrite(proj1(proj2 Ptr))in Fp;injection Fp as <-.
destruct Ord as(_ & Hp & Fmin & Order & _);specialize(Room Order).
destruct(Ready z u q ltac:(pose proof(w2n_lt sp);lia)Tail)as(Val & Field & Other).
intros a Before;change(memory u a=memory s a);rewrite Other by(left;lia);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem Yjrz {F} (s t:state 64 F)hp fp sp path len flag p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(YaO3,s)=(Some(panSem.Return out),t) ->
YTx s t hp.
Proof.
intros M Ptr O Cn P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & vi0 & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YaRj _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag & vp & vn & total & ->).
assert(Fr:QsL.framed s(set_locals ls(dec_clock s))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXO _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & block & ls2 & rt2 & val & allocated & final & Values & Look & Call & Finish & ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YfZX _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call)as Fresh end.
destruct(YaBj _ _ _ _ _ _ _ Pz Oz Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & Ceil & G & Other).
match type of Finish with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:Ya entry(strlit "lf")hp /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Lf & Pe & Ne).
destruct(YcM _ _ _ _ _ _ Finish)as(a & W1 & Next).
destruct(YcM _ _ _ _ _ _ Next)as(b & W2 & Ret).
destruct(Ybi _ _ _ _ W1)as(L1 & G1).
destruct(Ybi _ _ _ _ W2)as(L2 & G2).
assert(La:Ya a(strlit "lf")hp)by(unfold Ya;rewrite L1;exact Lf).
assert(Na:Ya a(strlit "n")n)by(unfold Ya;rewrite L1;exact Ne).
destruct(YbE _ _ _(Var Local(strlit "p"))_ _(Ybc entry _ _(n2w 8)Lf)Pe W1)as(_ & _ & First).
destruct(YbE _ _ _(Var Local(strlit "n"))_ _(Ybc a _ _(n2w 16)La)Na W2)as(_ & _ & Second).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval extra.OPT_MMAP]in Ret;rewrite L2,L1,Lf in Ret.
cbn[option.OPTION_BIND]in Ret;match type of Ret with context[if ?cond then _ else _] => destruct cond end;[injection Ret as <- <-|discriminate Ret].
intros a0 Before;change(memory b a0=memory s a0).
rewrite Second,First;try(intros ->;rewrite Yq in Before by(pose proof(w2n_lt(Yaa hp(n2w 64)));lia);lia).
change(memory allocated a0=memory s a0);rewrite Other by(left;lia);apply(proj2(proj2 Low));destruct O as(_ & Hp & Fp & _);lia.
Qed.
End QcBB.

Module Qb73.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import Q0L Quu Qf2 QpH QaDd QaP Qfb QaY Qg1.
Import asm.
Import lemmas.
Import Qgk Qae Q48.
Import Parameters.
Import QhD QpH.
Import QaEQ Qdr QaEo QhP Qa7 QaBv QiC.
Import QaFw Qaon QaMb Qbho Qb1w.
Import QaUZ QcBB.
Lemma Yeey {F} (s t:state 64 F)hp fp sp br arr p n out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
w2n br+176<=w2n hp -> Ya s(strlit "br")br -> Ya s(strlit "arr")arr ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
YTx s t hp.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ memory u(q+n2w 8)%w=Word(n2w 2) /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q /\ Ya entry(strlit "br")br /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as(Q & Br & Arr & Src & Len).
destruct(Yb1h entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val & _ & Fields & High).
split;[exact Val|split;[exact(proj1(proj2 Fields))|exact High]]. }
exact(Yg2O(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 8)%w=Word(n2w 2))C Ptr O Ready E).
Qed.

Theorem Yeeu {F} (s t:state 64 F)hp fp sp arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
YTx s t hp.
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(Yaqk input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaBj input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_ & _ & Low & Order & _);lia).
destruct Fresh as(-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Fields:Ya entry(strlit "br")hp /\ Ya entry(strlit "arr")arr /\ Ya entry(strlit "p")p /\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as(B & Arr & Src & Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
pose proof(Yeey entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame)as Keep.
intros a Before;change(memory u a=memory s a);rewrite Keep by lia;apply Other;left;lia.
Qed.

Lemma YcPZ {F} (s t:state 64 F)hp fp sp arr p n np nl flag out :
code s=Yi -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(Ybrs,s)=(Some(panSem.Return out),t) -> YTx s t hp.
Proof.
intros C Ptr O A P Narg Cn E.
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in
w2n q+88<=dimword 64 -> evaluate(Y3p(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\ True /\ (forall a,YwE q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:Yb8m entry u q out ExtensionFrame).
{ apply(Yb1l entry u q arr p n np nl flag out);try assumption;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as(Val & _ & _ & High);auto. }
exact(Yg2O _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E).
Qed.
End Qb73.

Module QbMJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaMb Qbho QaUZ QcBB Qb73 QhD.
Theorem YePN {F} (s t:state 64 F)hp fp sp arr p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "arr")arr -> Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ YaL entry hp' fp sp /\ YbK hp' fp sp /\ w2n hp<=w2n hp' /\
YTx s entry hp /\ Ya entry(strlit "arr")arr /\
Ya entry(strlit "p")p /\ Ya entry(strlit "n")n /\
FLOOKUP(locals entry) (strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(Yci1,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
pose proof(YaRj _ _ _ _(set_locals ls(dec_clock s))_ _ L(proj1 M)Run)as(tag & key & size & total & ->).
assert(Fr:framed s(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YXO _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact(proj1 Mz)].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn[set_var set_locals code]in Look;rewrite(proj1 Mz)in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(YfFT _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as Old;destruct(compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call)as(len & flag & -> & Fit & Room & Pt & Ot & High2)end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(Yaa hp(n2w 2*size)%w),hp,len,flag.
split;[exact(YP _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change(memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as(_ & H & Fp & _);lia.
- repeat split;try reflexivity;try exact Finish;
unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.

Theorem Yj5i {F} (s t:state 64 F)hp fp sp arr p n out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->YTx s t hp.
Proof.
intros M P O A N Size E.
destruct(YePN s t hp fp sp arr p n out M P O A N Size E)
as(u & final & next & path & len & flag & Mu & Pu & Ou & Rise & Old & Au & Src & Sz & Cn & G & Mem & Finish).
assert(After:YTx u final next ->YTx s t hp)
by(intros End a Fit;rewrite Mem,End by lia;apply Old,Fit).
destruct(Yb5R u final out Finish)as[Leaf|Ext];apply After.
- exact(Yjrz u final next fp sp path len flag p n out Mu Pu Ou Cn Src Sz Leaf).
- exact(YcPZ u final next fp sp arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Au Src Sz Cn Ext).
Qed.
Theorem YjuB {F} (s t:state 64 F)hp fp sp p n out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->YTx s t hp.
Proof.
intros M Ptr O P Narg E.
destruct(YdqP s t hp fp sp out M Ptr O E)as(count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> & Pair)|(-> & Branch)];destruct Frame as(Room & Alloc & Ord & Low & High).
- change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
pose proof(Yj5i entry final(Yaa hp(n2w 32))fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair)as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
- change(w2n hp+272<=w2n(Yaa hp(n2w 272)))in Room.
pose proof(Yeeu entry final(Yaa hp(n2w 272))fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch)as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
Qed.
End QbMJ.

Module QbqD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw QaBv.
Import QbFo QaK0 QaUZ QbMJ.
Theorem YcNF {F} (s t:state 64 F)hp fp sp p n out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s(strlit "p")p -> Ya s(strlit "n")n ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
YTx s t hp.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0 & u & It & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YaMa _ _ _ _ entry v _(proj1 M)R2)as(args & block & ls & rt & val & z & Args & L & Run & Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaOc _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in * end.
destruct(YbUr _ _ body_entry v out(proj1 Mz)Tail)as[(Val & ->)|List].
- intros a Fit;apply(proj2(proj2 Low));destruct O as(_ & Hp & Fp & _);lia.
- assert(Src:Ya body_entry(strlit "p")p /\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(YjuB body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List)as Keep.
intros a Fit;change(memory v a=memory s a);rewrite Keep by exact Fit;apply(proj2(proj2 Low));destruct O as(_ & Hp & Fp & _);lia.
Qed.

Corollary Yimj {F} args pc ls rt(s t:state 64 F)hp fp sp out :
lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
YTx s t hp.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(YcNF _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- Ya _ ?key ?w => change(FLOOKUP(FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import QaK1 Qbfx Qfx Q8D QaHN QaC QaBQ.
Theorem Yklf {F} (s t:state 64 F)hp fp sp root fs :
YEq s hp fp sp root fs 1 ->evaluate(snd YmS,s)=(None,t) ->YTx s t hp.
Proof.
intros(M & Ptr & O & Top & Mode & Chain & Owners & _)E;rewrite(YaU7 s Mode)in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite(proj1 M)in L.
destruct(YbFk _ _ _ _(dec_clock s)z hp fp sp root fs val L M Ptr O Chain Owners Run)as(next & Rise & Post).
pose proof(Yimj _ _ _ _(dec_clock s)z hp fp sp val L M Ptr O Run)as Keep.
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry) (strlit "d")=Some val)by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(T:Ya entry YbF root)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
destruct Post as[(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]];rewrite V in D.
- rewrite(YaTU entry u(n2w 0)D Tail);exact Keep.
- rewrite(YaTU entry u child D Tail);exact Keep.
- pose proof(Ybju entry u q D Tail)as Install.
destruct(YcpO entry u(ValWord(n2w 1))q root D T Install)as(_ & Other).
intros a Fit;change(memory u a=memory s a);rewrite Other;[apply Keep,Fit|intros ->;destruct O as(_ & Hp & Fp & _);lia].
Qed.
End QbqD.

Module QbqE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import QpH.
Import Parameters.
Import QaUZ QaDd.
Definition YkLk(v:panSem.v 64) (hp:word 64) := forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->ptr=n2w 0 \/ ptr=hp.
Theorem Ycze {F} (s t:state 64 F)hp fp sp out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
YTx s t hp /\ YkLk out hp.
Proof.
intros M Ptr O E;assert(Fp:w2n hp<=w2n fp)by(destruct O as(_ & A & B & _);lia);unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it & u & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(YaMa _ _ _ _ start y out(proj1 M)B)as(args & pc & ls & rt & v & z & _ & L & Run & Rest).
set(input:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YXO _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaRj _ _ _ _ input z v L(proj1 M)Run)as(tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in * end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y12 in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y4j _ _ _ _ _ _ _ Inline)as(w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
destruct Post as(_ & _ & _ & Low & _);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;discriminate]. }
apply Y12 in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y4j _ _ _ _ _ _ _ Empty)as(w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as(_ & _ & _ & Low & _);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;injection H as <-;auto]. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof(Ya3v _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in * end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y12 in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y4j _ _ _ _ _ _ _ Hit)as(w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as <-.
destruct PostDB as(_ & _ & _ & Low & _);split;[intros addr Fit;apply(proj2(proj2 Low));lia|intros ptr Eq;discriminate]. }
destruct(Ya8 _ _ _ _ _ _ _ _ Miss)as(argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as(Map & _ & P & Low & High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YdyD hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
destruct(YaBj _ _ _ _ _ _ _ P O Fresh)as[NewP NewO].
destruct Fresh as(-> & Room & Limit & _ & Outside).
destruct(Y4j _ _ _ _ _ _ _ Ret)as(w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
split;[|intros ptr Eq;injection Eq as <-;auto].
intros addr Fit;change(memory alloc addr=memory s addr);rewrite Outside by(left;lia);apply(proj2(proj2 Low));lia.
Qed.

Import QaFN QaHN Qa2F.
Theorem YgUq {F} (s t:state 64 F)hp fp sp root f fs :
YEq s hp fp sp root(f::fs)2 ->evaluate(snd YmS,s)=(None,t) ->
YTx s t hp /\ (Ya t Yhp(n2w 0) -> exists child,
Ya t(strlit "result")child /\ (child=n2w 0 \/ child=hp)).
Proof.
intros(M & Ptr & O & T & Mode & Chain & _ & _)E.
rewrite(YbYs s Mode)in E.
destruct(YdH _ _ _ _ _ _ E)as(arr & u & Read & Body & ->).
set(start:=set_var(strlit "arr")arr s)in Body.
destruct(Yhj _ _ _ _ _ _ _ Body)as(args & pc & ls & rt & v & done0 & z & _ & L & Run & Tail & ->).
assert(D:FLOOKUP Yi(strlit "_resolve_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "_resolve_step")args=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set(input:=entry)in * end.
destruct(Ycze input done0 hp fp sp v M Ptr O Run)as(Low & Fresh).
destruct(Yb9a input done0 hp fp sp v M Ptr O Run)as(hp' & Mono & O' & P & High & Output).
set(after:=set_var(strlit "r")v(set_locals(locals start)done0))in Tail.
change(evaluate(YbjT,after)=(None,z))in Tail.
assert(Top:Ya after YbF root).
{ unfold after,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert(Saved:FLOOKUP(locals after) (strlit "r")=Some v).
{ unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }

assert(Post:YTx s z hp).
{ intros a Fit;rewrite(Yc52 after z root v hp' Top Saved Output Tail a);[apply Low,Fit|].
intros ->;destruct Chain as(_ & Lo & Upper & _);destruct O as(_ & H & Lw & Order & _).
rewrite Yq in Fit by(assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate);lia);lia. }
split;[exact Post|];intros Returned;destruct Output as[(child & V & Bound)|(data & size & hash & V)];rewrite V in Saved.
- destruct(YbOm false after z root child(n2w 0) (n2w 0) (w2n sp)scratchEnd f fs 0
Top Saved ltac:(vm_compute;discriminate)ltac:(eapply(YIZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];exact(High a B)|exact Chain])Tail)
as(_ & _ & Res & _);exists child;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Res]]|exact(Fresh child V)].
- destruct(YfOA after z root data size hash(w2n sp)scratchEnd f fs Top Saved ltac:(vm_compute;discriminate)
ltac:(eapply(YIZ _(memory s)_(w2n sp));[lia|vm_compute;discriminate|intros a[B _];exact(High a B)|exact Chain])Tail)as(_ & Md & _).
assert(Bad:Ya(YcP s(YcP start z(strlit "r")) (strlit "arr"))Yhp(n2w 1))by(apply YcI;[discriminate|apply YcI;[discriminate|exact Md]]).
unfold Ya in Returned;rewrite Bad in Returned;discriminate.
Qed.
End QbqE.

Module QaXz.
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
Import Qa7 QpH Q48 QaEo Qbho QaFw Qaw QhP Qae QaEQ QT.
Import Qb1w QaX Qat QaJ Qak.
Import Ast.
Definition YcmF nib len child:YavD:=
[(0,n2w 2);(8,n2w 0);(16,n2w 0);(24,n2w 0);(32,nib);(40,len);(48,child)].
Lemma YfWN {F} (s:state 64 F)q nib len child:
Ya s(strlit "nd")q ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->
Ya s(strlit "child")child ->
store_trace s q(ValWord q) (YcmF nib len child) (Yan4 guestFn_node_new_ext).
Proof.
unfold Ya;intros Nd Nib Len Child;cbv[Yan4 Yh guestFn_node_new_ext body YcmF store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Local Opaque evaluate Yi.
Theorem YeK0 {F} (s t:state 64 F)nib len child out:
code s=Yi ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->Ya s(strlit "child")child ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q /\ memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 32)%w=panSem.Word nib /\
memory t(q+n2w 40)%w=panSem.Word len /\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & ptr & u & v & [= <-] & L & Init & Fields & ->).
unfold lookup_code in L;rewrite Code,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st)in Init end.
destruct(YdK callee u(n2w 56)ptr Code ltac:(unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity)Init)as(q & _ & _ & _ & -> & _).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u))in Fields.
assert(T:store_trace entry q(ValWord q) (YcmF nib len child) (Yan4 guestFn_node_new_ext)).
{ apply YfWN;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(Yah4 _ _ _ _ _ _ _ _ eq_refl T Fields)as(Val & _ & Mem).
exists q;split;[exact Val|];cbn[YcP set_locals memory].
assert(Fit:List.Forall(fun x:N*word 64=>fst x<dimword 64) (YcmF nib len child))by repeat constructor.
repeat split.
all: rewrite(Mem _),YSp;[reflexivity|reflexivity|exact Fit].
Qed.
End QaXz.

Module QbRz.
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
Import Qa7 QpH Q48 QaEo Qbho QaFw Qaw QhP Qae QaEQ QT.
Import Qb1w QaX Qat QaJ Qak.
Import Ast.
Import QaXz Qfx QbcQ QiC Q1f QbmE Q8D QZ QaJ QaY Qag Qcv QiZ QawX.
Import alist.
Import list.
Local Opaque Yi evaluate.
Import QQ QaF QbN QaUZ QbFp QaGp QaPI.
Lemma YfX4 {F} key(s t:state 64 F)q rec:
Ya s key q ->Ya s YbF rec ->evaluate(YbeL key,s)=(None,t) ->
forall a,a<>(q+n2w 8)%w -> a<>(q+n2w 16)%w -> memory t a=memory s a.
Proof.
intros Q R E;destruct(Ya3 _ _ _ _ E)as(u & A & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & B & Pop).
destruct(Ybc3 key 8 48 s u q rec Q R A)as(Lu & _ & _ & M1).
assert(Qu:Ya u key q)by(unfold Ya;rewrite Lu;exact Q).
assert(Ru:Ya u YbF rec)by(unfold Ya;rewrite Lu;exact R).
destruct(Ybc3 key 16 56 u v q rec Qu Ru B)as(_ & _ & _ & M2).
destruct(Ya3 _ _ _ _ Pop)as(z & First & Last).
assert(Keep: memory t=memory v).
{ unfold YbxT in First;rewrite evaluate_eqn in First,Last;cbn[evaluate_body]in First,Last.
destruct(eval _ _)in First;[|discriminate];destruct(is_valid_value _ _ _ _)in First;[injection First as <-|discriminate].
destruct(eval _ _)in Last;[|discriminate];destruct(is_valid_value _ _ _ _)in Last;[injection Last as <-|discriminate];reflexivity. }
intros a D8 D16;rewrite Keep,M2,M1 by assumption;reflexivity.
Qed.
Lemma Yf5Z {F} (s t:state 64 F)rv :
Ya s(strlit "result")rv ->
evaluate(Ycej,s)=(None,t) ->
forall a,a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros R E;cbv[Ycej YaKi YmS snd Yh guestFn__decode_witness_node_body body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| | ]|]eqn:G end;try discriminate E.
destruct(negb _).
- cbn[eval extra.OPT_MMAP]in G;destruct(FLOOKUP(locals s) (strlit "hash"))as[[[h]| | ]|]eqn:H;try discriminate G.
destruct(YbE s t(increment(strlit "result") (n2w 24)) (Var Local(strlit "hash"))_ h(Ybc s _ rv(n2w 24)R)H E)as(_ & _ & Other).
exact Other.
- rewrite evaluate_eqn in E;injection E as <-;intros;reflexivity.
Qed.

Lemma YkL3 {F} (s t:state 64 F)hp fp sp root :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root ->
evaluate(YaZi,s)=(None,t) ->
YTx s t hp.
Proof.
intros M Ptr O Top E.
destruct(Ya3 _ _ _ _ E)as(u & Guard & Rest).
pose proof(YMq _ _ s u(proj1 M)Guard)as ->.
destruct(YdH _ _ _ _ _ _ Rest)as(ck & z & Read & B & ->).
set(start:=set_var(strlit "ck")ck s)in B.
destruct(Ya3 _ _ _ _ B)as(v & Guard2 & Build).
pose proof(YMq _ _ start v(proj1 M)Guard2)as ->.
destruct(Yhj _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert(C:code start=Yi)by exact(proj1 M);change(lookup_code(code start) (strlit "node_new_ext")args=Some(pc,(ls,rt)))in L;rewrite C in L.
pose proof(YduH _ _ _ _(dec_clock start)alloc hp fp sp value L C Ptr O Run)as Fresh.
destruct(YaBj _ _ _ _ _ _ _ Ptr O Fresh)as(NewPtr & NewOrder).

destruct Fresh as(-> & Room & Ceiling & _ & Outside).
set(entry:=set_var(strlit "ex") (ValWord hp) (set_locals(locals start)alloc))in Tail.
assert(Keys:Ya entry(strlit "ex")hp /\ Ya entry YbF root).
{ unfold Ya,entry,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
intros a Before;change(memory y a=memory s a).
rewrite(YfX4(strlit "ex")entry y hp root(proj1 Keys)(proj2 Keys)Tail a);
try(intros ->;rewrite Yq in Before by(pose proof(w2n_lt(Yaa hp(n2w 56)));lia);lia).
change(memory alloc a=memory s a);apply Outside;left;lia.
Qed.


Import Q51 QaGp.
Theorem YiHF {F} (s t:state 64 F)hp fp sp hi root rv fs :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
Ya s YbF root -> Ya s(strlit "result")rv -> Ya s Yhp(n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain(memory s) (w2n sp)hi root(ExtensionFrame::fs) ->
evaluate(snd YmS,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite(Yavr s root Md Top(proj1 Chain))in E.
destruct(YdH _ _ _ _ _ _ E)as(hash & u & Read & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(z & Update & Dispatch).
assert(Local:forall key w,key<>strlit "hash" -> Ya s key w -> Ya start key w).
{ intros key w D V;unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(YaVS start z rv sp(Local(strlit "result")rv ltac:(discriminate)R)Safe Update)as(G & L & Above).
assert(Copy:forall i,i<88 -> memory z(root+n2w i)%w=memory s(root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as(_ & Low & High & _);rewrite Yq by lia;lia. }
assert(Words:forall key w,key<>strlit "hash" -> Ya s key w -> Ya z key w)
by(intros key w D V;unfold Ya;rewrite L;apply Local;assumption).
assert(Tz:Ya z YbF root)by(apply Words;[discriminate|exact Top]).
assert(K:memory z(root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact(proj1(proj2(proj2(proj2 Chain)))). }
pose proof(YcmE z u root _ _ Tz K Dispatch)as Run.
assert(Cz:witness_chain(memory z) (w2n sp)hi root(ExtensionFrame::fs)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Low _];exact(Above a Low). }
assert(Pz:YaL z hp fp sp)by(unfold YaL;rewrite G;exact Ptr).

pose proof(YkL3 z u hp fp sp root(YP _ _ _ _ Update M)Pz O Tz Run)as Kept.
pose proof(Yf5Z start z rv(Local(strlit "result")rv ltac:(discriminate)R)Update)as Hash.
intros a Fit Away;change(memory u a=memory s a);rewrite Kept by exact Fit;apply Hash,Away.
Qed.
End QbRz.
