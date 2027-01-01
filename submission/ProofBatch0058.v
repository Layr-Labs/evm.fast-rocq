From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0005 ProofBatch0007 ProofBatch0010 ProofBatch0026 ProofBatch0034 ProofBatch0035 ProofBatch0025 ProofBatch0021 ProofBatch0012 ProofBatch0024 ProofBatch0013 ProofBatch0023 ProofBatch0014 ProofBatch0019 ProofBatch0018 ProofBatch0022 ProofBatch0036 ProofBatch0028 ProofBatch0040 ProofBatch0009 ProofBatch0054 ProofBatch0055 ProofBatch0047 ProofBatch0053 ProofBatch0039 ProofBatch0029 ProofBatch0056 ProofBatch0045 ProofBatch0057 ProofBatch0037 ProofBatch0011 ProofBatch0043 ProofBatch0038 ProofBatch0046 ProofBatch0041 ProofBatch0008 ProofBatch0032 ProofBatch0049 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0052 ProofBatch0020 ProofBatch0044 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
Module Qadj.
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
Import Qc8 QtL Qcu QF7 QjO Qtb Quj QbI QcI QJ QaA Qcs.
Lemma YdCi {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof.
intros At E;destruct(YbMT _ _ _ _ _ _ _ E)as(x&u&X&B&End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YdCj {F} (s t:state 64 F)child rec parent previous kind msg ret:code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->Yju s rec parent previous kind msg -> (forall en:state 64 F,reached finish_body s YcH en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->YfJ YcH en(rec+n2w 8)%w) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent&Prev&Kind&Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YdCi _ _ _ _ _ _ _ _ _ Path E)as(r&z&R&Step&Body&M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as<-.
destruct(YdCi _ _ _ _ _ _ _ _ _ Path Body)as(c&z' &C&Step&Body' &M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site:=let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YdCi _ _ _ _ _ _ _ _ _ site E)as(val&z&V&Step&T&Mem);clear site;rename Step into site;lazymatch type of V with eval ?st _=Some _=>let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec i _ val H cell V)as Eq;subst val;clear H V end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YdCi _ _ _ _ _ _ _ _ _ Path Body')as(refund&rz&ReadRefund&Step&RefundBody&RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yl s rec 64=panSem.Word flag ->refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>apply(YGJ st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in let Mem:=fresh "mem" in destruct(YdCi _ _ _ _ _ _ _ _ _ Path Body')as(val&z&_&Step&T&Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec/\ Ya entry(strlit "child")child/\ Ya entry(strlit "kind")kind/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "parent")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re&Ch&K&M&P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) =_=>change q with YcH in Body';destruct(YdO YcH rest entry _ _(YbMk _ creation_prefix_returns)Body')as(mid&Pre&After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Yl4(strlit "rec")YcH eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Yl4(strlit "parent")YcH eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yl mid rec 8=panSem.Word previous).
{ unfold Yl;rewrite(Yh0 YcH entry(rec+n2w 8)%w Code(ParentSlot entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (YcH,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YaXQ _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in*.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.
lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YGJ pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>destruct(Yb6j st last _(eq_trans Cm Code)Body')as(Gev&Gcur);assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qadj.
Module QsM.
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
Import QPP QG QQh Qow Quj QbX Qap Qak QCu.
Import list.
Import QtL Qkz QVW QF7 Qadj.
Import FrameIterationWork Qa3 QaA Qab Qam Qcs Qdz Qlx QeG Qgl QJ QN QG Qao Qay QT.
Definition YdCk {F} root(start z t:state 64 F)exn:=exists h last,reached root start Yyh h/\Yj h=Yj z/\FLOOKUP(locals h)(strlit "err2")=Some exn/\ evaluate(Yyh,h)=(None,last) /\Yj t=Yj last.
Lemma YdCl {F} root(start s t:state 64 F):code s=Yi ->reached root start YI4 s ->evaluate(YI4,s)=(None,t) ->exists en,reached root start finish_body en/\Yj en=Yj s/\ ((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yj t=Yj z) \/ (exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YdCk root start z t exn)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YI4 evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yal _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[reflexivity|]].
destruct(evaluate(finish_body,en))as[[res|]u]eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|injection E as<-];left;exists v,u;auto.
- destruct(bool_decide _)eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr"))as[sh|]eqn:Sh in E;[|discriminate E].
destruct(_&&_)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u))in*;exists h,t.
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Lemma YdCm {F} (s t:state 64 F):code s=Yi ->eval s(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) ->evaluate(Qdz.epilogue_call,s)=(None,t) ->Yj t=Yj s.
Proof.
intros C Clean Run;destruct(YbP _ _ _ _ _ Run I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Yaz YA(Yh guestFn_frame_epilogue)st)as(j&W);exact(proj1(Yapg st z rv j Clean Body W))end.
Qed.
End QsM.
Module Qadk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN Qiv Qdg QaEv Qgk.
Open Scope N_scope.
Definition YdCn:=match Yle with Seq _ q=>q|_=>panLang.Skip end.
Definition Yzq:=match YdCn with Seq _ q=>q|_=>panLang.Skip end.
Definition journal_call:prog 64:=Call(Some(None,None))(strlit "state_restore")[Var Local(strlit "prep_snapshot")].
Example cleanup_order:Yle=Seq Ybqc YdCn/\YdCn=Seq journal_call Yzq.
Proof. split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma YdCo {F}(s t:state 64 F)ret:evaluate(Yle,s)=(Some(panSem.Return ret),t) ->reached Yle s YdCn s/\evaluate(YdCn,s)=(Some(panSem.Return ret),t).
Proof.
intros Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybqc,s))as[[r|]mid]eqn:Gate.
{ injection Run as -> ->;exfalso;exact(@YPp F(fun _=>false)(fun _=>False)ltac:(intros e Bad;discriminate Bad)Ybqc eq_refl s t ret Gate). }
assert(Mid:mid=s).
{ pose proof Gate as G;change(evaluate(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))Ybqb panLang.Skip,s)=(None,mid))in G.
rewrite evaluate_eqn in G;cbn[evaluate_body]in G;destruct(eval s _)as[[[w]| |]|]in G;try discriminate G.
destruct(negb _)in G;[|rewrite(evaluate_eqn panLang.Skip)in G;now injection G].
match type of G with evaluate(?p,?u)=_=>let body:=eval hnf in p in change(evaluate(body,u)=(None,mid))in G end.
do 4(lazymatch type of G with evaluate(Seq ?first ?tail,?st)=_=>rewrite(evaluate_eqn(Seq first tail)st)in G;cbn[evaluate_body]in G;rewrite fix_clock_evaluate in G;destruct(evaluate(first,st))as[[?|]?]in G;[discriminate G|]end).
rewrite(evaluate_eqn(Raise _ _))in G;cbn[evaluate_body]in G.
destruct(FLOOKUP _ _)in G;try discriminate G;destruct(eval _ _)in G;try discriminate G;destruct(_&&_)%bool in G;discriminate G. }
subst mid;split;[rewrite(proj1 cleanup_order);eapply reached_child;[apply reached_root|apply seq_right_run;exact Gate]|exact Run].
Qed.
End Qadk.
Module Qadl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Parameters.
Import QG QT QN QJ Qaf QbW QaEv QaYl Qadk Qdg QaH QQ QaI Qai Qak QbX QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YdCp {F}(h t:state 64 F)ret:evaluate(Yle,h)=(Some(panSem.Return ret),t) ->exists err,Ya h(strlit "perr")err.
Proof.
intro Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Ybqc)in Run.
change Ybqc with(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))Ybqb panLang.Skip)in Run.
cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals h)(strlit "perr"))as[[[w]| |]|]eqn:P;[exists w;exact P|..].
all:discriminate Run.
Qed.
Theorem YdCq {F}(start h:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->exists msg bank,Ya h(strlit "msg")msg/\w2n msg+176<=scratchStart/\Ya h(strlit "prep_reservoir")bank.
Proof.
intros M Base Prior Saved At Time;pose proof(proj1 M)as C.
destruct checked_child_restore_parents as(_&_&_&H0&H1&H2&H3&H4&_).
destruct(YkM _ _ _ _ _ H0 C At eq_refl)as(u&P0&E0).
destruct(YkM _ _ _ _ _ H1 C P0 eq_refl)as(v&P1&E1).
destruct(YkM _ _ _ _ _ H2 C P1 eq_refl)as(z&P2&E2).
destruct(YkM _ _ _ _ _ H3 C P2 eq_refl)as(y&P3&E3).
destruct(YkM _ _ _ _ _ H4 C P3 eq_refl)as(x&P4&E4).
pose proof(YBG _ _ _ _ E0);pose proof(YBG _ _ _ _ E1);pose proof(YBG _ _ _ _ E2);pose proof(YBG _ _ _ _ E3);pose proof(YBG _ _ _ _ E4).
destruct(Ycva start x lower M Base Prior Saved P4 ltac:(lia))as(msg&Msg&Ext).
assert(My:Ya y(strlit "msg")msg)by(inversion E4;subst;exact Msg).
assert(Mz:Ya z(strlit "msg")msg).
{ unfold YbAc in E3;inversion E3;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _|- _=>destruct K as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P3)Fn L)as Bad;discriminate Bad end.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact My. }
assert(V:Ya v(strlit "msg")msg/\exists bank,Ya v(strlit "prep_reservoir")bank).
{ unfold YbAb in E2;inversion E2;subst.
match goal with H:One=shape_of ?w|- _=>destruct(YfI w(eq_sym H))as[b ->]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Mz|eexists;reflexivity]. }
destruct V as(Mv&bank&Bank).
assert(U:Ya u(strlit "msg")msg/\Ya u(strlit "prep_reservoir")bank).
{ unfold YbAa in E1;inversion E1;subst;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
unfold YLZ in E0;inversion E0;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _|- _=>destruct K as(vs&_&L&_);assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P0)Fn L)as Bad;discriminate Bad end.
- exists msg,bank;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct U;auto.
Qed.
End Qadl.
Module Qadm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap Qaa QZ Qez QaG Qadk Qak Qam QaO QaK QaQ QaB QaA QJ Qgj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Ynz s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Ynz t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbT _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Definition YdCr:prog 64:=Call(Some(None,None))(strlit "refill_frame_state_gas")[].
Definition YdCs:prog 64:=Call(Some(None,None))(strlit "frame_halt")[Var Local(strlit "perr")].
Lemma YdCt {F}(s t:state 64 F)child:mapped s ->YH child ->YF s child ->Ynz s child ->evaluate(YdCr,s)=(None,t) ->locals t=locals s/\YF t child/\Ynz t child.
Proof.
intros M Fr Ev Pack Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
split;[reflexivity|exact(YczK(set_locals ls(dec_clock s))mid child v M Fr Ev Pack Body)].
Qed.
Lemma YdCu {F}(s t:state 64 F)child err:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->Ynz s child ->evaluate(YdCs,s)=(None,t) ->Ynz t child.
Proof.
intros M Fr Ev Err Pack Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?en)=_=>eapply(YczL en mid child err v)end;[exact M|exact Fr|exact Ev|reflexivity|exact Pack|exact Body].
Qed.
Definition YdCv:=match Yzq with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem YdCw {F}(s t:state 64 F)child msg bank err ret:mapped s ->YH child ->YF s child ->Ynz s child ->Ya s(strlit "msg")msg ->w2n msg+56<=w2n child ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->evaluate(Yzq,s)=(Some(panSem.Return ret),t) ->Ynz t child.
Proof.
intros M Fr Ev Pack Msg Gap Bank Err Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfP(strlit "ev")200)(Const(n2w 0)))(Seq YdCr(Seq YdCs YdCv))),s)= (Some(panSem.Return ret),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t ret eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t ret eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t ret eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t ret eq_refl End)as(last&Halt&Restore)end.
pose proof Fr as(_&Fit&_);change(w2n child+280<=2965299200)in Fit.
assert(Pu:Ynz u child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pack|exact(Ybj s _ msg(n2w 48)Msg)|exact(Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))| |exact First].
intros a[->| ->]Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ybr _ _ _ _ First)as(Lu&Gu),(Ybr _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Py:Ynz y child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pu|exact(YdQ u _ child 200 Eu)|exact(eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))| |exact Second].
intros a H;exact(YczJ child(n2w 0)(n2w 0)a 200 Fr H ltac:(lia)). }
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YdCt y z child My Fr Ey Py Refill)as(Lz&Ez&Pz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YdCu z last child err(YI _ _ _ _ Refill My)Fr Ez Er Pz Halt)as Final.
assert(Keep:forall a,memory t a=memory last a).
{ intros a.
exact(Ybl7 YdCv last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCv eq_refl _ _ _(reached_root _ _)Restore Logic.I). }
destruct Final as(sp&fp&X&Y&Bound&Al&Safe);exists sp,fp;unfold Yl in*;rewrite !Keep;auto.
Qed.
End Qadm.
Module Qadn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qab QT QN QaA Qdg QaB QU QQ QY QaG Q6f Qgk Qez.
Open Scope N_scope.
Import Parameters.
Import QG Qadk QH4 QnT Qadl Qadm Qai Qac QzZ QQ.
Import lemmas.
Local Opaque evaluate Yi.
Lemma YdCx {F}(s t:state 64 F)ret:FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)(strlit "journal_n") ->evaluate(Yd2S,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YAu(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YAu in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in*.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(Yapn s w G n)as(snap&size&L&Q&Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite<-Sync,L in Q;injection Q as<-;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YdCy {F}(s t:state 64 F):code s=Yi ->YCo s ->evaluate(journal_call,s)=(None,t) ->Yj t=Yj s/\locals t=locals s.
Proof.
intros C Sync Call;destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "prep_snapshot"))as[val|]eqn:V in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd2S,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdCx en z rv);[change(Some val=FLOOKUP(globals s)(strlit "journal_n"));unfold YCo in Sync;rewrite<-Sync;exact(eq_sym V)|exact Body])end.
subst z;split;reflexivity.
Qed.
Theorem YdCz {F}(start h t:state 64 F)lower child:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->opened_child_layout h child ->Ynz h child ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ynz t child.
Proof.
intros M Base Prior Saved At Layout Packet Sync Run Time;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YdCq start h lower M Base Prior Saved At ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(msg&bank&Msg&Ext&Bank).
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u C Sync Call)as(Frame&Local).
assert(U:reached Yle h Yzq u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Call]).
apply(YdCw u t child msg bank err(ValWord child) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At U))(proj1 Layout)).
- change(YF(Yj u)child);rewrite Frame;exact(proj1(proj2 Layout)).
- change(Ynz(Yj u)child);rewrite Frame;exact Packet.
- unfold Ya;rewrite Local;exact Msg.
- destruct Layout as((Floor&_) &_);lia.
- unfold Ya;rewrite Local;exact Bank.
- unfold Ya;rewrite Local;exact Err.
- exact Rest.
Qed.
End Qadn.
Module QAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN QaA Qak QcL Q6f Qgk.
Open Scope N_scope.
Import Parameters.
Import QzZ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qadn Qdz Qam.
Lemma YdD0 {F}(s t:state 64 F)arg w:code s=Yi ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yj t=Yj s.
Proof.
intros C A Size Call;destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd2S,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YdCx en z rv);[exact(eq_sym Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma YdD1 {F}(s t:state 64 F)w:code s=Yi ->eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->evaluate(Qdz.epilogue_call,s)=(None,t) ->Yj t=Yj s.
Proof.
intros C A Size Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdO _ _ _ _ _(fun x y v H=>YiM p eq_refl x y _ H)Body)as(mid&Choose&End)end.
assert(Same:Yj mid=Yj en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YdD0 en mid(Ybc(strlit "cur_cont")24)w C A Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;exact Same.
Qed.
End QAA.
Module QAs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qr0 Qap FrameIterationWork.
Import Parameters.
Definition YdD2 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\stack_tables_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
End QAs.
Module QvL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QfD QeG Qam.
Definition YdD3 {F}(a:state 64 F):=eval a Yl5=Some(ValWord(n2w 1)) /\ (eval a(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists w,eval a(Ybc(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord w)).
End QvL.
Module QmL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork Qaj.
Import Parameters.
Import QdJ.
Definition Ykw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:=exists account storage,Ydk s bs pl rows n bo arr tx log builder msg fence first root account storage.
Lemma YO5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:Yj t=Yj s ->Ykw s bs pl rows n bo arr tx log builder msg fence first root ->Ykw t bs pl rows n bo arr tx log builder msg fence first root.
Proof.
intros E(a&b&G);exists a,b;apply(Ynt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[change(Yx(Yj t)=Yx(Yj s));now rewrite E|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact G].
Qed.
End QmL.
Module Qbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork Qb7 QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Inductive driver_prefix {F}(s:state 64 F):state 64 F ->Prop:= |prefix_entry:driver_prefix s(Ydf s) |prefix_next x y:driver_prefix s x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->driver_prefix s y.
End Qbp.
Module QqR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qap Qgk QaH QJ Qaf Qa3 FrameIterationWork Qb7 QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QcT QaW Qdk QbG Qbp.
Definition YdD4 mark:=Ye1(YjT mark)QG.entry_call.
Lemma YdD5 {F} mark(start s t:state 64 F)p q:forallb(Yrq mark(@Ymx funname))(functions guestAst)=true ->code start=Yi ->reached QG.entry_call start p s ->child_run p s q t ->mark q=true ->List.In p(YdD4 mark).
Proof.
intros Closed C At Edge On;apply(Yc7 _ _ _ _ _ C At).
pose proof(YN _ _ C _ _ At)as Cs;destruct Edge;cbn[YjT];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(Yb33 _ _ Closed _ _ _ _ _ _ Cs H On).
- discriminate(Yb33 _ _ Closed _ _ _ _ _ _ Cs H On).
Qed.
Definition YdD6(p:prog 64):=match p with While(Cmp asm.NotEqual(Var Local k)(Const _))(Dec d _ _ _)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")|_=>false end.
Definition driver_sequence:=match driver with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdD7(p:prog 64):=match p with Seq a _=>YdD6 a|_=>false end.
Example loop_parents:YdD4 YdD6=[driver_sequence;Yce].
Proof. vm_compute;reflexivity. Qed.
Example sequence_parents:YdD4 YdD7=[driver].
Proof. vm_compute;reflexivity. Qed.
Example internal_driver_sites:forallb(Yrq YdD6(@Ymx funname))(functions guestAst)=true/\forallb(Yrq YdD7(@Ymx funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Lemma YdD8 {F} head(s t:state 64 F):driver_prefix head s ->child_run Yce s Yce t ->driver_prefix head t.
Proof.
intros Prefix Edge;inversion Edge;subst.
assert(On:Yam Yap s=true).
{ unfold Yam;rewrite H1;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:K;[apply N.eqb_eq in K;contradiction|reflexivity]. }
destruct H6 as[->| ->];[exact(prefix_next head s t Prefix On H4)|pose proof(Yai2 _ _ _ H4)as Bad;contradiction].
Qed.
Theorem YPY {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start Yce x ->exists head,reached QG.entry_call start driver head/\driver_prefix head x.
Proof.
intros C At;assert(All:forall p s,reached QG.entry_call start p s -> (p=driver_sequence ->exists head,reached QG.entry_call start driver head/\s=Ydf head) /\ (p=Yce ->exists head,reached QG.entry_call start driver head/\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YdD5 YdD7 start s t p driver_sequence(proj2 internal_driver_sites)C Here Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;change(Some(ValWord(n2w 1))=Some val)in H5;injection H5 as<-;reflexivity.
- pose proof(YdD5 YdD6 start s t p Yce(proj1 internal_driver_sites)C Here Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+destruct(seq_child_cases _ _ _ _ _ Edge)as[(_& ->)|(Bad&_)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head&H& ->);exists head;split;[exact H|constructor].
+destruct(proj2 IH eq_refl)as(head&H&Seen);exists head;split;[exact H|exact(YdD8 head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.
End QqR.
Module QTt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QcT QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qdk Qaf QU QiB QaW QbX QaM Qab Qd7 QjU Qx5 QEl.
Definition YdD9:=strlit "rollback_child_access".
Definition YdDA:prog 64:=Call(Some(None,None))YdD9[Var Local(strlit "child")].
Definition YdDB(p:prog 64):=match p with|Seq(Call _ f _) (Seq(Call _ g _)(panLang.Return _))=>bool_decide(f=strlit "htab_truncate") &&bool_decide(g=strlit "htab_truncate") |_=>false end.
Example rollback_origins:YBi YdDB Ymx(YbSO YdD9) /\ excludes_site(Yiw YdDB Ymx)(fun _=>true)QG.entry_call=true/\ YUT YdD9=[YdDA;YdDA].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rollback_decl:FLOOKUP Yi YdD9=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YdDC {F}(start en:state 64 F)child:code start=Yi ->reached QG.entry_call start(Yh guestFn_rollback_child_access)en ->Ya en(strlit "child")child ->exists s,reached QG.entry_call start YdDA s/\Ya s(strlit "child")child/\Yj en=Yj s.
Proof.
intros C At Ch;destruct rollback_origins as((D&P) &Initial&Only).
destruct(Ygm _ _ _ D P QG.entry_call start en _ C Initial eq_refl At eq_refl)as(p&s&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbSO in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name YdD9 p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc7 _ _ _ _ _ C Visit Marked)as Member;change(List.In p(YUT YdD9))in Member;rewrite Only in Member;destruct Member as[<-|[<-|[]]]. all:try clear Edge.
all:destruct Here as(_& <-);destruct Enter as(vs&Args&Look&Tick);cbn[YdDA extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "child"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
all:unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),rollback_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];unfold Ya in Ch;change(Some v=Some(ValWord child))in Ch;injection Ch as ->;exists s;auto.
Qed.
Theorem YdDD {F}(start:state 64 F):code start=Yi ->(forall s child,reached QG.entry_call start YdDA s ->Ya s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64/\YfF s hp child a b) ->Yd6H start.
Proof.
intros C H;apply YdBA;intros en child At Ch;destruct(YdDC start en child C At Ch)as(s&Here&Word&E).
destruct(H s child Here Word)as(hp&a&b&Room&Rows);exists hp,a,b;split;[exact Room|exact(Yi5 s en hp child a b E Rows)].
Qed.
End QTt.
Module QTT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import asm.
Import QPP QG QQh Qow Quj Q8G QbX Qak Qcs Qav.
Section enclosing.
Variable mark:prog 64->bool.
Variable owner:funname.
Variable body:prog 64.
Variable ps:list(varname*shape).
Variable sh:shape.
Definition YdDE:=excludes_site mark(fun _=>true).
Definition YdDF(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=owner)||YaD mark(fun _=>true)d.
Hypothesis checked:forallb YdDF(functions guestAst)=true.
Hypothesis decl:FLOOKUP Yi owner=Some(ps,(body,sh)).
Lemma YdDG fs f params b rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(params,(b,rt)) ->forallb YdDF fs=true ->f<>owner ->YdDE b=true.
Proof.
intros L T N;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold YdDF,YaD in T;cbn[fst snd]in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YdDH {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YdDE b=true \/b=body.
Proof.
intros C(vs&_&L&_);destruct(decide(f=owner))as[->|N];[right;exact(Yal _ _ _ _ _ _ _ _ _ C decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[params[q ret]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdDG _ _ _ _ _ D checked N).
Qed.
Lemma YdDI {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->YdDE p=true ->YdDE q=true \/q=body.
Proof.
intros C Step;destruct Step;unfold YdDE;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YdDH _ _ _ _ _ _ C H).
- apply(YdDH _ _ _ _ _ _ C H).
Qed.
Theorem YdDJ {F} root(start s:state 64 F)p:code start=Yi ->YdDE root=true ->reached root start p s ->mark p=true ->exists en,reached root start body en/\reached body en p s.
Proof.
intros C Init R Mark;assert(All:forall q u,reached root start q u ->YdDE q=true \/exists en,reached root start body en/\reached body en q u).
{ intros q u Site;induction Site;[now left|].
destruct IHSite as[Safe|(en&At&Within)].
- destruct(YdDI _ _ _ _(YN _ _ C _ _ Site)H Safe)as[S| ->];[now left|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[|exact Ok]. unfold YdDE in Bad;destruct p;cbn[excludes_site]in Bad;rewrite Mark in Bad;discriminate.
Qed.
End enclosing.
End QTT.
Module QTF.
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
Import QiB QbX QaM Qab Qd7 QTT QTt Qcs.
Example rollback_enclosing_finish:forallb(YdDF(invokes_name YdD9)(strlit "finish_child"))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QTF.
Module Qnn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QcT Qdk Qbp QqR.
Definition YdDK(p:prog 64):=match p with Dec k One(Const _)(Seq(If _(Assign Local d _)_)_)=>bool_decide(k=strlit "done") &&bool_decide(d=strlit "done")|_=>false end.
Example iteration_parent:YdD4 YdDK=[Yce] /\forallb(Yrq YdDK(@Ymx funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Theorem Yrc {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start YR x ->exists head pre,reached QG.entry_call start driver head/\driver_prefix head pre/\Yam Yap pre=true/\x=dec_clock pre.
Proof.
intros C At;inversion At as[|p s q u Here Edge];subst.
pose proof(YdD5 YdDK start s x p YR(proj2 iteration_parent)C Here Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(YPY start s C Here)as(head&Begin&Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yam;match goal with G:eval s Yap=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_|- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.
End Qnn.
Module QfH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QcT QaW Qdk Qbp Qaq Qav QaX Qd7 Qcs Qnn.
Definition YmH:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]))))(strlit "finish_child")[].
Definition YwE:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_second;conditional_no;declaration_tail].
Example finish_invocation_route:unique_route YwE(invokes_name(strlit "finish_child"))YR YmH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdDL(p:prog 64):=match p with Dec r One(Var Global c)(Dec ch One(Var Global e)_)=>bool_decide(r=strlit "rec") &&bool_decide(c=strlit "cur_cont") &&bool_decide(ch=strlit "child") &&bool_decide(e=strlit "ev")|_=>false end.
Example concrete_finish_calls:YBi YdDL Ymx(YbSO(strlit "finish_child")) /\ excludes_site(Yiw YdDL Ymx)(fun _=>true)QG.entry_call=true/\YUT(strlit "finish_child")=[YmH].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YdDM {F}(start fin:state 64 F):code start=Yi ->reached QG.entry_call start Qcs.finish_body fin ->exists head pre site,reached QG.entry_call start driver head/\driver_prefix head pre/\Yam Yap pre=true/\ follows_route YwE YR(dec_clock pre)YmH site/\child_run YmH site Qcs.finish_body fin/\Yj fin=Yj site.
Proof.
intros C At;destruct concrete_finish_calls as((D&P) &Initial&Only).
destruct(Ygm _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p&site&Visit&Edge& [Bad|(fn&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YbSO in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "finish_child")p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc7(invokes_name(strlit "finish_child"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YUT(strlit "finish_child")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(YeX _ _ _ _ start site finish_invocation_route C Visit)as(iter&Hit&Follow).
destruct(Yrc start iter C Hit)as(head&pre&Begin&Prefix&On& ->).
exists head,pre,site;auto 9.
Qed.
End QfH.
Module Qado.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qap Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QcT QaW Qdk Qbp QqR QaX Qd7 QTt Qcs QtL.
Definition YdDN mark key(p:prog 64):=match p with|Seq _ b=>negb(mark b)|If _ _ _=>true|Dec k _ _ _=>negb(bool_decide(k=key))|_=>false end.
Lemma YdDO {F} mark key p q(s t:state 64 F):child_run p s q t ->mark q=true ->YdDN mark key p=true ->Yj t=Yj s/\FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Edge;destruct Edge;cbn[YdDN];intros On Ok;try discriminate Ok;try solve[split;reflexivity].
- split;[reflexivity|];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key))as[E|E];[assert(B:bool_decide(x=key)=true)by(now apply bool_decide_spec);rewrite B in Ok;discriminate|reflexivity].
- rewrite On in Ok;discriminate.
Qed.
Fixpoint closed_register_path(n:nat)mark key goal:Prop:=match n with|O=>Ye1 mark QG.entry_call=[goal] |S rest=>mark QG.entry_call=false/\forallb(Yrq mark(@Ymx funname))(functions guestAst)=true/\forallb(YdDN mark key)(YdD4 mark)=true/\closed_register_path rest(YjT mark)key goal end.
Theorem YdDP {F} n mark key goal(start:state 64 F):closed_register_path n mark key goal ->code start=Yi ->forall q t,reached QG.entry_call start q t ->mark q=true ->exists en,reached QG.entry_call start goal en/\reached goal en q t/\Yj t=Yj en/\FLOOKUP(locals t)key=FLOOKUP(locals en)key.
Proof.
revert mark;induction n as[|n IH];intros mark Checks C q t At On.
- pose proof(Yc7 mark QG.entry_call start t q C At On)as Hit;change(Ye1 mark QG.entry_call=[goal])in Checks;rewrite Checks in Hit;destruct Hit as[<-|[]];exists t;split;[exact At|split;[apply reached_root|auto]].
- destruct Checks as(Off&Decl&Safe&Next);inversion At as[|p s q0 t0 Here Edge];subst;[congruence|].
pose proof(YdD5 mark start s t p q Decl C Here Edge On)as Member.
apply forallb_forall with(x:=p)in Safe;[|exact Member].
assert(Up:YjT mark p=true).
{ clear - On Edge C Here Decl;pose proof(YN _ _ C _ _ Here)as Cs;destruct Edge;cbn[YjT];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(Yb33 _ _ Decl _ _ _ _ _ _ Cs H On).
- discriminate(Yb33 _ _ Decl _ _ _ _ _ _ Cs H On). }
destruct(IH _ Next C _ _ Here Up)as(en&First&Path&Frame&Word);destruct(YdDO mark key p q s t Edge On Safe)as(E&W).
exists en;split;[exact First|split;[eapply reached_child;eassumption|split;congruence]].
Qed.
Example rollback_register_path:closed_register_path 5(invokes_name YdD9)(strlit "child")YeJ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdDQ {F}(start s:state 64 F)child:code start=Yi ->reached QG.entry_call start YdDA s ->Ya s(strlit "child")child ->exists d,reached QG.entry_call start YeJ d/\reached YeJ d YdDA s/\Yj s=Yj d/\Ya d(strlit "child")child.
Proof.
intros C At W;destruct(YdDP 5 _ _ _ start rollback_register_path C _ _ At eq_refl)as(d&Hit&Path&Eq&R).
exists d;split;[exact Hit|split;[exact Path|split;[exact Eq|unfold Ya in*;now rewrite<-R]]].
Qed.
End Qado.
Module Qadp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qap Qgk QaH QJ QY Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QbG Qbp QaX Qcs QtL QjO Qado.
Definition YdDR(p:prog 64):=match p with Seq(If(Cmp asm.Equal(Var Local k)(Const w))(Dec h _ _ _)_)_=>bool_decide(k=strlit "kind") &&bool_decide(w=n2w 2) &&bool_decide(h=strlit "empty")|_=>false end.
Definition YdDS:=List.repeat declaration_tail 11++ [seq_second;seq_second;seq_second].
Example dispatch_finish_route:unique_route YdDS YdDR Qcs.finish_body YeJ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint protected_declarations(n:nat)key(p:prog 64):=match n with O=>true|S m=>match p with Dec k _ _ q=>negb(bool_decide(k=key)) &&protected_declarations m key q|_=>false end end.
Lemma YdDT {F} n key rest p(s:state 64 F)q last:protected_declarations n key p=true ->follows_route(List.repeat declaration_tail n++rest)p s q last ->exists en,reached p s(drop_declarations n p)en/\Yj en=Yj s/\FLOOKUP(locals en)key=FLOOKUP(locals s)key/\follows_route rest(drop_declarations n p)en q last.
Proof.
revert p s;induction n as[|n IH];intros p s Check Path;[exists s;destruct p;split;try apply reached_root;auto|].
destruct p;cbn[protected_declarations]in Check;try discriminate Check;apply andb_true_iff in Check as(Other&Tail).
destruct Path as(b&u& [= <-] &Edge&R);destruct(IH _ u Tail R)as(en&Visit&Frame&Word&Follow).
destruct(YdDO(fun _=>true)key _ _ s u Edge eq_refl Other)as(E&W).
exists en;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Visit]|split;[congruence|split;[congruence|exact Follow]]].
Qed.
Lemma YdDU {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->memory t=memory s/\memaddrs t=memaddrs s/\be t=be s/\locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as<-;repeat split;reflexivity.
Qed.
Theorem YdDV {F}(start d:state 64 F):code start=Yi ->reached QG.entry_call start YeJ d ->exists fin ready mid,reached QG.entry_call start Qcs.finish_body fin/\reached Qcs.finish_body fin YcH ready/\Yj ready=Yj fin/\ FLOOKUP(locals ready)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(YcH,ready)=(None,mid) /\ memory d=memory mid/\memaddrs d=memaddrs mid/\be d=be mid/\FLOOKUP(locals d)(strlit "child")=FLOOKUP(locals mid)(strlit "child").
Proof.
intros C At;destruct(YeX _ _ _ _ start d dispatch_finish_route C At)as(fin&Hit&q1&s1& [= <-] &E1&q2&s2& [= <-] &E2&Path).
destruct(YdDT 9(strlit "child") [seq_second;seq_second;seq_second] (drop_declarations 2 Qcs.finish_body)s2 _ d eq_refl Path)as(ready&Decls&Fm&L&q3&mid& [= <-] &E3&q4&p& [= <-] &E4&q5&end_& [= <-] &E5&_& ->).
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad&_)|(_&Run)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Set1)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad&_)|(_&Set2)];[discriminate Bad|].
exists fin,ready,mid;split;[exact Hit|split].
{ eapply reached_child;[|apply seq_left_run];eapply reached_trans;[|exact Decls];eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]. }
inversion E1;subst;inversion E2;subst;split;[exact Fm|split].
- rewrite L;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "child"=strlit "child"));[|congruence].
match goal with H:eval _(Var Global(strlit "ev"))=Some ?v|- _=>change(FLOOKUP(globals fin)(strlit "ev")=Some v)in H;exact(eq_sym H)end.
- split;[exact Run|].
destruct(YdDU _ _ _ _ Set1)as(M1&D1&B1&L1);destruct(YdDU _ _ _ _ Set2)as(M2&D2&B2&L2);rewrite M2,M1,D2,D1,B2,B1,L2,L1;auto.
Qed.
End Qadp.
Module QGb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qap Qgk QaG QaH QJ Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX QTt Qcs QfH QjU Qadp Qado QjO Qtb QcU QtL.
Lemma YdDW {F}(s t:state 64 F)hp child a b:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YfF s hp child a b ->YfF t hp child a b.
Proof.
intros Mem Dom Byte(P&Q&W&V&Ra&Rb&Sep);unfold YfF;rewrite Mem;exact(conj P(conj Q(conj W(conj V(conj(Yh6 s t hp a Mem Dom Byte Ra)(conj(Yh6 s t hp b Mem Dom Byte Rb)Sep)))))).
Qed.
Theorem YdDX {F}(start s:state 64 F)child:code start=Yi ->reached QG.entry_call start YdDA s ->Ya s(strlit "child")child ->exists head pre site fin ready mid,reached QG.entry_call start driver head/\driver_prefix head pre/\Yam Yap pre=true/\ follows_route YwE YR(dec_clock pre)YmH site/\Yj fin=Yj site/\ reached QG.entry_call start Qcs.finish_body fin/\YF fin child/\ reached Qcs.finish_body fin YcH ready/\Yj ready=Yj fin/\Ya ready(strlit "child")child/\ evaluate(YcH,ready)=(None,mid) /\memory s=memory mid/\memaddrs s=memaddrs mid/\be s=be mid.
Proof.
intros C Hit W;destruct(YdDQ start s child C Hit W)as(d&D&Path&Eq&Ch).
destruct(YdDV start d C D)as(fin&ready&mid&Within&Stage&Frame&Local&Run&Mem&Dom&Byte&Bound).
destruct(YdDM start fin C Within)as(head&pre&site&Start&Prefix&On&Route&Edge&Fs).
assert(Keep:=Yl4(strlit "child")YcH eq_refl _ _ _ Run Logic.I).
unfold Ya in Ch;rewrite Bound,Keep in Ch;exists head,pre,site,fin,ready,mid.
split;[exact Start|split;[exact Prefix|split;[exact On|split;[exact Route|split;[exact Fs|split;[exact Within|]]]]]].
split;[unfold YF;now rewrite<-Local|split;[exact Stage|split;[exact Frame|split;[exact Ch|split;[exact Run|]]]]].
change(memory(Yj s)=memory mid/\memaddrs(Yj s)=memaddrs mid/\be(Yj s)=be mid);rewrite Eq;auto.
Qed.
End QGb.
Module QlR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork Qao Qay QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QbS FrameIterationWork QaC.
Import Parameters.
Import QbG Qbp QaX Qcs QfH Qdz QcO QbS.
Theorem YdDY {F}(iter site:state 64 F):code iter=Yi ->follows_route YwE YR iter YmH site ->exists mid ep,evaluate(Yex,YaZ iter)=(None,mid) /\Yj mid=Yj iter/\evaluate(Qdz.epilogue_call,mid)=(None,ep) /\Yj site=Yj ep.
Proof.
intros Code(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
assert(S1:s1=YaZ iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad&_)|(_&Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_|- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as<-;discriminate Eq end. }
destruct(Yaz YA Yex(YaZ iter))as(j&W).
destruct(Yaht _ _ j Step W)as[(_&Same&_)|(pc&u&n&_&Call&N&Last&_)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|inversion E7;reflexivity]]].
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ iter)pc)u n Code Call N);unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcX,Ya;cbn[set_var set_locals locals res_var];repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QlR.
Module QkX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import QsM QAA Qbp QaX Qcs QfH QlR Qam.
Definition Y0V {F}(s:state 64 F):=eval s(Ybc(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists w,eval s(Ybc(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem YdDZ {F}(iter site fin:state 64 F):code iter=Yi ->follows_route YwE YR iter YmH site ->Yj fin=Yj site ->Y0V iter ->Yj fin=Yj iter.
Proof.
intros C Path E Healthy;destruct(YdDY iter site C Path)as(mid&ep&_&Same&Run&End).
assert(M:code mid=Yi)by(change(code(Yj mid)=Yi);now rewrite Same).
assert(H:Y0V mid)by(change(Y0V(Yj mid));now rewrite Same).
rewrite E,End,<-Same;destruct H as[Clean|(w&Snap&Size)];[exact(YdCm mid ep M Clean Run)|exact(YdD1 mid ep w M Snap Size Run)].
Qed.
End QkX.
Module QjI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs QjU QjO QtL QGb.
Definition YBh {F}(s:state 64 F)child:=exists hp a b,w2n child+280<=dimword 64/\YfF s hp child a b.
Lemma YdDa {F}(s t:state 64 F): ~Ya s(strlit "kind")(n2w 2) ->evaluate(YcH,s)=(None,t) ->t=s.
Proof.
intros Other Run;unfold YcH in Run;cbn[drop_declarations Yh guestFn_finish_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals s)(strlit "kind"))as[[[k]| |]|]eqn:K;try discriminate Run.
cbn[ValWord asm.word_cmp]in Run;destruct(bool_decide(k=n2w 2))eqn:Is.
- apply bool_decide_spec in Is;subst k;contradiction.
- change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;reflexivity.
Qed.
Lemma YV1 {F}(s t:state 64 F)child:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YBh s child ->YBh t child.
Proof. intros M D B(hp&a&b&Room&R);exists hp,a,b;split;[exact Room|exact(YdDW s t hp child a b M D B R)]. Qed.
End QjI.
Module QHG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs QjU QtL QBp Qb2 QdJ.
Theorem YdDb {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first old child a b:Ydk s bs pl rows n bo arr tx log builder msg fence first old a b ->YH child ->Ybi s child msg ->Ydk s bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) & (A&B))Fr Links;destruct(YGI s bs pl rows n bo arr tx log builder msg fence first old floor a b G R A B)as(hp&H&Al&Cap&Pa&Pb&Wa&Wb&Ra&Rb&Apart&_).
pose proof Links as(Ac&St);split;[exact G|split;[|exact Links]];exists hp.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Cap;destruct Fr as(Low&_);lia).
split;[congruence|split;[congruence|]].
exact(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(YdB9 s hp a child(proj1 Ra)Floor)(YdB9 s hp b child(proj1 Rb)Floor))))))).
Qed.
End QHG.
Module QI3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qaa Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaa FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs QjU QcU QtL QBp Qb2 QdJ Qae Qbh Qfu Qa9 Qbv.
Theorem YdDc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent child a b:Ydk s bs pl rows n bo arr tx log builder msg fence first parent a b ->YH child -> (forall hp,Yn s hp ->Yn t hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->load_table(memory t)child 168=load_table(memory s)parent 168 ->load_table(memory t)child 176=load_table(memory s)parent 176 ->Ydk t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G& (floor&R) & (A&B))Fr Heap Bs Ts Dom Byte Keep Ca Cb.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first parent floor a b G R A B)as(hp&H&Al&Cap&Pa&Pb&Wa&Wb&Ra&Rb&Apart&_).
assert(Hi:w2n hp<=scratchStart)by(exact Cap).
split;[apply(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp G H(Heap hp H)Al(conj(N.le_refl _)Cap)Bs Ts Dom Byte);intros;apply Keep;lia|].
assert(P:forall r,YaT s hp r ->YaT t hp r).
{ intros r Row;apply(Yfc s t hp r Row Dom Byte).
destruct Row as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&End).
pose proof(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound);apply Keep;lia. }
assert(Low:w2n hp<=w2n child)by(destruct Fr as(Low&_);lia).
split.
- exists hp;split;[congruence|split;[congruence|]];pose proof(P a Ra)as At;pose proof(P b Rb)as Bt.
exact(conj Wa(conj Wb(conj At(conj Bt(conj Apart(conj(YdB9 t hp a child(proj1 At)Low)(YdB9 t hp b child(proj1 Bt)Low))))))).
- destruct G as(h0&old&fresh&warm&H0&_&Bound&_&_&_&Stop&Top&_).
assert(h0=hp)by(unfold Yn in H,H0;rewrite H in H0;injection H0 as E;now symmetry);subst h0.
unfold Ybi;rewrite Ca,Cb,A,B;split;unfold load_table;f_equal;symmetry;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QI3.
Module Q59.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qac QQ Qah Qaw QbP QgE Qai QzZ QfF QjY QZ QBz QU Qaa QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgk Qbv Qm6 Qab4 Qj1 Qco Qjj.
Theorem YdDd input ctxt s0 k x ls rt t child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open x ->QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yl x msg 152=Word tab -> (forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart) ->YdH t child msg/\load_table(memory t)child 176=load_table(memory t)msg 160/\YTv t child 168 264/\YTv t child 176 272.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
set(en:=set_locals ls(dec_clock x))in*.
assert(Visit:reached QG.entry_call start Yf3 en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YY6 en t _ Run)as Strict.
pose proof(Y8d start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg/\Ya en(strlit "msg")msg).
{ destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Ybqp in Lookup.
destruct(_&&_)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_&S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(YfI v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind&m&Arg&Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as<-.
destruct(Arena)as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Visit ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(Ybx en msg 120)as L.
pose proof(YH7 en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yd3z input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch& [= <-] &Global& (Addr&Storage) &Sa&Sb).
destruct(YXu en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_&Keep&_).
split;[|split;[|exact(conj Sa Sb)]].
2: { rewrite Storage;unfold load_table;rewrite Keep;[reflexivity|rewrite Yq by lia;lia]. }
exists tab;split;[exact Global|split].
- pose proof(Ybx t child 168)as Word;rewrite Addr in Word;unfold load_table in Word;change(Yl en msg 152=panSem.Word tab)in Slot;unfold Yl in Slot;rewrite Slot in Word;exact Word.
- unfold Yl;rewrite Keep;[exact Slot|rewrite Yq by lia;lia].
Qed.
End Q59.
Module QIZ.
Import Qby Qae QPY.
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
Import QnL Qak QbB QfX QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz QdR Qkd Qaf Qgk Qez QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ Qcx QMq Qa4 Qac.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycq&&call_global_check k(preserves_key k 10)Yf3.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbv Qm6 QacN QaD Q59 Qjj.
Lemma YdDe input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\Ya6 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\forall fence first,Ydg s bs pl rows n bo arr tx log builder msg fence first ->YdH after frame msg/\load_table(memory after)frame 176=load_table(memory after)msg 160/\YTv after frame 168 264/\YTv after frame 176 272.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YDr _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y3K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd2I s b msg Path Msg)as(Bm&Mem).
assert(Fb:YhR b msg te)by(unfold YhR,Yl in*;now rewrite Mem).
destruct(Yd2G input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link&Env&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycq s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbU key _(YbM key 10)Yf3 Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YKc _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp&old&fresh&H&Al&Hi&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y92 s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Yd7F s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(YdDd input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End QIZ.
Module QUA.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import Qaa QZ QiX.
Open Scope N_scope.
Lemma YdDf {F} (s t:state 64 F)msg floor:w2n msg+176<=dimword 64 ->floor<=w2n msg ->memaddrs t=memaddrs s -> (forall a,floor<=w2n a ->memory t a=memory s a) ->YiP s msg ->YiP t msg.
Proof.
intros Room Above Domain Keep(flag&Read&Choice).
assert(Fields:forall i,i<176 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i B. apply Keep. rewrite Yq by lia. lia. }
exists flag. split.
- unfold Yl in*. rewrite Fields by lia. exact Read.
- destruct Choice as[Zero|Value]; [left;exact Zero|right].
cbn[mem_load mem_load_f]in Value|- *.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs t)One))%w with(n2w 8:word 64).
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Value.
repeat rewrite<- WORD_ADD_ASSOC in Value|- *.
repeat rewrite word_add_n2w in Value|- *.
rewrite Domain. repeat rewrite Fields by(cbn;lia). exact Value.
Qed.
End QUA.
Module Qq8.
Import Base.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panSem.
Import QU QfR QEh.
Open Scope N_scope.
Definition Ymc {F}(s:state 64 F):=exists tr addr a b c d,Ya s(strlit "transfer")tr/\Ya s(strlit "code_address")addr/\ FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) /\(tr=n2w 0 \/quad a b c d=YLQ).
End Qq8.
Module QSd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN Qam.
Open Scope N_scope.
Import QU Qa2 Qpy Qly Qa7 QaZ QaN QpT QsU Qm9 Qa1 QaA QJ QaM Qt9 Qa5 Qaj QcA Qlk Qap Qji Qab.
Lemma YdDg {F}(s t:state 64 F)ev empty keys: (forall key,List.In key keys ->framed key YE0=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists u last,reached Ybn s(snd YxW)u/\ evaluate(snd YxW,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ YCO keys s u/\ Yj t=Yj last/\ globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YE0(Dec(strlit "msg")One(Ybc(strlit "ev")112)Yap2)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdO _ _ _ _ _(YnG YE0 eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNm x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(Qly.YTk _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybc(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YVy(snd YxW),u)=(Some(panSem.Return(ValWord(n2w 1))),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YVy,u))as[[r|]mid]eqn:Guard.
{ injection Tail as -> ->;discriminate(YapV _ _ _ Guard). }
destruct(YapU _ _ Guard)as(-> &_).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member)as(Fk&Kmsg&Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(Ybg key YE0 Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G Foot)].
Qed.
Theorem YdDh {F}(s t:state 64 F)ev empty keys:prefix_target child_msg_mark keys(snd YxW)=Some child_msg_site -> (forall key,List.In key keys ->framed key YE0=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s child_msg_site v/\ evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO keys s v/\globals v=globals s/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YdDg s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Foot).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yi)by(rewrite(YlT _ _ _ _ At);exact C).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
Qed.
End QSd.
Module QHd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import Qa2 Qpy Qa7 QJ QaM Qt9 Qlk Qap Qab QSd.
Definition YdDi:=List.map strlit["transfer";"code_address";"value";"out_size"].
Theorem YdDj {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s child_msg_site v/\ evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO YdDi s v/\globals v=globals s/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdDh;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[]]]]];repeat split;discriminate||reflexivity.
Qed.
End QHd.
Module Qadq.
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
Import QT QN QU Qam QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QmZ Qap QCI QfR.
Import MessageFields Qa7 QvM.
Definition YdDk:=firstn 2 YapB.
Definition YdDl:=skipn 3 YapB.
Definition after_address:=write_fields YdDl YaeC.
Definition YdDm:=Seq(Store(message_slot 104)(local_arg "code_address"))after_address.
Lemma YdDn {F}(s t:state 64 F)m a b c d:Ya s(strlit "m")m ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->evaluate(Store(message_slot 56)(local_arg "value"),s)=(None,t) ->forall off,List.In off[56;64;72;80] ->memaddrs s(m+n2w off)%w.
Proof.
intros M V Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
assert(A:eval s(message_slot 56)=Some(ValWord(m+n2w 56)%w))by exact(Ybj s _ _(n2w 56)M).
rewrite A in Put;change(eval s(local_arg "value"))with(FLOOKUP(locals s)(strlit "value"))in Put;rewrite V in Put.
change(flatten(quad a b c d))with[panSem.Word a;panSem.Word b;panSem.Word c;panSem.Word d]in Put.
cbn[ValWord mem_stores]in Put;unfold mem_store in Put;change(byte.bytes_in_word:word 64)with(n2w 8:word 64)in Put.
repeat rewrite<-WORD_ADD_ASSOC in Put;repeat rewrite word_add_n2w in Put.
repeat match type of Put with context[classical_dec ?P]=>destruct(classical_dec P)in Put;[|discriminate Put]end.
intros off[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YdDo {F}(s t:state 64 F)m parent gas bank tr st dis addr a b c d ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->scalar_inputs s ->Ya s(strlit "gas")gas ->Ya s(strlit "reservoir")bank ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->Ya s(strlit "transfer")tr ->Ya s(strlit "is_static")st ->Ya s(strlit "disable_pre")dis ->Ya s(strlit "code_address")addr ->evaluate(YaeB,s)=(Some(panSem.Return ret),t) -> (forall off,List.In off[56;64;72;80] ->memaddrs t(m+n2w off)%w) /\ret=ValWord m/\ Yl t m 136=panSem.Word tr/\Yl t m 104=panSem.Word addr/\ Yl t m 56=panSem.Word a/\Yl t m 64=panSem.Word b/\Yl t m 72=panSem.Word c/\Yl t m 80=panSem.Word d.
Proof.
intros M P Sc G B Quad Tr St Dis Addr.
rewrite checked_message_program;intro E.
destruct(YapE YapA _ _ _ _ _ M Sc YapH E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(Yc4 _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(Yc4 _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(Yc4 _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(YaSm x y(message_slot 56)(local_arg "value")m 56 a b c d(Ybj x _ _ _ Mx)Qx Put2)as Wide.
destruct(Ybr _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
change(evaluate(write_fields YdDk YdDm,y)=(Some(panSem.Return ret),t))in T3.
assert(First:List.Forall(fun f=>YapC(snd f))YdDk)by(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12).
destruct(YapE YdDk _ _ _ _ _ My Sy First T3)as(u&Lu&Fu&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(h&PutAddr&End).
assert(Mu:Ya u(strlit "m")m)by(unfold Ya;rewrite Lu;exact My).
assert(Au:Ya u(strlit "code_address")addr)by(unfold Ya;rewrite Lu,LS;exact Addr).
destruct(local_store_frame _ _ _ _ _ 104 Mu Au PutAddr)as(Lh&NewAddr&Fh).
assert(Lhs:locals h=locals s)by congruence.
assert(Mh:Ya h(strlit "m")m)by(unfold Ya;rewrite Lhs;exact M).
assert(Sh:scalar_inputs h)by(unfold scalar_inputs,Ya;rewrite Lhs;exact Sc).
assert(Rest:List.Forall(fun f=>YapC(snd f))YdDl)by(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12).
destruct(YapE YdDl _ _ _ _ _ Mh Sh Rest End)as(z&Lz&Fz&Finish).
assert(L:locals z=locals s)by congruence.
destruct(YaeG z t m parent tr st dis ret)as(actual&Read& -> &Depth&Flag&Ft);try solve[unfold Ya;rewrite L;assumption];try exact Finish.
split;[rewrite(proj1(evaluate_invariants _ _ _ _ T2));exact(YdDn x y m a b c d Mx Qx Put2)|].
split;[reflexivity|split;[exact Flag|]].
Ltac other_fields:=intros i I;cbn in I;repeat destruct I as[<-|I];try contradiction;frame_offsets.
split;[unfold Yl;rewrite Ft,Fz;[exact NewAddr|other_fields|other_fields]|].
repeat split;unfold Yl;rewrite Ft,Fz,Fh,Fu,Wide,YXF;try other_fields;try frame_offsets;try reflexivity;cbn[limb_writes];repeat constructor;cbn[fst];change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qadq.
Module Qadr.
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
Import QtK QmZ Qap Qa7 QfR.
Import MessageFields.
Import alignment.
Import QRG Qadq.
Theorem YdDp {F}(s t:state 64 F)fp sp gas bank tr addr a b c d ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapJ s gas bank ->Ya s(strlit "transfer")tr ->Ya s(strlit "code_address")addr ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\Yl t m 136=panSem.Word tr/\ Yl t m 104=panSem.Word addr/\mem_load(Comb[One;One;One;One])(m+n2w 56)%w(memaddrs t)(memory t)(structs t)=Some(quad a b c d).
Proof.
intros C Sp Fp Ordered Args Tr Addr Value E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(Qly.YTk _ _ _ Read)as([parent] & ->).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YapK alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
destruct(YapL s u parent m gas bank Args)as(Sc&Gas&Bank&_&tf&st&dis&_&St&Dis).
assert(Keys:Ya entry(strlit "transfer")tr/\Ya entry(strlit "code_address")addr/\FLOOKUP(locals entry)(strlit "value")=Some(quad a b c d)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Tf&Address&Quad).
destruct(YdDo entry z m parent gas bank tr st dis addr a b c d ret M P Sc Gas Bank Quad Tf St Dis Address Fields)as(Domain& -> &Flag&Ca&A&B&C0&D).
exists m;split;[reflexivity|split;[exact Low|split;[exact Room|split;[exact Flag|split;[exact Ca|]]]]].
change(mem_load(Comb[One;One;One;One])(m+n2w 56)%w(memaddrs z)(memory z)(structs z)=Some(quad a b c d)).
cbn[mem_load mem_load_f].
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs z)One))%w with(n2w 8:word 64).
repeat rewrite<-WORD_ADD_ASSOC;repeat rewrite word_add_n2w.
change(56+8)with 64;change(56+(8+8))with 72;change(56+(8+(8+8)))with 80.
repeat match goal with|-context[classical_dec ?R]=>destruct(classical_dec R)as[In|Missing];[clear In|exfalso;apply Missing;apply Domain;cbn;auto]end.
unfold Yl in A,B,C0,D;rewrite A,B,C0,D;reflexivity.
Qed.
End Qadr.
Module QJo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN QaY.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qa7 QJ Qos Qtj QaM.
Import alignment.
Import Qos QJ.
Import SourceSemantics Parameters.
Import QHd Qab.
Import MessageFields Qadr Qq8 QiX QfR Qtj.
Lemma YdDq {F}(s t:state 64 F):Ymc s ->YCO YdDi s t ->Ymc t.
Proof.
intros(tr&addr&a&b&c&d&Tr&Addr&Value&Q)Slots.
exists tr,addr,a,b,c,d;unfold Ya in*;rewrite !Slots by(cbn;tauto);auto.
Qed.
Theorem YdDr {F}(s t:state 64 F)vs ls rt fp sp gas bank m:code s=Yi ->Ymc s ->extra.OPT_MMAP(eval s)YapR=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapJ(set_locals ls(dec_clock s))gas bank ->evaluate(Yh guestFn_child_message,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord m)),t) ->YiP t m.
Proof.
intros C(tr&addr&a&b&c&d&Tr&Addr&Value&Choice)Args Look Sp Fp Ord Inputs Body.
assert(Scalars:Ya(set_locals ls(dec_clock s))(strlit "transfer")tr/\ Ya(set_locals ls(dec_clock s))(strlit "code_address")addr/\ FLOOKUP ls(strlit "value")=Some(quad a b c d)).
{ cbn[YapR List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Tr,Addr,Value in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
repeat split;reflexivity. }
destruct Scalars as(T&A&Q).
destruct(YdDp(set_locals ls(dec_clock s))t fp sp gas bank tr addr a b c d(ValWord m)C Sp Fp Ord Inputs T A Q Body)as(msg& [= <-] &_&_&Flag&_&Wide).
exists tr;split;[exact Flag|destruct Choice as[Z|Z];[auto|right;now rewrite<-Z]].
Qed.
End QJo.
Module Qads.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk Qos Qtj QaM QmC Qbr Qa5 Qbb Qax Qer QcZ Qlt Qt9.
Import alignment.
Import Qvh Qaa Qos QJ.
Import SourceSemantics Parameters.
Import QHb Qqz QHd Qab Qq8 QJo QiX.
Theorem YdDs {F}(s t:state 64 F)ev rec tail empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n ev<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymc s ->YiP site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YdDj s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qt9.child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YI3(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3x(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YPx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yl v ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Frame;intros i In Eq;apply Qa7.YdI in Eq; [cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YTT(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbH _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(YiP endc m);eapply YdDr;[exact Cv|exact(YdDq s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qads.
Module QzN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import Qap Qpy Qa7 QJ Qa2 QaM.
Definition open_mark(p:prog 64):=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition YdDt:=[strlit "cm";strlit "kind"].
Definition YdDu:=Yh guestFn_start_child.
Definition YeQ:=match prefix_target open_mark YdDt YdDu with Some target=>target|None=>panLang.Skip end.
Definition Y1O:=[Var Local(strlit "cm");Var Local(strlit "kind")]:list(exp 64).
Import QbX.
End QzN.
Module Qadt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN QaY.
Open Scope N_scope.
Import QU Qpy Qa7 QaA QJ Qa2 QaM QzN Qtj Qm9 QdS Qap QxP Qhw Qab.
Lemma YdDv {F} root(start s t:state 64 F)m ret:code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists entry pushed value,reached root start(Yh guestFn_start_child)entry/\ evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\ Yj t=Yj pushed/\Yj entry=Yj s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\ Yiz entry YfL/\ (forall n,Ya s(strlit "out_size")n ->Ya entry(strlit "out_size")n).
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(YrT _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(YdO _ _ _ _ _(YnG(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6m s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdDu,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros n Out;unfold Ya in Out.
match goal with Q:FLOOKUP(locals s)(strlit "out_size")=Some ?v|- _=>change(Some v=Some(ValWord n));congruence end.
Qed.
End Qadt.
Module Qadu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qam Qma Qhw QJ QzN Qaj Qa1 QaA QcL QAH.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdDw {F} root(start s t:state 64 F)msg ret:reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->Yiz s YfL ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start YeQ u/\evaluate(YeQ,u)=(Some(panSem.Return ret),last) /\ Yx u=Yx s/\Yx t=Yx last/\ Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\Yiz u(strlit "csnap"::YfL).
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Yf5,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(YdO Yf5 _ u last ret(fun a b x Bad=>YiM Yf5 eq_refl a b _ Bad)Body)as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcRl g q _ _ _ eq_refl Guard)as Pass end.
destruct(YPm _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfL List.map List.In]in In;intuition discriminate|exact Val].
Qed.
End Qadu.
Module QF1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN QaY.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qa7 QJ Qtj QaM Qaj.
Import alignment.
Import Qaf QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import QCU Qma QdS Qadt Qadu Qab QzN Qhw Qda MessageFields.
Theorem YdDx {F} root(start s t:state 64 F)m ret:code start=Yi ->Ya s(strlit "cm")m ->reached root start Qtj.launch_tail s ->evaluate(Qtj.launch_tail,s)=(Some(panSem.Return ret),t) ->exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yx en=Yx s/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\ reached root start YnP ready/\Yj ready=Yj opened/\Yiz ready(strlit "csnap"::YfL) /\ evaluate(YnP,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall.
Proof.
intros C0 Cm0 Site Exec;pose proof(YN _ _ C0 _ _ Site)as C;destruct(YdDv root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&_).
destruct(YdDw root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars).
assert(Cc:code caller=Yi)by(exact(YN _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y1O)YnP,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y1O)YnP)caller)in At.
destruct(YrT _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y1O p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y1O extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yae7 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yx caller=Yx s);exact(eq_trans Data(f_equal(@Yx _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|exact(eq_trans(f_equal(@Yx _)End)Exit)]]]].
Qed.
End QF1.
Module QLn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr Qbb.
Import alignment.
Import QHM Qac QY Qar Qbv Qco Qjj Qah Qg5 QjY QbQ QG QbP QJ.
Import SourceSemantics Parameters.
Import Quk Qae.
Import Qa4 Qc8 Qqk Qlr Qct Qbh Qbk QBp QI3 QdJ Qj1 QIZ ProtectedGlobal Qat Qa9 QcU.
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->forall off,off=168 \/off=176 ->w2n(load_table(memory s)ev off)+32<=scratchStart.
Proof.
intros(G& (h&Rows) &A&B).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&_).
assert(Bound:forall r,YaT s hp r ->w2n(Yo r)+88<=w2n hp).
{ intros r((Base&Width&Wide&Rep) &_);exact(proj2(proj2(YcE s hp _ _ _ _ Rep Base Wide _ _(or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite<-Pa;pose proof(Bound _ Ra)|rewrite<-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import QUA QiX Qq8 Qab Qaj Qads QF1.
Theorem YdDy input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en opened child,reached Ybn s(Yh guestFn_frame_open)en/\reached QG.entry_call start(Yh guestFn_frame_open)en/\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\w2n child+280<=w2n ev/\ YTv opened child 168 264/\YTv opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya9 opened child childrec) /\Ydk opened bs pl rows n bo arr tx log builder rootmsg fence first child a b/\ exists ready endcall rv,reached Ybn s Qhw.YnP ready/\Yj ready=Yj opened/\Qhw.Yiz ready(strlit "csnap"::Qhw.YfL) /\evaluate(Qhw.YnP,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yl ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Ymc s ->YiP ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdDs s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(YdDx Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:load_table(memory en)msg 152=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;unfold Yl in Addr;rewrite Addr;reflexivity. }
assert(B:load_table(memory en)msg 160=load_table(memory s)ev 176).
{ unfold load_table;rewrite Mem;unfold Yl in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbH _ _ _ _ Reach),(YbH _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yrz en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YXu en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yd0A input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M ltac:(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40) (Ybx en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(Yuv _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yx _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yl(Yj ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiP(Yj ready)msg);rewrite AF;change(YiP opened msg).
apply(YdDf site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbH _ _ _ _ LocalOpen),(YbH _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yx _)AF)as Frozen;change(Yx ready=Yx opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbU key _(YbM key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
apply(YdDc s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yn in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End QLn.
Module QMr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs QtL Qbv.
Definition YdDz {F}(s t:state 64 F)child:=load_table(memory t)child 168=load_table(memory s)child 168/\load_table(memory t)child 176=load_table(memory s)child 176.
End QMr.
Module Qoa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf QbI QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qfh Qmy QaV Qnw QnV Qaa Qhi QadS QuH Qes Qap Qa7 QMr.
Definition Yp3 {F}(s t:state 64 F)(ev:word 64):=forall addr,w2n ev+280<=w2n addr ->memory t addr=memory s addr.
Lemma YdE0(ev addr:word 64)off:w2n ev+280<=w2n addr ->off<280 ->addr<>(ev+n2w off)%w.
Proof. intros Low Small E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(pose proof(w2n_lt addr);lia);lia. Qed.
Lemma YdE1 {F}(s t:state 64 F)ev root:Yp3 s t ev ->YH root ->w2n ev+280<=w2n root ->YdDz s t root.
Proof.
intros High(_&Room&_)Order;change(w2n root+280<=2965299200)in Room;split;unfold Qbv.load_table;f_equal;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdE2 {F}(s t:state 64 F)f args p ls rt ev r:Ydz Yd3m f=true ->mapped s ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yp3 s t ev.
Proof.
intros Name M Ev Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&Look&_);rewrite(proj1 M)in Look.
pose proof(Yx9 _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Yd3l ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YDT p en ev _ _ addr(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)Check Away)as Safe.
exact(Yh0 p en addr(proj1 M)Safe(p,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
intros addr High;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply YdE0;lia.
Qed.
Lemma YdE3 {F}(s t:state 64 F)ev r:mapped s ->YF s ev ->YH ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yp3 s t ev.
Proof.
intros M Ev Fr Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YEV s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
exact(proj2(proj2(YGT s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YR8 s t tag exn(proj1 M)Run):memory t=memory s). }
intros addr High;apply Keep;apply YdE0;lia.
Qed.
Lemma YdE4 {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yp3 s t ev.
Proof.
intros M Fr Ev Stack Width Run Flow addr High.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hptr&Bottom&Floor&Ordered&Top).
assert(Free:YdBw ev addr)by(intros i[<-|[<-|[<-|[]]]];apply YdE0;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)addr ltac:(lia)Free).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qoa.
Module QL4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ QaM Qaj Qbb.
Import alignment.
Import Qbv Qaa QbQ QJ.
Import SourceSemantics Parameters.
Import Qae.
Import Qct Qbk QI3 QdJ ProtectedGlobal Qat Qa9.
Import QaG Qnk Qhw MessageFields.
Theorem YdE5 {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start YnP s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya9 s child rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first child a b ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yh guestFn_frame_start)en/\mapped en/\ Ya9 en child rec/\Ydk en bs pl rows n bo arr tx log builder msg fence first child a b/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap(Ev&Cur&Empty&Stack)G Keys Run.
destruct(YdAO root start s t rec ret Site M Cur Keys Run)as(en&last&out&R&Me&Gl&_&_&Keep&Body&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off&Size& ->);rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya9 en child rec).
{ split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&fp&top&Base&Height&Cap&Rest);exists base,sp,cap,fp,top.
unfold Yl in*;rewrite !Header by lia;rewrite Gl;auto. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
apply(YdDc s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yn in*;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbH _ _ _ _ R),(YbH _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold load_table;rewrite Header by lia;reflexivity.
- unfold load_table;rewrite Header by lia;reflexivity.
Qed.
End QL4.
Module QMx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr Qbb.
Import alignment.
Import Qac QY Qar Qbv Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import QdJ ProtectedGlobal Qat Qa9.
Import QLn QdE QL4 QUA Qq8 QiX.
Theorem YdE6 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybn s(Yh guestFn_frame_start)head/\ YH child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Ygl head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymc s ->YiP head(load_table(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo G Run.
destruct(YdDy input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo G Run)as(en&opened&child&_&_&Open&Active&Fr&SeparatedRanges&_&_& (cr&Low&Gap&Stack) &Rows&ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgQ opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YdE5 Ybn s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap St Gr Scalars Resumed)as(head&last&out&R&Map&S&Gout&Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_)))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:load_table(memory head)child 112=cm).
{ unfold load_table;rewrite HighHead.
- unfold Yl in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdDf ready head cm(w2n child)Room ltac:(lia));[rewrite(YbH _ _ _ _ R),(YbH _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End QMx.
Module Qadv.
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
Import QT QN Qa1 QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QdI Qab Qa2 QaA3 QaRa QsU Qiv.
Definition dispatch_guard:=match Yly with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Lemma YdE7 {F}(s t:state 64 F):code s=Yi ->evaluate(YcbX,s)=(None,t) ->Yx t=Yx s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[YcbX Yly prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,YbTC in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[[res|]z]eqn:Run in E;[destruct res|];try discriminate E.
destruct(_&&_)%bool in E;[|discriminate E].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval _ _)as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(If _ _ _,_))as[[o|]u]in E;try discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as<-;exact(YbTB entry z _ C Run).
Qed.
Lemma YdE8 {F}(s t:state 64 F):code s=Yi ->evaluate(dispatch_guard,s)=(None,t) ->Yx t=Yx s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[dispatch_guard Yly prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E.
- exact(YdE7 _ _ C E).
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
Theorem YdE9 {F}(s t:state 64 F):code s=Yi ->evaluate(Yly,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&_&Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>change(evaluate(Seq dispatch_guard Ycba,st)=(Some(panSem.Return(ValWord(n2w 0))),last))in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_guard,_))as[[res|]u]eqn:Guard in Run.
- injection Run as -> ->;assert(Return:forall st t':state 64 F,forall x,evaluate(dispatch_guard,st)=(Some(panSem.Return x),t') ->x=ValWord(n2w 1)).
{ apply(YPp Yap4(fun v=>v=ValWord(n2w 1))).
- intros e Q st x Eval;destruct e;try discriminate Q;apply bool_decide_spec in Q;subst;injection Eval;auto.
- reflexivity. }
discriminate(Return _ _ _ Guard).
- exact(eq_trans(Ycbb u last _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C)Run)(YdE8(set_var(strlit "ca")v s)u C Guard)).
Qed.
End Qadv.
Module QjX.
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
Import QT QN QU Qam QkO QbX QcL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QcO Qab Qa2 QA9.
Definition Yl3 {F}(s:state 64 F):=exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 32=panSem.Word(n2w 1).
Lemma YdEA {F}(s t:state 64 F):Yx t=Yx s ->Yl3 s ->Yl3 t.
Proof. intros Data(rec&R&V);assert(G:globals t=globals s)by exact(f_equal snd Data);assert(M:memory t=memory s)by exact(f_equal fst Data).
exists rec;unfold Yl;rewrite G,M;auto. Qed.
Lemma YdEB {F}(s:state 64 F):YVK s ->Yl3 s.
Proof.
unfold YVK,Ybc,YfP;cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate.
change(eval s(Ybc(strlit "cur_cont")32)=Some(ValWord(n2w 1)) ->Yl3 s) ||idtac.
intro LoadedValue;exists rec;split;[exact R|].
assert(A:eval s(YfP(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply YdQ;exact R).
assert(V:eval s(Ybc(strlit "cur_cont")32)=Some(ValWord(n2w 1))).
{ unfold Ybc;cbn[eval];rewrite A;cbn[eval extra.OPT_MMAP]in LoadedValue;exact LoadedValue. }
exact(YlY s _ _ _ A V).
Qed.
Lemma YdEC {F}(s t:state 64 F)ret:evaluate(Y8V,s)=(Some(panSem.Return ret),t) ->Yl3 t \/(Ya s(strlit "done")(n2w 0) /\Yx t=Yx s).
Proof.
intro E;cbv[Y8V Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "done"))as[[[w]| | ]|]eqn:D;try discriminate E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- right;split;[exact D|];cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as _<-;reflexivity.
- left;cbn[word_cmp ValWord]in E;assert(N:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite N in E;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(Store ?a ?v,s)]=>destruct(evaluate(Store a v,s))as[[o|]u]eqn:Write in E end.
+injection E as ->_;exfalso;lazymatch type of Write with evaluate(?p,_)=_=>exact(YiM p eq_refl _ _ _ Write)end.
+rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _<-|discriminate E].
assert(Cur:exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn[evaluate_body eval extra.OPT_MMAP]in Check.
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate Check;eexists;reflexivity. }
destruct Cur as(rec&R);destruct(YbT s u(YfP(strlit "cur_cont")32)(Const(n2w 1))_(n2w 1)(YdQ _ _ _ _ R)eq_refl Write)as(_&Cell&_).
destruct(Ybr _ _ _ _ Write)as(_&G);exists rec;split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G;exact R|exact Cell].
Qed.
End QjX.
Module QBw.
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
Import QT QN QU QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ QcO Qab Qa2 Qad3 QiX Qad5 Qadv QjX.
Theorem YdED {F}(s t:state 64 F)child msg ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=panSem.Word msg ->YiP s msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yl3 t \/Yx t=Yx s.
Proof.
intros M Ev Ptr Quiet Run.
destruct(Yd8n s t ret(proj1 M)Run)as(en&z&before&last&Frame&Ce&Path&Tail&End).
destruct(YdEC before last ret Tail)as[Marked|(Done&Fall)].
{ left;exact(YdEA last t End Marked). }
destruct Path as[(v&Body&Same&Result)|(err&handler&Body&Err&State&Ch&Catch)].
- right;unfold Ya in Done;rewrite Result in Done;injection Done as ->.
assert(Data:Yx en=Yx s)by exact(f_equal(@Yx F)Frame).
assert(Ev':FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:Yl en child 112=panSem.Word msg)by(change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:YiP en msg)by(change(YiP(Yj en)msg);rewrite Frame;exact Quiet).
destruct(Yd8k en z child msg(Some(panSem.Return(ValWord(n2w 0))))Ce Ev' P Q ltac:(discriminate)Body)as[(Bad&_)|(mid&out&Prefix&Key&Mid&Dispatch&Post)];[discriminate Bad|].
pose proof(YdE9 mid out(eq_trans(evaluate_code_invariant _ _ _ _ Prefix)Ce)Dispatch)as Pure.
exact(eq_trans End(eq_trans Fall(eq_trans Same(eq_trans Post(eq_trans Pure(eq_trans Mid Data)))))).
- left;apply(YdEA before t(eq_trans End Fall)).
apply(YdEB before);exact(Yaho handler before Ch Catch).
Qed.
Definition YdEE {F}(head s:state 64 F)msg:=Yd8u s msg \/ (YiP s msg/\ ~Yl3 head).
Theorem YdEF {F}(head s t:state 64 F)child msg ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=panSem.Word msg ->YdEE head s msg ->Yx head=Yx t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros M Ev Ptr[(Q&addr&Addr&Miss)|(Q&Active)]Same Run.
- exact(Yd8v s t child msg addr ret M Ev Ptr Q Addr Miss Run).
- destruct(YdED s t child msg ret M Ev Ptr Q Run)as[Marked|Pure];[exfalso;exact(Active(YdEA t head Same Marked))|exact Pure].
Qed.
End QBw.
Module QEt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QK4 QlI QaM QN QT QJ QgI Qap.
Open Scope N_scope.
Import QjM QfR QEh Qir.
Definition YdEG:list(varname*shape):= [(strlit "gas",One);(strlit "reservoir",One);(strlit "value",YhN);(strlit "caller",One); (strlit "to",One);(strlit "code_address",One);(strlit "transfer",One);(strlit "is_static",One); (strlit "in_start",One);(strlit "in_size",One);(strlit "out_start",One);(strlit "out_size",One); (strlit "code",One);(strlit "code_n",One);(strlit "disable_pre",One);(strlit "new_account_charged",One)].
Example generic_formals_lookup:FLOOKUP Yi(strlit "generic_call")=Some(YdEG,(Yh guestFn_generic_call,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdEH {F}(s:state 64 F)es vs n e v:extra.OPT_MMAP(eval s)es=Some vs ->List.nth_error es n=Some e ->eval s e=Some v ->List.nth_error vs n=Some v.
Proof.
revert vs n;induction es as[|h es IH];intros vs[|n]Run At V;try discriminate At;cbn[extra.OPT_MMAP]in Run;destruct(eval s h)as[x|]eqn:H;[|discriminate Run| |discriminate Run];destruct(extra.OPT_MMAP(eval s)es)as[xs|]eqn:T;try discriminate Run;injection Run as<-.
- injection At as ->;rewrite H in V;exact V.
- exact(IH xs n eq_refl At V).
Qed.
Lemma YdEI {F} op(s:state 64 F)vs p ls rt:op=244 \/op=250 ->extra.OPT_MMAP(eval s)(fst(Yls(YpE op)))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists tr addr a b c d size,FLOOKUP ls(strlit "transfer")=Some(ValWord tr) /\ FLOOKUP ls(strlit "code_address")=Some(ValWord addr) /\ FLOOKUP ls(strlit "value")=Some(quad a b c d) /\ FLOOKUP ls(strlit "out_size")=Some(ValWord size) /\ (tr=n2w 0 \/quad a b c d=YLQ).
Proof.
intros Op Eval L.
assert(Quiet:List.nth_error vs 6=Some(ValWord(n2w 0)) \/List.nth_error vs 2=Some YLQ).
{ destruct Op as[->| ->];[left|right];eapply YdEH;[exact Eval|reflexivity|reflexivity|exact Eval|reflexivity|reflexivity]. }
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdEG in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v5 as[[addr]| |];try discriminate ty5.
destruct v6 as[[tr]| |];try discriminate ty6.
destruct v11 as[[size]| |];try discriminate ty11.
destruct(YGR v2(eq_sym ty2))as(a&b&c&d& ->).
exists tr,addr,a,b,c,d,size;repeat split;try reflexivity.
destruct Quiet as[A|B].
- left;change(Some(ValWord tr)=Some(ValWord(n2w 0)))in A;injection A as H;exact H.
- right;change(Some(quad a b c d)=Some YLQ)in B;exact(f_equal(fun opt=>match opt with Some x=>x|None=>YLQ end)B).
Qed.
End QEt.
Module QGo.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qay QbM QSF.
Open Scope N_scope.
Import finite_map.
Import QN QJ.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import Qab QU.
Definition after_started:prog 64:=Seq(If(Cmp Equal(Var Local(strlit "started")) (panLang.Const(n2w 0))) (panLang.Call(Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)])panLang.Skip) (panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:Ya s(strlit "started")(n2w 1) ->evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E.
change(word_cmp Equal(n2w 1)(n2w 0:word 64))with false in E.
cbn[ValWord]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)%N in E;congruence.
Qed.
End QGo.
Module QSo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfh QZ Qaa Qak QbQ Qm7.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdJ Qoa QdE QaM Qg0 Qfh QUN QQ QQR QK4 Qon.
Theorem Y1I {F}(s t:state 64 F)key f args ev rec cost bs pl rows n bo arr tx log builder msg fence first a b:Ytk f=Some cost ->mapped s ->YH ev ->Ygl s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yzo s t key f args ->Ygl t ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yp3 s t ev/\globals t=globals s.
Proof.
intros Price M Fr((Ev&Cur&Empty&St) &G)(vs&p&ls&sh&val&z&Args&Look&Run& ->).
set(en:=set_locals ls(dec_clock s))in*.
change(Ygl(set_var key val(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yp3 s z ev/\globals z=globals s).
assert(Out:Yj(set_var key val(set_locals(locals s)z))=Yj z)by reflexivity.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Ytk in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YEV en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Read).
pose proof(proj1(YGT en z ev sp val Ev Read Run))as Gl.
split;[apply(YgQ z _ ev rec bs pl rows n bo arr tx log builder msg fence first a b Out);split|split;[exact(YdE3 en z ev _ M Ev Fr Run Logic.I)|exact Gl]].
+split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|exact(Yd9P en z ev _ M Fr Ev St Run Logic.I)]]].
+exact(YdBv en z ev _ bs pl rows n bo arr tx log builder msg fence first a b M Ev Fr(Ynt s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl G)Run Logic.I).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy en z ev val(proj1 M)Ev ltac:(lia)Run)as(Gl&Mem).
assert(Header:forall i,i<=232 ->Yl z ev i=Yl s ev i)by(intros;unfold Yl;apply Mem;left;rewrite Yq by lia;lia).
split;[apply(YgQ z _ ev rec bs pl rows n bo arr tx log builder msg fence first a b Out);split|split;[intros addr H;apply Mem;right;lia|exact Gl]].
+split;[unfold YF;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base&sp&cap&fp&top&P&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
+pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YAQ s z bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
*intros;rewrite Gl;reflexivity.
*intros addr H;apply Mem;left;pose proof(proj1 Fr);lia.
*intros off[->| ->];apply Header;lia.
Qed.
End QSo.
Module QMs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa QdE QaM QQ QQR QK4 Qon QSo Qax Qer.
Theorem YdEJ {F} fuel p root(start s t:state 64 F)ev rec ret tail n bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->Ygl s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Ygl u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fr Live Site Run.
Ltac Y0L Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[intros addr _;reflexivity|reflexivity]]]]].
- Y0L Scan s t.
- destruct p;try solve[Y0L Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|Y0L Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(Y1I s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fr New At Body)as(u&fin&Reach&Eval&Data&Group&High&Gend).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Group|]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|exact(eq_trans Gend Gl)].
Qed.
End QMs.
Module QKr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab Qaq.
Fixpoint fallthrough_check(leaf:prog 64->bool)(allow:funname->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b|If _ a b=>fallthrough_check leaf allow a&&fallthrough_check leaf allow b|Dec _ _ _ q=>fallthrough_check leaf allow q|DecCall _ _ f _ q=>allow f&&fallthrough_check leaf allow q|Call(Some(None,None))f _=>allow f|_=>false end.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Definition YdEK p:=forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Definition YdEL site f args:=forall x b ls rt rv t,reached root start site x ->P x ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,Yj y=Yj x ->P x ->P y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Hypothesis leaves:forall q,leaf q=true ->YdEK q.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdEL site f args.
Theorem YdEM p:fallthrough_check leaf allow p=true ->YdEK p.
Proof.
induction p;cbn[fallthrough_check];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _;apply leaves;exact H|]end;try discriminate.
- intros Check x t R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply(IHp Check en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply(IHp2 B z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x w V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as<-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
- intros Check x t R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply(IHp Check en u At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End preservation.
End QKr.
Module Qqq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM Qaj QmC.
Import alignment.
Import Qar QJ.
Import SourceSemantics Parameters.
Import Qct QdJ Qb2 ProtectedGlobal Qat Qa9.
Import QmL Qab Qaj QMs QaM.
Definition Ygs {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=YZ s/\child_arena s rec/\Ya9 s ev rec/\Ybi s ev msg/\ Ykw s bs pl rows n bo arr tx log builder msg fence first root.
Lemma Ype {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B((h&f&top&Ptr&Ord) &Ar&St&Link&a&b&G).
pose proof(f_equal snd E:globals t=globals s)as Gl;split;[exists h,f,top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in*;now rewrite Gl|split;[exact(YiU s t ev rec E St)|split;[exact(YoC s t ev msg(f_equal fst E)Link)|]]].
exists a,b;exact(Ynt s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G).
Qed.
End Qqq.
Module Qadw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QaZ QJ QaM QmC.
Import alignment.
Import Qar Qbv Qaa QbQ QJ.
Import SourceSemantics Parameters.
Import QdJ Qb2 ProtectedGlobal Qat Qa9.
Import Qoa Qab QMs QaM QaG Qka Qqq Qaa.
Theorem YdEN {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,(forall i,List.In i[32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Fr Order Gl Dom End Mem((hp&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (La&Lb) &a&b&G).
assert(Fields:forall off,List.In off[8;16;168;176;232] ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off H;apply Mem;intros i I E;apply Qa7.YdI in E;cbn in H,I;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
{ intros addr H;apply Mem;intros i I;apply Yrv;try exact Fe;cbn in I;intuition lia. }
assert(Root:forall off,off=168 \/off=176 ->Yl t root off=Yl s root off).
{ intros off I;destruct Order as[->|Above];[apply Fields;cbn;intuition congruence|].
unfold Yl;apply Mem;intros i J;apply YdE0;[pose proof(proj1(proj2 Fr))as Roof;change(w2n root+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|cbn in J;intuition lia]. }
assert(New:Ydk t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption;intros;now rewrite Gl. }
split;[exists hp,fp,top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|split;[unfold child_arena in*;now rewrite Gl|split]].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&f&upper&B&S&C&More);exists base,sp,cap,f,upper;unfold Yl in*;rewrite !Fields by(cbn;intuition congruence);rewrite Gl;repeat split;tauto||lia.
- split;[|exists a,b;exact New].
destruct G as(_& (h&A&B&_) & (L&R));destruct New as(_& (h' &A' &B' &_) & (L' &R')).
assert(W:forall off,off=168 \/off=176 ->load_table(memory t)ev off=load_table(memory s)ev off)by(intros off I;unfold load_table;rewrite Fields by(cbn;intuition congruence);reflexivity).
unfold Ybi;rewrite !W by auto;split;congruence.
Qed.
End Qadw.
Module QJp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy QaO QaK Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM Qqq Qcf QaK Qadw Qbf Qdx Qbo.
Definition YdEO(p:prog 64):=(match p with panLang.Store a e=>YwN[32;64;72;184]a e|_=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition YdEP:=List.map strlit["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition YdEQ f:=Ydz YdEP f||arithmetic_reader 12 f.
Import QJ.
Lemma setup_store_step {F}(s t:state 64 F)a e r ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->YwN[32;64;72;184]a e=true ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->YaX r ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Sep Slot P Run Flow;pose proof Run as E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[addr]| |]|]eqn:A, (eval s e)as[v|]eqn:V;try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _)eqn:S in E;injection E as<- <-;[|contradiction].
destruct(YB8 _ _ _ s ev addr v Slot(proj1(proj1(proj2(proj2 P))))A V)as(i&scalar&J& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YdEN s _ ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(proj2(Ybr _ _ _ _ Run))D B);[|exact P].
intros x H;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));exact(H i J).
Qed.
End QJp.
Module QWN.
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
Import Qbe QT QU QaA Qap QN Qam Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1 Qa7 Qum QaY.
Lemma YdER {F} (s t:state 64 F)f args tail ret:evaluate(Seq(Call(Some(None,None))f args)tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros E;destruct(YdO(Call(Some(None,None))f args)tail s t ret(YnG(Call(Some(None,None))f args)eq_refl)E)as(u&R&T).
exists u;split;[exact(Yil _ _ _ _ R)|exact T].
Qed.
Theorem YdES {F}(s t:state 64 F)child ret:FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yh guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->ret=ValWord(child+n2w 240)%w.
Proof.
intros Ev Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Base&Body& ->).
change(eval s(YfP(strlit "ev")240)=Some v)in Base;rewrite(YdQ s _ child 240 Ev)in Base;injection Base as<-.
destruct(YdER _ _ _ _ _ _ Body)as(u&U&R1).
destruct(YdER _ _ _ _ _ _ R1)as(v&V&R2).
destruct(YdER _ _ _ _ _ _ R2)as(w&W&End).
assert(A:Ya w(strlit "a")(child+n2w 240)%w).
{ unfold Ya;rewrite W,V,U;apply YaS. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite A in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate End].
Qed.
End QWN.
Module QCO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qak.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qoa QdE Qft QaM QQ QQR QK4 Qon QSo Qax Qer QWN Qbg.
Section OperandTracking.
Variable operand_name:mlstring.
Definition YdET(bound:bool)k f:=if decide(k=operand_name)then bool_decide(f=strlit "to_address_masked")else bound.
Fixpoint scanned_to fuel(p:prog 64) (bound:bool):bool:=match fuel,p with|S k,DecCall name _ f _ rest=>match Ytk f with Some _=>scanned_to k rest(YdET bound name f)|None=>bound end|_,_=>bound end.
Lemma YdEU {F}(s mid:state 64 F)ev bound k f args:mapped s ->YF s ev ->Yzo s mid k f args -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->YdET bound k f=true ->Ya mid operand_name(ev+n2w 240)%w.
Proof.
intros M Ev(vs&p&ls&rt&val&z&_&L&Call& ->)Prev.
unfold YdET;destruct(decide _)as[->|Other].
- unfold bool_decide;destruct(decide _)as[->|D];[intros _|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
pose proof(YdES(set_locals ls(dec_clock s))z ev val Ev Call)as ->;apply YaS.
- intro B;apply Yat;[exact Other|exact(Prev B)].
Qed.
Theorem YdEV {F} fuel p root(start s t:state 64 F)ev rec ret tail n(bound:bool)bs pl rows count bo arr tx log builder msg fence first a b:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->Ygl s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s -> (bound=true ->Ya s operand_name(ev+n2w 240)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ Ygl u ev rec bs pl rows count bo arr tx log builder msg fence first a b/\Yp3 s u ev/\globals u=globals s/\(scanned_to fuel p bound=true ->Ya u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Live Site Prev Run.
Ltac Y0L Scan s t:=injection Scan as<- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]].
- Y0L Scan s t.
- destruct p;try solve[Y0L Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scanned_to];cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|Y0L Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,body,ls,rt,val,z;auto)end.
destruct(Y1I s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New&Hi&Gl).
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
pose proof(YdEU s mid ev bound _ f _ M(proj1(proj1 Live))Bind Prev)as NextTo.
destruct(IH rest mid last q consumed _ Next Mid Fr New At NextTo Body)as(u&fin&Reach&Eval&Data&Group&High&Gend&To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Group|]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.
End OperandTracking.
Definition YhS(op:N):=if((op=?242)||(op=?244))%bool then strlit "code_address0" else strlit "to".
Example call_operands_track_to:forall op,op=241 \/op=242 \/op=244 \/op=250 ->scanned_to(YhS op)8(Yh(Yax op))false=true.
Proof. intros op[->|[->|[->| ->]]];vm_compute;reflexivity. Qed.
End QCO.
Module Qadx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QK4 Qaf QaM Qag Qcu QN QT QJ QgI Qap.
Open Scope N_scope.
Import QaMs Qa2 Q9i QFM Qav QcI ProtectedGlobal Qa4.
Import asm.
Import panLang.
Import Q4m Qam Q9i QaMt Qbf.
Theorem YdEW {F}(s:state 64 F)ev addr:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->addr<>(ev+n2w 32)%w ->YfJ YcOM s addr.
Proof.
intros C Ev Away;destruct expansion_cost_shape as(Body&Scalar&Globals).
apply(YbRs YcOP(fun _ _=>false)YcOO _ _ _ Body).
- intros p u f args b ls rt At _ Pure En;pose proof(YN _ _ C _ _ At)as Cu.
pose proof(YeI Y4U YcOO cost_readers_closed u f args b ls rt Cu En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaR Y4U YcOO cost_readers_closed _(set_locals ls(dec_clock u))_ st Cu Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V;apply YcOQ in Ok;subst a.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ C Globals At))as G.
rewrite(YdQ u _ ev 32(eq_trans G Ev))in D;injection D as<-.
destruct(YNs Y4U YcOO cost_readers_closed YcOM FEMPTY Scalar s u _ e C ltac:(intros k sh Bad;discriminate Bad)At eq_refl v V)as(w& ->).
split;[exact Away|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.
Lemma YdEX {F}(s t:state 64 F)p r: (p=YcOM \/p=Yh guestFn_charge_gas) ->code s=Yi ->evaluate(p,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C Run;apply fmap_eq_flookup;intro k.
assert(Env:@global_env k F(arithmetic_reader 12)).
{ intros f H vs body ls rt L x y q Code Exec;pose proof(Yb3 12 f H vs body ls rt L x y q Code Exec)as E;now rewrite(f_equal snd E:globals y=globals x). }
assert(Static:call_global_check k(arithmetic_reader 12)p=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YbU k _ Env p Static s t r C Run).
Qed.
End Qadx.
Module Qady.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qak.
Import alignment.
Import Qac QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QbK QcI Qadx QaMt Qadw QbI Qcf.
Theorem YdEY {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) -> (f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->YcR(Yo5 op)s(fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs&_&Look&_).
set(en:=set_locals ls(dec_clock u))in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=YcOM \/body=Yh guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look).
- left;assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
exact(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(YdEN u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep(YdEX en t body r B(proj1 Mu)Run)Dom End);[|exact Live].
intros addr Away;assert(Safe:YfJ body en addr).
{ destruct B as[->| ->].
- apply(YdEW en ev addr(proj1 Mu)Ev);apply Away;cbn;auto.
- apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 Mu)Ev(YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl).
intros i[<-|[<-|[]]];apply Away;cbn;auto. }
exact(Yh0 body en addr(proj1 Mu)Safe(body,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 Mu)Enter)r t Run).
Qed.
End Qady.
Module Q1Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI Qag QbY Qab Qbi Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import QbE Qdq QaD.
Import QaJ Qbh Qcf Qhl ProtectedGlobal Qag.
Definition delete_family:=Ydz(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qag.entry_ok k delete_family)(functions guestAst) &&keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed&Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import Q2n QIc QYY Qdr.
Theorem YdEZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->YeB s tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot M T Empty V Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yo r))by(congruence).
assert(ER:YeB s(Yo r))by(congruence).
destruct(Yd4u s t hp r value ret Ready ER M Arg V Run)as(Glob& (B&Wi&Wide&Contents) &Linked).
pose proof(Yd5k s t hp r value ret Ready ER M Arg V Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Yd5l s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept&W).
assert(High:forall a,w2n Yy<=w2n a ->memory t a=memory s a).
{ intros a Big;apply(Writes a 8 a);[|unfold YD;lia].
apply(proj1(YfV(fun b len=>b=a/\len=8)r));[|exact(conj eq_refl eq_refl)].
intros b len c width[-> ->]Seg;right.
destruct Ready as(Base&Width&Step&Rep);destruct(YcE s hp _ _ _ _ Rep Base Step c width Seg)as(_&_&End);lia. }
split;[|exact(conj W High)];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Glob;exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite Glob;exact Bs|split;[rewrite Glob;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*exact(conj Kept(conj Unique Bounds)).
Qed.
End Q1Q.
Module Qadz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM QmC.
Import alignment.
Import Qar Qbv Qco Qaa QbQ QJ.
Import SourceSemantics Parameters.
Import QBp QjU Qb2 ProtectedGlobal Qa9.
Import Qab QMs QaM QKr Qqq QIc QYY Q1Q Qhl Qfu QaT Qdr Qat Qau QaG.
Theorem YdEa {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YeB s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Zero Tab Val Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybx).
pose proof(YdEZ s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New&Regions&High).
rewrite<-Addr in Zero,Tab;destruct(Yd4u s t hp a value ret(proj1 Ra)Zero M Tab Val Run)as(Gl&RaT).
pose proof(Yd5k s t hp a value ret(proj1 Ra)Zero M Tab Val Run)as SeparatedRanges.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(Yfc s t hp b Rb D Byte(fun base len addr Seg=>SeparatedRanges base len addr(proj1(YfV _ _)Apart base len Seg)))as RbT.
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&End&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
split;[exists hp0,fp,top;split;[unfold YaH in*;now rewrite Gl|exact Ord]|split;[unfold child_arena in*;now rewrite Gl|split]].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yl in*;rewrite !(Word ev EvFr)by lia;rewrite Gl;auto 8.
- split;[unfold Ybi,load_table in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+exists hp;unfold YfF,load_table;rewrite !(Word root Fr)by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+unfold Ybi,load_table in*;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qadz.
Module Qae0.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 Qap Qbe QgI Qab.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QEe QcU QIc Qhg Q2u Q1P.
Definition YdEb {F}(s:state 64 F)(tab:word 64):=Yl s tab 72<>Word(n2w 0) \/Yl s tab 64<>Yl s tab 80.
Theorem YdEc {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaT s hp r ->YdEb s tab ->YBZ tab(array_order a)(Yde a)key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r.
Proof.
intros a tab size(Ready&Shape)Space Sep Fit M T K V Run.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)];[exact(proj2(Yd4u s t hp r value ret Ready Empty M T V Run))|].
set(cap:=Yde a).
assert(Spare:~(slots=[] /\w2n frontier=cap)).
{ intros(-> &Full);pose proof(proj1(proj2 Row))as Head.
pose proof(proj2(Head 72(n2w 0) (or_introl eq_refl)))as Free.
pose proof(proj2(Head 64 frontier(or_intror(or_introl eq_refl))))as Next.
pose proof(proj2(Head 80(n2w cap) (or_intror(or_intror(or_introl eq_refl)))))as Cap.
destruct Space as[No|No];apply No;[exact Free|unfold tab;rewrite Next,Cap,<-Full;now rewrite n2w_w2n]. }
pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd5X s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep Fit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qae0.
Module QsA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import Qa4 ProtectedGlobal Qa9.
Import Qab QMs QaM QKr Qad Qhl QaT Qat QjR.
Definition Yx7:=List.map strlit["bs";"ts";"frame_mem_ptr";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Example setter_layout_check:forallb(fun k=>call_global_check k(preserves_key k 8)(Yh guestFn_htab_set))Yx7=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YqA {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall k,List.In k Yx7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy.
Proof.
intros M Hp Al Cap Run;split.
- intros k In;exact(YbU k _(YbM k 8)_((proj1(forallb_forall _ _))setter_layout_check k In)s t _(proj1 M)Run).
- destruct(YIQ(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap)))Run Logic.I)as(stop&H&Bounds).
destruct(Y2t s t _ M(ex_intro _ hp(conj Hp Al))Run Logic.I)as(h&A&B).
rewrite H in A;injection A as<-;exists stop;auto.
Qed.
End QsA.
Module Qae1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QaJ Qpl QgR QaQ Qbh.
Theorem YdEd {F}(s t:state 64 F)hp stop owns prefix r suffix:let members:=prefix++r::suffix in Ydn s hp owns members ->List.NoDup(map Yo members) ->w2n hp<=w2n stop ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,88<=w2n b/\24<=n/\w2n b+n<=w2n hp ->YoY b n(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD b n a ->memory t a=memory s a) ->Y0I t stop(Yo r)(Yaw r)(table_stride r)(table_arrays_at r) ->Ydn t stop owns members/\ forall b n a,owns b n ->YD b n a ->memory t a=memory s a.
Proof.
intros members(Items&Pairs)Unique Le Bounds Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yo r<>Yo q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo prefix)(map Yo suffix)(Yo r)Unique);rewrite<-map_app,Eq;apply in_map;exact InRest. }
apply(Ymt s t hp stop _ _ _(table_lanes q)_ Rep Le Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(YcE s hp _ _ _ _ Rep Base Wide b n Seg)|exact(proj1(YfV _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(Bounds b n O)|exact(proj1(YfV _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qae1.
Module QEE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qad Qhl QaD QaT Qat Qau Qbm Qdq QbE QaJ Qae1 QcF Qa0 Qbi Qa9.
Theorem YdEe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Ybl s hp r ->Ybl t stop r ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoY base bytes(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD base bytes addr ->memory t addr=memory s addr) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Yba;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdEd s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes(proj2(proj2(proj2 New))))as(Kept&W).
split;[|exact W];rewrite<-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QEE.
Module Qae2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QaJ Qpl QaQ Qbh Q3R QuP.
Theorem YdEf {F}(s t:state 64 F)hp stop owns prefix r suffix ns ord:let members:=prefix++r::suffix in let moved:=relocated_row r hp ns ord in Ydn s hp owns members ->List.NoDup(map Yo members) ->w2n hp<=w2n stop ->(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,88<=w2n b/\24<=n/\w2n b+n<=w2n hp ->YoY b n(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD b n a ->memory t a=memory s a) ->Ybl t stop moved ->Ydn t stop owns(prefix++moved::suffix) /\ forall b n a,owns b n ->YD b n a ->memory t a=memory s a.
Proof.
intros members moved(Items&Pairs)Unique Le Bounds Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
assert(Old:forall q,List.In q(prefix++suffix) ->List.In q members/\Yo r<>Yo q).
{ intros q Q;split.
- unfold members;apply in_app_or in Q as[L|S];apply in_or_app;auto;right;right;exact S.
- intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo prefix)(map Yo suffix)(Yo r)Unique);rewrite<-map_app,Eq;apply in_map;exact Q. }
assert(Class:forall q,List.In q(prefix++moved::suffix) ->q=moved \/List.In q(prefix++suffix)).
{ intros q Q;apply in_app_or in Q as[L|[E|S]];[right;apply in_or_app;auto|auto|right;apply in_or_app;auto]. }
assert(Transport:forall(P:word 64->N->Prop),Yau P r -> (forall b n,P b n ->w2n b+n<=w2n hp) ->Yau P moved).
{ intros P Apart Upper b n c k B Seg;apply(Yd61 t r hp ns ord stop b n New(Upper b n B));[apply(Apart b n _ _ B);left;auto|exact(conj eq_refl eq_refl)|exact Seg]. }
assert(Peer:forall q,List.In q(prefix++suffix) ->Yau(YV q)moved).
{ intros q Q;destruct(Old q Q)as[I D];apply Transport;[exact(Pairs r q R I D)|].
destruct(Items q I)as((Base&Width&Wide&Rep) &_);intros b n S;exact(proj2(proj2(YcE s hp _ _ _ _ Rep Base Wide b n S))). }
split.
- split.
+intros q Q;destruct(Class q Q)as[->|Rest].
*split;[exact New|apply Transport;[exact(proj2(Items r R))|intros b n O;exact(proj2(proj2(Bounds b n O)))] ].
*destruct(Old q Rest)as[I D];destruct(Items q I)as((Base&Width&Wide&Rep) &Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp stop _ _ _(table_lanes q)_ Rep Le Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(YcE s hp _ _ _ _ Rep Base Wide b n Seg)|exact(proj1(YfV _ _)(Pairs r q R I D)b n Seg)|exact Cell].
+intros a b A B D;destruct(Class a A)as[->|I],(Class b B)as[->|J];[congruence|apply Peer;assumption|apply YCx,Peer;assumption|exact(Pairs a b(proj1(Old a I))(proj1(Old b J))D)].
- intros b n a O Cell;apply(Writes b n a);[exact(Bounds b n O)|exact(proj1(YfV _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qae2.
Module QMX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qad Qhl QaD QaT Qat Qau Qbm Qdq QbE QaJ QcF Qa0 Qbi Qa9 QuP Qae2.
Definition YdEg r hp ns ord q:=if classical_dec(Yo q=Yo r)then relocated_row q hp ns ord else q.
Lemma YdEh r hp ns ord q:Yo(YdEg r hp ns ord q)=Yo q.
Proof. unfold YdEg;destruct(classical_dec _);reflexivity. Qed.
Lemma YdEi {F}(s:state 64 F)b rows members r hp ns ord:List.Forall2(YaU s b)rows members ->List.Forall2(YaU s b)rows(map(YdEg r hp ns ord)members).
Proof. intro H;induction H;cbn[map];constructor;auto.
unfold YdEg;destruct(classical_dec _);exact H.
Qed.
Theorem YdEj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->Ybl s hp r ->Ybl t stop(relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoY base bytes(Yo r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(table_stride r) ->YD base bytes addr ->memory t addr=memory s addr) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot Hp Ptr Ast(Le&Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&actual&post&ListEq&Bind);pose proof Bind as((_&Field) &Sz&Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Yba;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdEf s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept&W).
split;[|exact W].
set(move:=YdEg r hp ns ord).
assert(Fixed:forall l,~List.In(Yo r)(map Yo l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,YdEg;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(Yo r)(map Yo pre++map Yo post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite(Fixed pre),(Fixed post)by(intro I;apply No;apply in_or_app;auto).
unfold move,YdEg;destruct(classical_dec _)as[_|D];congruence. }
rewrite<-Changed,!map_app in Kept;rewrite<-ListEq in Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Ypp s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply YdEi;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(YjB _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply YdEi;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply YdEi;exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Kept|split;[rewrite<-!map_app,map_map;change(List.NoDup(map(fun q=>Yo(move q))((old++fresh)++warm)));replace(map(fun q=>Yo(move q))((old++fresh)++warm))with(map Yo((old++fresh)++warm))by(apply map_ext;intro q;symmetry;apply YdEh);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QMX.
Module Qae3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab QdH.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import QU Qd1 QQ Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QpR QlA QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ Qaa QpR QeE QdQ QaE2 Q8N Q4a Q30 QaE4 QaE5 QaE6 QaCI QnD QnW QaB0 Q7T.
Import QaDo QaNA QcH QaQ.
Definition YdEk tab heap key size:=Yblq tab heap key size \/ (w2n Yy<=w2n key/\w2n key+size<=dimword 64).
Lemma YdEl {F}(s t:state 64 F)tab heap cap stride next ret key size d:code s=Yi ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->Yjl cap stride ->YjV cap stride ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->YdEk tab heap key size ->w2n d/8<size ->Ydj t key d=Ydj s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run[Foot|(High&Bound)]J.
- exact(Ybls s t tab heap cap stride next ret key size d C T Head Hp Room Limit Small Fit Large Run Foot J).
- unfold Ydj;f_equal;apply(YbYn _ _ _ _ _ Run).
assert(Above:w2n Yy<=w2n(byte_align(byte_offset key(w2n d/8)))).
{ rewrite(YoW key size _)by assumption;change(2952790016<=w2n key)in High;change(2952790016<=(w2n key+w2n d/8)/8*8);lia. }
apply(YcQG s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run _(or_intror Above)).
intros off O E;apply(f_equal w2n)in E;unfold YIr in O;rewrite Yq in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem YdEm {F}(s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YdEk tab heap key size ->live n ->w2n d<w2n bits ->YWu s old bits live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists ns ord,YdN t tab heap ns ord count size stride(2*cap) /\ YLD t tab ns ord root(n2w size)pos nl(2*cap)live tag/\ insertion_parent live tag(Ymz t ns)root d p n/\ YWu t ns bits live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(Ybll s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run)as(_&ns&ord&Lay2&Stage2&Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R&KeyLow&KeyEnd&_&Width&_&_&Ks&Ns&_&Os).
pose proof R as(HLow&NR&OR);pose proof Stage as(_& (Tree&_&Bounds&_) &_);pose proof Stage2 as(_& (Tree2&_) &_).
destruct(Yblj s t tab heap old order idx cap stride ret(proj1 M)R(proj2 Ns)(proj2 Os)T Head Hp Lim An Ao End(proj1 Grow)Fit Large Run)as(moved&ord2&Ptr&_&_&_&_&_&_&Copy&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_& (_&Ptr2) &_);rewrite Ptr2 in Ptr;injection Ptr as<-.
assert(Keys:=Yblp s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia)Lim Ak Ah(proj2 Ks) (proj1 Grow)Fit Large Run).
assert(SmallBits:w2n bits<=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(Yblm s t old ns bits live tag(fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride)n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold Ylv;destruct b;f_equal;[pose proof(Copy i 2(Bounds i V)ltac:(lia))as E|pose proof(Copy i 1(Bounds i V)ltac:(lia))as E];cbn in E;rewrite E;reflexivity.
- intros i q[V| ->]B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(YdEl s t tab heap cap stride idx ret key size d(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End Qae3.
Module Qae4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab Qax QdH.
Import asm.
Import QmZ Qbg QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qd1 Qae QiF Qad Qa7 Qbe QpR.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QeE Qr4 QdQ Q8N Q4a Q30 QTh QaCL Q6U QaCI QnD.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QAI QRn Q55 QQl QcH QhM QaE7 QHF Qae3.
Definition YdEn tab heap key size:= (Yblq tab heap key size/\w2n key+size<=w2n heap) \/ (w2n Yy<=w2n key/\w2n key+size<=dimword 64).
Lemma YdEo tab heap key size:YdEn tab heap key size ->YdEk tab heap key size/\w2n key+size<=dimword 64.
Proof. intros[[Q End]|[High Fit]];unfold YdEk;pose proof(w2n_lt heap);tauto||intuition lia. Qed.
Lemma YdEp tab heap nodes ord cap stride key size:YdEn tab heap key size ->Ynf tab nodes ord cap ->w2n heap+(cap+1)*stride<=w2n nodes ->YSK tab heap nodes ord cap stride key size.
Proof.
intros[[Q End]|[High Fit]](Header&NEnd&OEnd)Keys.
- split;[left;exact End|intros a J];destruct(Q a J)as(B&H).
split;[exact H|split;[left;exact B|split;left;lia]].
- split;[right;lia|]. intros a(j&J& ->).
unfold Yxq;rewrite(YoW key size _)by assumption.
change(2952790016<=w2n key)in High;change(w2n ord+(cap+1)*8<=2952790016)in OEnd;repeat split;right;lia.
Qed.
Theorem YdEq {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YdEn tab heap key size ->live n ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YWu s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YbcM t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\w2n heap+(2*cap+1)*stride<=w2n nodes/\YWu t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdEm entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB(proj1(YdEo _ _ _ _ Foot))Sub Small Facts Call)as(nodes&ord&Layout2&Stage2&Parent&Moved).
destruct(YacC entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp ltac:(pose proof(proj1 Layout)as(G0&G1&G2);lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Call)as(-> &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(Y1N pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
pose proof Layout2 as(_&_&Room&_&Width&_).
destruct(Yblw pre fin tab heap nodes ord size stride(2*cap)root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia)Sub Small Moved Room Width(YdEp _ _ _ _ _ _ _ _ Foot(proj1 Layout2)Room) (proj2(YdEo _ _ _ _ Foot)) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done&Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.
Theorem YdEr {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdN s tab keys old order count size stride cap ->YLD s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Ymz s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yjl cap stride ->YjV cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->YdEn tab heap key size ->Ya s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->YWu s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Ywt t tab nodes ord(Yrn p idx root)size count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Key Small Facts Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdEq entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call)as(-> &ns&ord&Ready&AllKeys& (Located&Leaf&Part&Prefix&Opp) &Query&NewBit&Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Ready as((Range&BoundI&CPos&Low&KeyRoom&Size&_) &_).
exists ns,ord;change(Ywt fin tab ns ord(Yrn p idx root)size count(2*cap)(Ylh live idx nl)(YmI tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(Yblx pre fin tab heap ns ord root size stride pos idx nl n p d(2*cap)live tag key witness side ret Ready NZ ltac:(lia)ltac:(lia)Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_&_&_&_&Width&_);exact Width.
- exact(YdEp _ _ _ _ _ _ _ _ Foot Range AllKeys).
- exact(proj2(YdEo _ _ _ _ Foot)).
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- apply Yat;[discriminate|exact Key].
- apply Yat;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qae4.
Module Qae5.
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
Import QT QU QN Qax Qd1 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad Qa7 Qbg QaZ Qap Qbe QgI QeE QpR QAI Qfg QdH.
Import QlW Q6R QaBK QaAe QCx QdQ QaBL QRn Q55 QoS Q4a Q30.
Import alignment.
Import Parameters.
Import Q8N QaCI QnD QnW QQl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8B QaBh Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhM QaE7 Qae4.
Definition YdEs tab heap keys nodes ord cap stride key size:=YdEn tab heap key size/\YSK tab keys nodes ord cap stride key size.
Theorem YdEt {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdEs tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Ywt t tab ns ord(Yrn p ni root)size count(2*cap)(Ylh live ni next)(YmI tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay(Ranges&_&_&_&_&_&Root&Tree&Index)Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbXL entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(Yba7 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb6 nodes i(n2w off))=memory s(Yb6 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YLx pre nodes root bits cap live tag).
{ apply(Y4g s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Ymz pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Ymz,YfZ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YLD pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(Yba8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(Ybly entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value(ValWord next)Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier(proj2 Sep) (proj2(YdEo _ _ _ _(proj1 Sep)))M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
assert(Fits:Yjl cap stride/\YjV cap stride).
{ unfold Yjl,YjV;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
exact(YdEr pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret(YI _ _ _ _ Call M)ltac:(destruct Ranges as(_&NR&_);lia)Layout Stage Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim An Ao End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict(proj1 Fits)(proj2 Fits)Str Ak Ah KB(proj1 Sep)ltac:(apply Yat;[discriminate|exact K])ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))KF Tail).
Qed.
End Qae5.
Module Qae6.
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
Import QT QU QN Qax Qd1 QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI QeE QpR QAI Qe6 QaL QdH.
Import Q6R QdQ QRn Q55 Q4a Q30.
Import alignment.
Import Parameters.
Import QaCI QnD QnW QQl QeE QpR QFG QaEJ QaaU Q1I QaaV QaaZ QaaA QaCG Qeg Qae5.
Theorem YdEu {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YzU s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Ymz s nodes)root d p n ->w2n d<w2n(tag n) ->YEQ s nodes bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdEs tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Y71 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(YdEt s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YbmL s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Fits:Yjl cap stride/\YjV cap stride).
{ unfold Yjl,YjV;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(Yd1M s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_&NR&_);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1&od1&J).
pose proof(proj1 J)as(_&_&_&_& [_ NP] & [_ OP] &_).
rewrite NPtr in NP;injection NP as<-;rewrite OPtr in OP;injection OP as<-.
exists nodes2,order2;split;[exact Layout|exists(Yrn p ni root),(Ylh live ni next),(YmI tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
Import QaBk Q8B QnW QaBh QBn Qab QaCI QQl QaBo QnD QFG QaCc QaEI Qox QaEJ QaaV Q1I.
Theorem YdEv {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YzU s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdEs tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->exists ns ord,Y71 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YQ8 t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbbE s t YjD nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 nodes T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Y71 fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(YdEu u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yn(Yj u)heap)|change(YdN(Yj u)tab keys nodes order pos size stride cap)|change(YzU(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydd(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Ymz(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YEQ(Yj u)nodes bits live tag stored i leaf d side)|change(Ydj(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YQ8 fin tab(2*cap)).
{ apply(YbmK u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yn(Yj u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yj u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YQ8(Yj t)tab(2*cap));rewrite<-Final;exact Frame];change(Y71(Yj t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
Import QaBk Q8B QnW QaBh QBn QQl QnD QOC QQO Qab QaCG QaCH QVX QsX Qy1 Qe6 Q7T.
Import Qox QaC4 QaCc QFG QaaV QaaA Q1I.
Theorem YdEw {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->Ywt s tab nodes order root size pos cap live tag stored ->YzU s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdEs tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Yd1V t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybd1 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];split.
2:{ change(YzU(Yj t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(Yd0n pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(YbcH fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybbu pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybc8 _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(YdEv pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YQ8(Yj t)tab(2*cap));rewrite Frame;exact Storage];change(Y71(Yj t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem YdEx {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:Y71 s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YdEs tab heap keys nodes order cap stride key size ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd1V t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& [Routed Link] &Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd1V last tab heap keys nodes order size stride cap pos next).
apply(YdEw st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdN(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbcH s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(YzU(Yj st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qae6.
Module Qae7.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QND QEe QcU Q2S Qox.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QND QEe QcU QIc Qhg QuP Q2u Q1P Q6C Qae5 Qae6 Qae4.
Theorem YdEy {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yo r in let cap:=Yde a in let size:=Yaw r in Ybl s hp r ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdEs tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd4v s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YuK in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yde,a;lia).
destruct(YdEx s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd4w t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split;[exact(conj Base(conj Width(conj Wide(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':YuK cnt next[])by(unfold YuK;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=Yde(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd4w t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yl t tab 32=Word hp)in Ks;change(Yl t tab 40=Word ns)in Ns;change(Yl t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd4h t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
Theorem YdEz {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready&Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdEs tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(Qat.table_stride r)key size).
{ split;[right;auto|apply(YdEp tab(array_keys a) (array_nodes a) (array_order a) (Yde a) (Qat.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YBZ tab(array_order a)(Yde a)key size)by(left;unfold YbZq;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4u s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yde a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- exact(YdEy s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd5X s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qae7.
Module Qy6.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qap Qbe QgI QdQ Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QcU Qhg QuP Qxy Q6C Qae7 QadK.
Definition YMH tab ord cap key hp size:=YdBc tab ord cap key hp size \/ (w2n Yy<=w2n key/\w2n key+size<=dimword 64).
Lemma YdF0 {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH tab ord cap key hp size ->YBZ tab ord cap key size/\w2n key+size<=dimword 64.
Proof.
intros Lay End Al Limit[Rel|(High&Fit)].
- destruct(YdBd s tab hp ks ns ord pos cap key size stride Lay End Al Rel)as(Sep&_&Room&_);split;[exact Sep|pose proof(w2n_lt hp);lia].
- split;[left;unfold YbZq;lia|exact Fit].
Qed.
Theorem YdF1 {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH tab(array_order a)(Yde a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab size R H Al Lim[Rel|(High&Fit)]M T K V Run.
- exact(YdBe s t hp r key value ret R H Al Lim Rel M T K V Run).
- exact(YdEz s t hp r key value ret R H Al Lim High Fit M T K V Run).
Qed.
End Qy6.
Module Q1u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcU.
Import Qab QMs QaM QKr Qad Qhl QaD QaT Qat Qau QaJ Qa9 QuP Qae2 QlN QMX QEE Qxy QadL QsA Qy6.
Theorem YdF2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Layout&_).
destruct(YdF0 s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep&Fit).
pose proof(YdBf s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(YqA s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(YdF1 s t hp r key(Word value)ret R H Al Limit Rel M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- pose proof(YrR t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(YdEe s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(YdEj s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.
Theorem YdF3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBc(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
exact(YdF2 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit(or_introl Rel)M T K V Run).
Qed.
End Q1u.
Module Qae8.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QcU Qau QuP Qfu Qac0 Qbv QlN QjU QadJ QadL Qbh Qy6.
Theorem YdF4 {F}(s t:state 64 F)hp r peer child key value ret:YaT s hp r ->YaT s hp peer ->Yau(YV peer)r ->YH child ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (forall off,off+8<=280 ->load_table(memory t)child off=load_table(memory s)child off) /\ exists stop target,w2n hp<=w2n stop/\Yo target=Yo r/\Yaw target=Yaw r/\ YaT t stop target/\YaT t stop peer/\Yau(YV peer)target/\ Yau(fun b n=>b=child/\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base&Width0&Wide&Min&Ak&An&Ao&End0&pos0&z&ls&slots0&Lay0&_) &_).
destruct(YdF0 s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Limit Relative)as(Sep0&KeyFit).
pose proof(YdBf s t hp r key value ret R Ptr Limit Sep0 KeyFit M T K V Run)as W.
pose proof P as((PB&PW&PS&PC) &_).
assert(Pt:YaT t hp peer).
{ apply(Yfc s t hp peer P(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(YcE s hp _ _ _ _ PC PB PS b len Seg)as(Low&Len&Top).
exact(W b len c(or_intror(conj Low(conj Len Top)))(proj1(YfV _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low&Hi&_);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold load_table;f_equal;apply(W child 280 _).
+left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply(proj1(YfV _ _)(YdB9 s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+unfold YD;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YdF1 s t hp r key(Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns&ord&stop&H&Align&New)].
+pose proof(YdB9 t Yy r child(proj1(YdBb t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_&_&_&Min2&Ak2&An2&Ao2&End&pos&next&live&slots&Layout&_).
pose proof Layout as((_&NR&_) &_&KN&_).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(YdB9 t Yy q child(proj1(YdBb t stop q New))(proj1 Fr))as Child.
pose proof(Yd5z s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(YrR t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qae8.
Module Qae9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qar Qbv Qco Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QBp QjU Qb2 ProtectedGlobal.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat Qau QaG QadL QsA Qad Qbh Qa9 Q1u Qy6 Qae8.
Definition YyJ {F}(s:state 64 F)tab key:=exists hp,Yn s hp/\YMH tab(load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80))key hp 20.
Theorem YdF5 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YyJ s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yo a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybx).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdF0 s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdBf s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(YdF2 s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp key value ret Tables(or_introl eq_refl)Field Ra H Al Limit Rel M Tab K V Run)as(stop&tgt&Hp&Span&_&_&_&New&Regions).
destruct(YqA s t hp ret M H Al Limit Run)as(Keys&stop2&H2&Sal&_).
unfold Yn in H2,Hp;rewrite Hp in H2;injection H2 as<-.
destruct(YdF4 s t hp a b root key value ret Ra Rb Apart Fr H Al Limit Rel M Tab K V Run)as(_&roof&target&_&Ta&Tw&RaT&RbT&SepT&ChildT).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YD;lia].
apply(proj1(YfV(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcE s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:YbD stop fp top).
{ destruct Ord as(Bs&Lm&Floor&ArenaOrder&Ceiling&Al0&AlF&AlT);unfold Yn in H;rewrite Hp0 in H;injection H as<-;unfold YbD;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n Yy)with scratchStart;repeat split;assumption||lia. }
split;[exists stop,fp,top;split;[unfold YaH;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f&u&Fptr&U&Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold YF;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w&W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yl in*;rewrite !(Word ev EvFr)by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold Ybi,load_table in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists target,b;split;[exact New|split].
+exists roof;unfold YfF,load_table;rewrite Ta,Tw;rewrite !(Word root Fr)by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj SepT(conj ChildT Cb)))))))).
+unfold Ybi,load_table in*;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qae9.
Module QaeA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qar Qbv Qco Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QBp QjU Qb2 ProtectedGlobal QcU.
Import Qab QMs QaM QKr Qqq Qhl Qfu QaT Qat Qau QaG Qae0 QadL Qhg Q6C QsA QEE QlN Qad Qbh Qa9.
Definition YdF6 {F}(s:state 64 F)tab key:=scratchStart<=w2n key \/YBZ tab(load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80))key 20.
Theorem YdF7 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YdEb s tab ->YdF6 s tab key ->w2n key+20<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Space HighKey Fit Tab K V Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yo a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybx).
rewrite<-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
assert(Sep:YBZ(Yo a)(array_order(table_arrays_at a))(Yde(table_arrays_at a))key(Yaw a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite<-Addr in Rel. destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YbZq;change(w2n(array_order(table_arrays_at a))+(Yde(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite<-Wa in Fit;pose proof(YdEc s t hp a key(Word value)ret Ra Space Sep Fit M Tab K V Run)as RaT.
destruct(YqA s t hp ret M H Al Limit Run)as(Keys&stop&Hp&Sal&Span).
pose proof(YrR t hp stop a(proj1 Span)RaT)as NewA.
pose proof(YdBf s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(YdEe s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)a hp stop Tables(or_introl eq_refl)Field H Hp Sal Span Ready(proj1 NewA)D Byte(Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto)) (fun base len addr Bounds=>Keep base len addr(or_intror Bounds)))as(New&Regions).
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YD;lia].
apply(proj1(YfV(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcE s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
assert(RbT:YaT t hp b).
{ apply(Yfc s t hp b Rb D Byte);intros base len addr Seg.
destruct(proj1 Rb)as(Bb&_&Wd&Cb0);apply(Keep base len addr(or_intror(YcE s hp _ _ _ _ Cb0 Bb Wd base len Seg))(proj1(YfV _ _)Apart base len Seg)). }
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h&old&fresh&warm&_&_&_&_&_&Floor&MsgEnd&_).
apply(Regions fence(w2n first-w2n fence));[right;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:YbD stop fp top).
{ destruct Ord as(Bs&Lm&Floor&Order&Ceiling&Al0&AlF&AlT);unfold Yn in H;rewrite Hp0 in H;injection H as<-;unfold YbD;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n Yy)with scratchStart;repeat split;assumption||lia. }
split;[exists stop,fp,top;split;[unfold YaH;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f&u&Fptr&U&Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold YF;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w&W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yl in*;rewrite !(Word ev EvFr)by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold Ybi,load_table in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+exists hp;unfold YfF,load_table;rewrite !(Word root Fr)by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+unfold Ybi,load_table in*;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End QaeA.
Module QaeB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU QQ Qjf Qc9 Qap Qa2 Qpy Qa7 QJ QaM Qaj Qbr.
Import alignment.
Import Qbv Qco Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab Qaj QMs QaM QKr Qqq Qhl QaT Qdr Qat Qbj QaB Qadz QCk Qae9 QaeA Qae0.
Definition YdF8 {F}(s:state 64 F)ev:=let tab:=load_table(memory s)ev 168 in YeB s tab \/ (YdEb s tab/\exists key,Ya s(strlit "addr")key/\YdF6 s tab key/\w2n key+20<=dimword 64) \/ (exists key,Ya s(strlit "addr")key/\YyJ s tab key).
Theorem YdF9 {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Ygs s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdF8 s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ygs t child rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=load_table(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycr s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybx s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygs en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ype s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:Ygs fin child rec root bs pl rows n bo arr tx log builder msg fence first).
{ destruct Empty as[Z|[(Space&addr&Addr&High&Fit)|(addr&Addr&Relative)]].
- exact(YdEa en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdF7 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdF5 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
exact(Ype fin t child rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)FrT)(f_equal(@memaddrs _ _)FrT)(f_equal(@be _ _)FrT)Post).
Qed.
Lemma YdFA {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")(ev+n2w 240)%w ->YdF8 s ev.
Proof.
intros(Floor&Roof&_) ((hp&fp&top& (Hp&_) &_) &_)Addr.
right;right;exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaeB.
Module QaeC.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import finite_map.
Import asm.
Import Qab QU QT.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YdFB {F}(s t:state 64 F)ret:Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->Yj t=Yj s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End QaeC.
Module Q1c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import Qab Qaq QU QKr QaN Qbg.
Fixpoint keeps_operand_on_descent key(leaf:prog 64->bool)(p:prog 64):bool:=if leaf p then true else match p with|Seq a b=>framed key a&& (keeps_operand_on_descent key leaf a&&keeps_operand_on_descent key leaf b) |If _ a b=>keeps_operand_on_descent key leaf a&&keeps_operand_on_descent key leaf b|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(name=key)) &&keeps_operand_on_descent key leaf q|_=>true end.
Lemma YdFC(k j:mlstring):negb(bool_decide(k=j))=true ->k<>j.
Proof. intros N ->;assert(T:bool_decide(j=j)=true)by(apply bool_decide_spec;reflexivity);rewrite T in N;discriminate. Qed.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(key:mlstring)(w:word 64).
Definition YdFD site f args:=forall x b ls rt rv t,reached root start site x ->P x ->Ya x key w ->QJ.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,Yj y=Yj x ->P x ->P y.
Variables(leaf:prog 64->bool)(allow:funname->bool).
Section key_leaves.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->Ya x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdFD site f args.
Theorem YdFE p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t,reached root start p x ->P x ->Ya x key w ->evaluate(p,x)=(None,t) ->P t.
Proof.
induction p;cbn[fallthrough_check keeps_operand_on_descent];lazymatch goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t R Px Key E;exact(leaves q H x t R Px Key E)|]end;try discriminate.
- intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply Yat;[apply YdFC;exact No|exact Key]|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
apply(IHp2 B KB z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold Ya;rewrite(Ybg key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as<-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u At);[apply(transfer z en eq_refl)|apply Yat;[apply YdFC;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow(conj eq_refl eq_refl)x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End key_leaves.
Hypothesis leaves:forall q,leaf q=true ->YdEK root start P q.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YdFD site f args.
End preservation.
End Q1c.
Module QGG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO Q1c.
Lemma YdFF {F}(x:state 64 F)name addr p ls rt:mapped x ->Ya x name addr ->QJ.entry_call x(strlit "warm_address")[Var Local name]p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros M Key(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QGG.
Module QLg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qaf QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM Qqq QJp QKr Qbf.
Definition YdFG f:=YdEQ f&&negb(bool_decide(f=strlit "warm_address")||bool_decide(f=strlit "calculate_delegation_cost")).
Lemma YdFH {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->YdEO q=true ->YdEK(Yo5 op)s(fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first)q.
Proof.
intros M Fr Root Sep Q x t At Px Run;apply orb_true_iff in Q as[Store|Read].
+destruct q;try discriminate Store;eapply setup_store_step;[exact Fr|exact Root|exact Sep|exact Store|exact Px|exact Run|exact Logic.I].
+pose proof(YdJ _(Yb3 5)q Read x t None(YN _ _(proj1 M)_ _ At)Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Ype x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
End QLg.
Module QaeD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qar Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import Qb2 ProtectedGlobal.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat QaG Qad Qbh Qa9 Qby QoB.
Theorem YdFI {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:YH ev ->YH root ->table_heap_frame s t hp stop -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr Heap Keys High((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) &Links).
pose proof(YIP s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Heap)as New.
destruct Heap as[H Hp Sal Span Bg Tg D Byte Low].
assert(Word:forall child,YH child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor&Roof&_)i Small;change(w2n child+280<=2965299200)in Roof;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdBp s t bs pl rows n bo arr tx log builder msg fence first root floor a b hp Tables H Rows Links D Byte(fun addr B _=>Low addr B)(fun i I=>Word root Fr i ltac:(lia)))as(Rt&Lt).
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i B;destruct Tables as(h&old&fresh&warm&Ptr&_&_&_&_&_&Roof&Above&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Updated:YbD stop fp top).
{ destruct Ord as(Bs&Lm&Floor&ArenaOrder&Ceiling&Al0&AlF&AlT);unfold Yn in H;rewrite Hp0 in H;injection H as<-;unfold YbD;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n Yy)with scratchStart;repeat split;assumption||lia. }
split;[exists stop,fp,top;split;[unfold YaH;split;[exact Hp|rewrite !Keys by discriminate;auto]|exact Updated]|split;[destruct Ar as(f&u&Fptr&U&Ge);exists f,u;rewrite !Keys by discriminate;auto|split]].
- split;[unfold YF;rewrite Keys by discriminate;exact Ev|split;[rewrite Keys by discriminate;exact Cur|split;[destruct Empty as(w&W);exists w;rewrite Keys by discriminate;exact W|]]].
destruct Stack as(base&sp&cap&f&upper&S1&S2&S3&Rest);exists base,sp,cap,f,upper;unfold Yl in*;rewrite !(Word ev EvFr)by lia;rewrite !Keys by discriminate;auto 8.
- split;[unfold Ybi,load_table in*;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;exact(conj New(conj(ex_intro _ hp Rt)Lt)).
Qed.
End QaeD.
Module QaeE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QBp ProtectedGlobal.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat Q6C Qa9 Qby Qae9.
Lemma YdFJ {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:YH ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp+20<=w2n stop -> (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) -> (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->YyJ t(load_table(memory t)ev 168)hp.
Proof.
intros(Floor&Roof&_) (_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Hp Ht Size Low High.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
pose proof Lay as((HL&NR&_) &_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
assert(Handle:load_table(memory t)ev 168=Yo a).
{ unfold load_table;rewrite High;[change(load_table(memory s)ev 168=Yo a);congruence|].
change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists stop;split;[exact Ht|left;right;split;[|auto]].
rewrite Handle;unfold load_table,YbZq;rewrite !Low by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
unfold Yl in Order,Cap;rewrite Order,Cap;cbn[theWord];rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);exact End.
Qed.
End QaeE.
Module QaeF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qax Qer.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat Qad Qa9 Qby Qbg QaB QaeD Qr7 Qbe Qeu Qbj Qap.
Definition copy_twenty name(src:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Ydh s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YYC en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YOW en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yj t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yj t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import QaeE Qae9.
Theorem YdFK {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp stop u last,Yn s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yn u stop/\ YyJ u(load_table(memory u)ev 168)hp/\Ya u name hp/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\ evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp&fp&top& (Ptr&_) &Ord) &_).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaG(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
assert(Fresh:P u).
{ apply(YdFI s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,Yac;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
assert(Key:YyJ u(load_table(memory u)ev 168)hp).
{ apply(YdFJ s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Live Ptr S ltac:(lia));intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|left;exact B|exact(f_equal(fun m=>m q)Mem)|right;change(w2n stop<=scratchStart)in Limit;lia]. }
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|split;[exact Key|split;[unfold Ya;rewrite Names;exact K|split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]]]]].
Qed.
Theorem YdFL {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp stop u last,Yn s hp/\ aligned 3 hp/\w2n hp+24<=w2n stop/\Yn u stop/\ Ya u name hp/\P u/\reached(alloc_copy_twenty name src rest)s rest u/\ evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Fr R P Live Run;destruct(YdFK s t name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret M Fr R Live Run)as(h&stop&u&last&Hp&Al&Room&Ptr&_&Tail).
exists h,stop,u,last;exact(conj Hp(conj Al(conj Room(conj Ptr Tail)))).
Qed.
End QaeF.
Module QDc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qax Qer.
Import alignment.
Import Qac QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QMs QaM Qqq Qhl QaT Qat Qa9 Qby Qr7 Qbe Qap Qbf QaeF QKr.
Definition YjG:=Yh guestFn_calculate_delegation_cost.
Definition YdFM:=match YjG with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YdFN:=match YdFM with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YQv:=match YdFN with Seq g _=>g|_=>panLang.Skip end.
Definition YdFO:=match YdFN with Seq _ b=>b|_=>panLang.Skip end.
Definition YdFP:=match YdFO with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YdFQ:exp 64:=Op Add[RField 0(Var Local(strlit "code"));panLang.Const(n2w 3)].
Example cost_buffer_shape:YdFO=alloc_copy_twenty(strlit "da")YdFQ YdFP.
Proof. reflexivity. Qed.
Example delegation_readers:arithmetic_reader 12(strlit "is_valid_delegation")=true/\ arithmetic_read_only(arithmetic_reader 12)YQv=true/\arithmetic_read_only(arithmetic_reader 12)YdFP=true.
Proof. vm_compute;auto. Qed.
Theorem YdFR {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(YdJ _(Yb3 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoZ _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdFN,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Ype mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YQv YdFO,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQv,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YQv gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YQv gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YdFL after fin(strlit "da")YdFQ YdFP ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)as(hp&stop&u&out&_&_&_&_&_&Pu&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdFP u out _(path_mapped _ _ _ _ Ma R)Pu(proj2(proj2 delegation_readers))Q).
Qed.
End QDc.
Module QaeG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qa7 QJ QaM Qax.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab QMs QaM Qhl QaT Qat Qa9 Qby Qr7 Qbe Qap Qbg QKr QDc.
Definition YdFS(tag:N)name(fee:N):exp 64:=panLang.RStruct[panLang.Const(n2w tag);Var Local name;panLang.Const(n2w fee)].
Lemma YdFT {F}(s t:state 64 F)tag name fee ret:evaluate(panLang.Return(YdFS tag name fee),s)=(Some(panSem.Return ret),t) ->exists addr,FLOOKUP(locals s)name=Some addr/\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)].
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body YdFS eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)name)as[v|]eqn:L in E;cbn in E;try discriminate E;destruct(_<=?_)in E;[injection E as<- _;exists v;auto|discriminate E].
Qed.
Lemma YdFU {F}(s t:state 64 F)g tag name fee r:evaluate(If g(panLang.Return(YdFS tag name fee))panLang.Skip,s)=(r,t) -> (r=None ->t=s) /\ (forall ret,r=Some(panSem.Return ret) ->exists addr,FLOOKUP(locals s)name=Some addr/\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)]).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]in E;try solve[injection E as<- <-;split;intros;discriminate].
destruct(negb _)in E.
- split;[intros ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)in E;[destruct(_<=?_)in E|];discriminate E|intros ret ->;eapply YdFT;exact E].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;split;[auto|intros;discriminate].
Qed.
Lemma YdFV {F}(s t:state 64 F)ret:evaluate(YQv,s)=(Some(panSem.Return ret),t) ->exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)].
Proof.
intro E;change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(YdFS 0(strlit "addr")0))panLang.Skip,s)=(Some(panSem.Return ret),t))in E.
destruct(proj2(YdFU _ _ _ _ _ _ _ E)ret eq_refl)as(addr&_& ->);eauto.
Qed.
Lemma YdFW {F}(s t:state 64 F)hp ret:Ya s(strlit "da")hp ->evaluate(YdFP,s)=(Some(panSem.Return ret),t) ->exists fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord hp;ValWord(n2w fee)].
Proof.
intros Key E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Run&Tail&Exit).
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Km:Ya mid(strlit "da")hp)by(apply Yat;[discriminate|exact Key]).
change(evaluate(Seq(If(Cmp NotEqual(Var Local(strlit "warm"))(panLang.Const(n2w 0)))(panLang.Return(YdFS 1(strlit "da")100))panLang.Skip)(panLang.Return(YdFS 1(strlit "da")3000)),mid)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(If _ _ _,mid))as[[r|]u]eqn:G in Tail.
- injection Tail as -> <-;destruct(proj2(YdFU _ _ _ _ _ _ _ G)ret eq_refl)as(a&A& ->);exists 100;unfold Ya in Km;congruence.
- pose proof(proj1(YdFU _ _ _ _ _ _ _ G)eq_refl)as ->.
destruct(YdFT _ _ _ _ _ _ Tail)as(a&A& ->);exists 3000;unfold Ya in Km;congruence.
Qed.
End QaeG.
Module Q34.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qax Qer.
Import alignment.
Import Qac Qbv QG QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab Qaj QMs QaM Qqq Qhl QaT Qat Qa9 Qby Qr7 Qbe Qap Qbf QaeF QKr QaeG QDc Qae9.
Definition YdFX {F}(s:state 64 F)ev ret:= (exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)]) \/exists key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] /\YyJ s(load_table(memory s)ev 168)key.
Lemma YZb {F}(s t:state 64 F)ev ret:Yx t=Yx s ->YdFX s ev ret ->YdFX t ev ret.
Proof.
intros E[Z|(key&fee&R&hp&Hp&Rel)];[left;exact Z|right;exists key,fee;split;[exact R|exists hp]].
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
unfold Yn in*;rewrite Mem,Gl;auto.
Qed.
Theorem YdFY {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->YdFX t ev ret.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;apply(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(YdJ _(Yb3 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Ype x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoZ _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(YZb last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdFN,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Ype mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B(Same z mid eq_refl Pz))).
apply(YZb fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YQv YdFO,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQv,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;left;exact(YdFV gate after ret Guard).
- pose proof(Read YQv gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YdFK after fin(strlit "da")YdFQ YdFP ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)as(hp&stop&u&out&_&_&_&_&Placed&Key&Pu&R&Q&Eq).
apply(YZb out fin ev ret(f_equal(@Yx _)Eq)).
pose proof(YdJ _(Yb3 12)YdFP(proj2(proj2 delegation_readers))u out _(proj1(path_mapped _ _ _ _ Ma R))Q)as Data.
apply(YZb u out ev ret Data);right;destruct(YdFW u out hp ret Key Q)as(fee&V);exists hp,fee;auto.
Qed.
End Q34.
Module Q6n.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qak.
Import alignment.
Import Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QBp ProtectedGlobal Qat Qa9.
Import Qab QMs QaM Qqq QcI Qadx Qadw QbI Qcf QKr QCO Q1c Qbj Qka Qae9 Qa7.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:YH ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s -> (forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->YyJ s(load_table(memory s)ev 168)key ->YyJ t(load_table(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:load_table(memory s)ev 168=Yo a)by congruence.
assert(Hd:load_table(memory t)ev 168=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(Yo a)i=load_table(memory s)(Yo a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply Yrv;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yn;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Theorem YdFZ {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YyJ s(load_table(memory s)ev 168)key ->evaluate(delegation_charge,s)=(None,t) ->P t/\YyJ t(load_table(memory t)ev 168)key/\locals t=locals s.
Proof.
intros M Fr Root Geo P Live Key E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yj t)=globals s);rewrite Frame;exact(YdEX en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yj t)addr=memory s addr);rewrite Frame.
assert(Safe:YfJ(Yh guestFn_charge_gas)en addr).
{ apply(YDT(Yh guestFn_charge_gas)en ev(Ydz[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (YA1[]0 eq_refl) (Yx9[]_ eq_refl)eq_refl Away). }
exact(Yh0(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
split;[|exact(conj(gas_keeps_warm_key s t ev rec root bs pl rows n bo arr tx log builder msg fence first key Fr Live Gl Mem Key)Loc)].
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(YdEN s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B);[|exact Live].
intros addr Apart;apply Mem;intros i[<-|[<-|[]]];apply Apart;cbn;auto.
Qed.
End Q6n.
Module Q0X.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qak.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr QaeB QCO Q1c QGG Qbj Q34 Qae9 Qa7 Q6n.
Definition delegated_warm:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "code_address")].
Definition YW0:prog 64:=If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip.
Lemma YdFa {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->YyJ s(load_table(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word Key E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Ype z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
apply(YdF9 en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run].
Qed.
Theorem YdFb {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdFX s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YW0,s)=(None,t) ->P t.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Live.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFZ s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
refine(YdFa mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E).
unfold Ya;now rewrite L.
Qed.
End Q0X.
Module QaeH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM Qaq QKr QCO Q1c.
Lemma YdFc {F} root(start x:state 64 F)site f args p ls rt:reached root start site x ->YJ site f args ->QJ.entry_call x f args p ls rt ->reached root start p(set_locals ls(dec_clock x)).
Proof. intros R Here E;eapply reached_child;[exact R|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact E|eapply bound_run;exact E]. Qed.
End QaeH.
Module Q8t.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO Q1c Qa7 Q0X.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YW0 rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End Q8t.
Module QIP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qak.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QjM QaM Qqq QKr QaeB.
Import QGG Qbj Qa7 QCO Q1c.
Definition YdFd name:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local name].
Lemma YdFe {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s name(ev+n2w 240)%w ->evaluate(YdFd name,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word E;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Pen:P en)by exact(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(Ype z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
exact(YdF9 en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen(YdFA en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr)Run).
Qed.
Fixpoint after_warm_tail(p:prog 64):prog 64:=match p with|Dec _ _ _ q|Seq _ q=>after_warm_tail q|DecCall _ _ f _ q=>if bool_decide(f=strlit "calculate_delegation_cost")then match q with Dec _ _ _(Seq _ rest)=>rest|_=>panLang.Skip end else after_warm_tail q|_=>panLang.Skip end.
Definition YdFf op:=after_warm_tail(Yo5 op).
End QIP.
Module Qi9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QK4 QaM Qcf Qag Qcu QT QJ QgI Qap.
Open Scope N_scope.
Import QU QaMs Qa2 Ql1 Q9i QFM Qav Qaq ProtectedGlobal.
Import asm.
Import panLang.
Import Q4m Qaq Qam Q9i QEr.
Definition Ydm:=Yh guestFn_extend_memory.
Definition YdFg(a e:exp 64):=match a with Op Add[Var Global k;Const w]=>bool_decide(k=strlit "ev")&&(bool_decide(w=n2w 32)||bool_decide(w=n2w 40))|_=>false end.
Definition expand_mark(p:prog 64):=match p with Store a e=>YdFg a e|_=>false end.
Definition YdFh:=Eval vm_compute in grow_preparation 12(List.map strlit["frame_mem_alloc";"memzero"]).
Definition YdFi:=Ydz YdFh.
Definition YdFj:=Eval vm_compute in grow_preparation 12[strlit "frame_mem_alloc"].
Definition YdFk:=Ydz YdFj.
Example expand_helpers_closed:forallb(YaD expand_mark YdFi)(functions guestAst)=true/\ forallb(YaD Y4U YdFk)(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Example expand_syntax:YbRr YdFg(fun _ _=>false)(fun f=>YdFk f||bool_decide(f=strlit "memzero"))Ydm=true/\ scalar_store_scope expand_mark YdFi FEMPTY Ydm=true/\keeps_key(strlit "ev")YnL Ydm=true.
Proof. vm_compute;auto. Qed.
Lemma YdFl a e:YdFg a e=true ->exists i,(i=32 \/i=40) /\a=YfP(strlit "ev")i.
Proof. intro Q;unfold YdFg in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K&W);apply bool_decide_spec in K;subst;apply orb_true_iff in W as[Q|Q];apply bool_decide_spec in Q;subst;eauto.
Qed.
Definition YdFm {F}(s:state 64 F)(ev:word 64):=forall p u args b ls rt,reached Ydm s p u ->YJ p(strlit "memzero")args ->QJ.entry_call u(strlit "memzero")args b ls rt ->exists dst size,Ya(set_locals ls(dec_clock u))(strlit "dst")dst/\Ya(set_locals ls(dec_clock u))(strlit "n")(n2w size) /\w2n dst+size<=w2n ev.
End Qi9.
Module QaeI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ QaM.
Import alignment.
Import Qar Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import QdJ Qb2 ProtectedGlobal Qat Qa9.
Import Qoa Qab QMs QaM Qqq Qcf QKr QCO Q1c Qa7 QaG Qre Qbq QZT Qby.
Definition expansion_names:=Ydz(map strlit["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->YZ t.
Proof.
intros M A E;refine(YwS expansion_names _(Yh guestFn_extend_memory)eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]. exact(Yazk(set_locals ls x)y val(proj1 Mx)Ax Run).
- assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct Ax as(h&fp&sp&Ptr&Ord);exists h,fp,sp;split;[unfold YaH;rewrite(YbSd(set_locals ls x)y _(proj1 Mx)Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:= (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\ (forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Theorem YdFn {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->YZ t -> (forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D Byte(Heap&High) (_& (oldfp&sp&_&SP&OldBound) & (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&G).
destruct Arenas as(h&fp&top& (Hp&Fp&Top) &Ord);pose proof Ord as(_&_&Start&Order&Roof&_).
assert(TopS:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top))by(rewrite<-Keys by(cbn;auto 9);exact Top).
rewrite SP in TopS;injection TopS as<-.
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yl t ev off=Yl s ev off).
{ intros off I;unfold Yl;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
assert(RFields:forall off,off=168 \/off=176 ->Yl t root off=Yl s root off).
{ intros off I;destruct Geo as[->|Later];[apply Field;cbn;intuition congruence|].
unfold Yl;apply High;[destruct Root as(_&Fit&_);change(w2n root+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia| |];apply YdE0;[rewrite Yq by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia|rewrite Yq by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
assert(New:Ydk t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(YAQ s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption.
intros k In;apply Keys;cbn in In|-*;tauto. }
split;[exists h,fp,sp;exact(conj(conj Hp(conj Fp Top))Ord)|split;[exists fp,sp;exact(conj Fp(conj Top(conj Order(proj2 OldBound))))|split]].
- split;[unfold YF;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&cur&cap&f&u&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper);rewrite SP in OldTop;injection OldTop as<-.
exists base,cur,cap,fp,sp;rewrite !Field by(cbn;auto 6);repeat split;auto;lia.
- split;[|exists a,b;exact New].
destruct G as(_& (_&Pa&Pb&_) &A&B);destruct New as(_& (_&Qa&Qb&_) &X&Y).
unfold Ybi;assert(Slots:forall off,off=168 \/off=176 ->load_table(memory t)ev off=load_table(memory s)ev off).
{ intros i I;unfold load_table;f_equal;apply Field;cbn;intuition congruence. }
rewrite !Slots by auto;split;congruence.
Qed.
End QaeI.
Module QRd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QK4 QaM Qag QN QT QJ QgI Qap.
Open Scope N_scope.
Import QaMs Qa2 ProtectedGlobal.
Import asm.
Import panLang.
Import QEr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qag ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO Q1c Qa7 Qby QEr Qi9 QaeI.
Definition YdFo k:Prop:=forallb(Qag.entry_ok k YdFi)(functions guestAst)=true/\keeps_key k YdFi Ydm=true.
Example expand_preserves_keys:List.Forall YdFo expansion_global_keys.
Proof. repeat(apply Forall_cons;[unfold YdFo;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YdFp {F}(s t:state 64 F)k rv:List.In k expansion_global_keys ->code s=Yi ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;destruct(proj1(Forall_forall _ _)expand_preserves_keys k I)as(Closed&Body);exact(Yao k YdFi Closed(Ydm,s)C Body _ t E).
Qed.
End QRd.
Module QaeJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qre Qam Qap.
Import string.
Import mlstring.
Open Scope N_scope.
Definition YdFq dst len:prog 64:=Seq(YHF dst len) (Seq(panLang.Store(YfP(strlit "ev")32) (Var Local(strlit "nlen"))) (panLang.Return(panLang.Const(n2w 0)))).
End QaeJ.
Module Q4R.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qap.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QaeJ QT Qjf Qi9.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower(Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add[Yhb 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match Ydm with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq(If expansion_cond growth_arm panLang.Skip)(YdFq clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(Yhb 32)(Dec(strlit "cap")One(Yhb 40) (Dec(strlit "nlen")One(Op Add[Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:Ydm=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
End Q4R.
Module QaeK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QT QeQ.
Import Ast.
Import QdH Q3M Qa1 Qa1S.
Import backend_common.
Definition YdFr(w:word 64):word 64*word 64:=let a:=(w&&n2w 4294967295)%w in let b:=word_lsr w 32 in let m:=word_add_carry(a*b)%w(b*a)%w(n2w 0)in let lo:=word_add_carry(a*a)%w(word_lsl(fst m)32) (n2w 0)in(fst lo,(b*b+(word_lsr(fst m)32+(word_lsl(snd m)32+(snd lo+n2w 0))))%w).
Lemma YdFs {F}(s t:state 64 F)w v:Ya s(strlit "a")w ->Ya s(strlit "b")w ->evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return v),t) ->v=panSem.RStruct[ValWord(fst(YdFr w));ValWord(snd(YdFr w))].
Proof.
intros A B E;unfold Yh in E;cbn[guestFn_mul64x64 body]in E;unfold Ya in A,B.
repeat lazymatch type of E with|evaluate(Dec _ _ _ _,_)=_=>let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in destruct(returned_decl _ _ _ _ _ _ _ E)as(v' &u&D&E' &_);clear E;rename E' into E;YaJI D A B;injection D as<- |evaluate(Seq(Primitive _ _ _)_,_)=_=>let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in destruct(YaJF _ _ _ _ _ _ _ E)as(vs&v' &D&P&E');clear E;rename E' into E;YaJI D A B;injection D as<-;injection P as<- end.
apply YaJ7 in E;YaJI E A B;injection E as<-.
reflexivity.
Qed.
Lemma YdFt(a b:word 64):snd(word_add_carry a b(n2w 0))=n2w 0 \/snd(word_add_carry a b(n2w 0))=n2w 1.
Proof. unfold word_add_carry;cbn[snd];destruct(_<=? _);auto. Qed.
Lemma YdFu(w:word 64):w2n w<=576460752303423487 ->snd(YdFr w)=n2w 0 ->w2n w<4294967296.
Proof.
intros Limit Zero;unfold YdFr in Zero;cbn[snd]in Zero.
set(b:=word_lsr w 32)in*;set(a:=(w&&n2w 4294967295)%w)in*.
set(m:=word_add_carry(a*b)%w(b*a)%w(n2w 0))in*.
set(lo:=word_add_carry(a*a)%w(word_lsl(fst m)32)(n2w 0))in*.
assert(B:w2n b=w2n w/4294967296)by(unfold b;rewrite w2n_lsr;reflexivity).
assert(Hb:w2n b<=134217727)by(pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia).
assert(Sq:w2n b*w2n b<=18014398241046529)by(exact(N.mul_le_mono _ _ _ _ Hb Hb)).
assert(Mid:w2n(word_lsr(fst m)32)<=4294967295).
{ rewrite w2n_lsr;change(2^32)with 4294967296;pose proof(w2n_lt(fst m))as H;change(dimword 64)with 18446744073709551616 in H;pose proof(N.div_mod(w2n(fst m))4294967296 ltac:(discriminate));lia. }
assert(Carry:w2n(word_lsl(snd m)32)<=4294967296)by(unfold m;destruct(YdFt(a*b)%w(b*a)%w)as[->| ->];vm_compute;discriminate||reflexivity).
assert(Last:w2n(snd lo)<=1)by(unfold lo;destruct(YdFt(a*a)%w(word_lsl(fst m)32))as[->| ->];vm_compute;discriminate||reflexivity).
apply(f_equal w2n)in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
unfold word_add,word_mul in Zero;rewrite !w2n_n2w in Zero;change(dimword 64)with 18446744073709551616 in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
repeat rewrite N.mod_small in Zero by lia.
assert(w2n b=0)by nia;pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia.
Qed.
End QaeK.
Module Qwf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import QaeK QeM Qax Qbg.
Definition Ykj:word 64:=n2w 18446744073709551615.
Theorem YdFv {F}(s t:state 64 F)x rv:code s=Yi ->Ya s(strlit "size")x ->evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return rv),t) ->rv<>ValWord Ykj ->w2n x<137438953472.
Proof.
intros C X Run Finite.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&u&Args&Look&WRun&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "words_of")=Some([(strlit "n",One)],(Yh guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(YaKy en z x val C eq_refl WRun)as(w& -> &Len&Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&pc&ls&rt&val&z2&u2&Args2&Look2&Mul&End&_).
assert(W:Ya mid(strlit "w")w)by(apply Qbg.YaS).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as<-.
assert(Cm:code mid=Yi)by(unfold mid;change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,YaJJ in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(YdFs en z2 w val ltac:(unfold Ya;cbn[locals set_locals];change(FLOOKUP(FEMPTY|+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity)eq_refl Mul)as ->end.
lazymatch type of End with evaluate(Seq(If ?g _ _)_,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(YdFr w)=n2w 0)then n2w 0 else n2w 1)))end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(YdFr w)=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(YdFr w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(YdFr w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(YdFr w)=n2w 0))eqn:High.
- apply bool_decide_spec in High;pose proof(YdFu _ Max High);lia.
- change(Some(ValWord Ykj)=Some rv)in Choice;injection Choice as<-;contradiction.
Qed.
End Qwf.
Module QvR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qwf Qpy.
Definition YdFw(v:panSem.v 64):=exists fee delta:word 64,v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<137438953472.
Lemma YdFx {F}(s t:state 64 F)g e tail rv:evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->eval s e=Some rv \/(eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return rv),t)).
Proof.
intro Run;destruct(Y95 _ _ _(panLang.Return e)_ _ eq_refl Run)as(w&G&Branch).
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst w;auto|left;exact(Yvs _ _ _ _ Branch)].
Qed.
Lemma YdFy {F}(s:state 64 F)l r:eval s(Cmp NotLower l r)=Some(ValWord(n2w 0)) ->exists x y,eval s l=Some(ValWord x) /\eval s r=Some(ValWord y) /\w2n x<w2n y.
Proof.
cbn[eval];destruct(eval s l)as[[[x]| |]|],(eval s r)as[[[y]| |]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n x<? w2n y)eqn:H;[intro;apply N.ltb_lt in H;exists x,y;auto|discriminate].
Qed.
Ltac quote_bind run code_at args lookup child next:=let pc:=fresh "pc" in let ls:=fresh "ls" in let rt:=fresh "rt" in let val:=fresh "val" in let z:=fresh "z" in let u:=fresh "u" in let vs:=fresh "vs" in destruct(Ybd _ _ _ _ _ _ _ _ run)as(vs&pc&ls&rt&val&z&u&args&lookup&child&next&_);let G:=fresh "Guest" in assert(G:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ child);exact code_at);lazymatch type of next with evaluate(_,?st)=_=>let mid:=fresh "mid" in set(mid:=st)in next;change(code mid=Yi)in G end;clear run;rename next into run.
Ltac quote_zero run:=apply YdFx in run;destruct run as[run|[?guard run]]; [injection run as<-;eexists _,(n2w 0);split;[reflexivity|vm_compute;reflexivity]|].
Theorem YdFz {F}(s t:state 64 F)rv:code s=Yi ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->YdFw rv.
Proof.
intros C Run;unfold Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=Yi)by assumption;let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval&curout&Read&Tail&_);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=Yi)by assumption end.
step_quote Run;step_quote Run;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_|- _=>destruct(YdFy st x y H)as(before&after&Bef&Aft&Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=Yi)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memory_gas_cost")=Some([(strlit "size",One)],(Yh guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=Yi)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord Ykj)by(intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);pose proof(YdFv en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply Yvs in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _(panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;try(subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE)end.
injection Run as<-;exists f,(after-before)%w;split;[reflexivity|rewrite word_sub_w2n by(apply WORD_LS;lia);lia].
Qed.
End QvR.
Module QaeL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qpy QvR QaB QaO.
Definition YdG0(v:panSem.v 64):=exists fee delta:word 64,v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944.
Lemma YdG1 {F}(s t:state 64 F)k sh es p rv:code s=Yi ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->exists f d(mid last:state 64 F),w2n d<137438953472/\code mid=Yi/\locals mid=locals s|+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=Yi)by exact C end.
destruct(YdFz _ _ _ Ce Body)as(f&d& -> &Bound).
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem YdG2 {F}(s t:state 64 F)rv:code s=Yi ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->YdG0 rv.
Proof.
intros C Run;destruct(YdG1 _ _ _ _ _ _ _ C Run)as(a&x&m&u&X&Cm&Lm&Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply YdFx in Tail as[Early|(_&Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as<-;exists a,x;split;[reflexivity|lia]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved&q&Read&B&_).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaG store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(YdG1 _ _ _ _ _ _ _ Cv After)as(b&y&m2&u2&Y&Cm2&Lm2&Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaG store _ _ _ _ eq_refl Rest)as(fin&Second&Last)end.
pose proof(proj1(Ybr _ _ _ _ First))as Lv.
pose proof(proj1(Ybr _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply YdFx in Last as[Early|(_&Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as<-;exists b,y;split;[reflexivity|lia]. }
apply Yvs in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0)in Last;injection Last as<-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QaeL.
Module Qxa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QaN QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr Qcf QCO Qi9 Q4R.
Import QbN Ql1 Qav Qpy Qbs.
Definition YSP(p:prog 64):=match p with Seq(If(Cmp Equal(Var Local k)_)_ _)_=>bool_decide(k=strlit "expand_by")|_=>false end.
Definition YdG3:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory"))) (grow_preparation 15(source_callees(Yo5 244)++source_callees(Yo5 250))).
Definition YdG4:=Ydz YdG3.
Lemma YdG5:forallb(YaD YSP YdG4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdG6 {F}(s t:state 64 F):code s=Yi ->reached Ydm s Ydm t ->s=t.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_& ->)|(p&st&Step&More)];[reflexivity|].
assert(Cst:code st=Yi)by exact(YfE _ _ _ _ C Step).
rewrite expansion_split in Step;inversion Step;subst;exfalso;lazymatch type of More with reached ?p ?v _ _=>assert(Safe:excludes_site YSP YdG4 p=true)by(vm_compute;reflexivity);pose proof(YaR YSP YdG4 YdG5 p v Ydm t Cst Safe More)as Bad;discriminate Bad end.
Qed.
Definition YdG7:=strlit "x".
Definition Y6g:=RField 1(Var Local YdG7):exp 64.
Definition YdG8 {F}(active:bool)(s:state 64 F):=active=true ->exists fee d,FLOOKUP(locals s)YdG7=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944.
Fixpoint quote_path(active:bool)(p:prog 64):bool:=if excludes_site YSP YdG4 p then true else negb(YSP p) &&match p with|Seq a b=>framed YdG7 a&&quote_path active a&&quote_path active b|If _ a b=>quote_path active a&&quote_path active b|Dec k _ _ b=>negb(bool_decide(k=YdG7)) &&quote_path active b|DecCall k _ f _ b=>YdG4 f&& (if bool_decide(k=YdG7)then bool_decide(f=strlit "extend_memory_cost2") &&quote_path true b else quote_path active b) |panLang.Call(Some(None,None))f[RField i(Var Local k)]=>active&&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=YdG7) |_=>false end.
Example handler_quote_sites:quote_path false(Yo5 244)=true/\quote_path false(Yo5 250)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qxa.
Module QSK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qa7 QaN QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QjM QaM QKr QCO Qi9.
Import QbN Qav Qpy Qbs Qxa QaeL Q1c.
Definition YdG9 {F}(s:state 64 F):=exists d,Ya s(strlit "expand_by")d/\w2n d<274877906944.
Lemma YdGA {F}active(s t:state 64 F):FLOOKUP(locals t)YdG7=FLOOKUP(locals s)YdG7 ->YdG8 active s ->YdG8 active t.
Proof. intros E H On;destruct(H On)as(f&d&Pair&Bound);exists f,d;split;[now rewrite E|exact Bound]. Qed.
Lemma YdGB {F}(s u:state 64 F)args b ls rt rv:code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost2")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->YdG8 true(set_var YdG7 rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdG2(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma YdGC {F}(s t:state 64 F)b ls rt:code s=Yi ->YdG8 true s ->QJ.entry_call s(strlit "extend_memory")[Y6g]b ls rt ->reached b(set_locals ls(dec_clock s))Ydm t ->YdG9 t.
Proof.
intros C T(vs&Args&L&_)At;destruct(T eq_refl)as(f&d&P&Bound).
cbn[Y6g extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite<-(YdG6 en t C At)end;exists d;split;[reflexivity|exact Bound].
Qed.
Local Opaque YSP excludes_site Ydm.
Theorem YdGD {F} p:forall active,quote_path active p=true ->forall(s t:state 64 F),code s=Yi ->YdG8 active s ->reached p s Ydm t ->YdG9 t.
Proof.
induction p;intros active Check start0 t C Track At;cbn[quote_path]in Check;match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site YSP YdG4 p)eqn:Free end;try solve[exfalso;pose proof(YaR _ _ YdG5 _ _ _ _ C Free At)as Bad;assert(Mark:YSP Ydm=true)by reflexivity;congruence;discriminate];rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;apply Bool.negb_true_iff in Unmarked;destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(q&u&Step&More)];try solve[subst;assert(Mark:YSP Ydm=true)by reflexivity;congruence];assert(Cu:code u=Yi)by exact(YfE _ _ _ _ C Step);repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply YdFC in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(YdGA active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L]R];inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu| |exact More]. apply(YdGA active start0);[eapply Ybg;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn]Id]K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(YdGC start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ YdG5 _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(YaR _ _ YdG5 _ _ _ _ Cu Clean More)as Bad;assert(Mark:YSP Ydm=true)by reflexivity;congruence;discriminate.
+destruct(bool_decide(_=YdG7))eqn:Key in Rest.
*apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply bool_decide_spec in Fn;subst;eapply IHp;[exact Ok|exact Cu| |exact More];eapply YdGB;eassumption.
*eapply IHp;[exact Rest|exact Cu| |exact More]. apply(YdGA active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
Corollary YdGE {F}op(s t:state 64 F):(op=244 \/op=250) ->code s=Yi ->reached(Yo5 op)s Ydm t ->YdG9 t.
Proof. intros[->| ->]C R;[eapply(YdGD _ false(proj1 handler_quote_sites))|eapply(YdGD _ false(proj2 handler_quote_sites))];[exact C|intros Bad;discriminate Bad|exact R|exact C|intros Bad;discriminate Bad|exact R]. Qed.
End QSK.
Module QwE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import Qpy Q1c QvR.
Import alist.
Import Qvt Qrv Qvw Qs9 QpM QJ.
  Definition YdGF(k:word 64)(n:N):bool:=(w2n k+8*n<=?24)||((48<=?w2n k)&&(w2n k+8*n<=?280)).
Definition YdGG(v:exp 64):bool:=match v with RField i(Var Local x)=>(i=?0)&&bool_decide(x=strlit "dest") |_=>false end.
Definition field_mark(p:prog 64):bool:=match p with|panLang.Store dst v=>match Ykr dst with Some k=>negb(if YdGG v then YdGF k 1 else match Yd9u v with Some n=>YdGF k n|None=>false end) |None=>false end|StoreByte dst _=>match Ykr dst with Some k=>negb((w2n k+8<=?24)||((48<=?w2n k)&&(w2n k+8<=?280))) |None=>false end|_=>false end.
Definition YdGH(x:varname)(sh:shape):bool:=if bool_decide(x=strlit "dest")then match sh with Comb[One;One;One;One]=>true|_=>false end else true.
Local Opaque Yi.
  Lemma YdGI(x:v 64):shape_of x=One ->length(flatten x)=1%nat.
Proof. destruct x;cbn;intro H;try reflexivity;discriminate H. Qed.
  End QwE.
Module QaeM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN Qaa QZ Qap Qx4 QpM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QEg.
  Definition YdGJ {F}(s:state 64 F)(ev fp:word 64):=exists mem len cap:word 64,Yl s ev 24=panSem.Word mem/\Yl s ev 32=panSem.Word len/\Yl s ev 40=panSem.Word cap/\ w2n mem+w2n cap<=w2n fp/\w2n len<=w2n cap.
Inductive chain_fmi {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:= |fmi_base ev:chain_fmi s base base ev|fmi_link rec ev parent prev m56:w2n rec+104<=w2n ev ->YH ev ->w2n ev+280<=w2n prev ->w2n prev+104<=w2n parent ->YH parent ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->Yl s rec 56=panSem.Word m56 ->YdGJ s parent m56 ->chain_fmi s base prev parent ->chain_fmi s base rec ev.
Lemma YdGK {F}(s t:state 64 F)base rec ev:chain_fmi s base rec ev -> (forall a,YNa rec ev a ->memory t a=memory s a) ->chain_fmi t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev m56 B R G1 G2 Rp P V M Fm Tail IH];intros Keep;[constructor|].
destruct(Yuu ev R)as(Hi&_);destruct(Yuu parent Rp)as(Hp&_).
assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->Yl t rec k=Yl s rec k).
{ intros k Kk;unfold Yl;apply Keep;unfold YNa,YcMZ;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
assert(Par:forall k,k<=40 ->Yl t parent k=Yl s parent k).
{ intros k Kk;unfold Yl;apply Keep;left;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia. }
apply(fmi_link t base rec ev parent prev m56 B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- destruct Fm as(mem&len&cap&M24&M32&M40&L1&L2);exists mem,len,cap;rewrite !Par by lia;repeat split;assumption.
- apply IH;intros a A;apply Keep;left;right.
destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in*;lia.
Qed.
  Lemma YdGL {F}(s:state 64 F)base rec ev parent prev m56:chain_fmi s base rec ev ->rec<>base ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->Yl s rec 56=panSem.Word m56 ->YdGJ s parent m56/\chain_fmi s base prev parent.
Proof.
intros Ch Nb P V M;destruct Ch as[|rec ev parent' prev' m56' _ _ _ _ _ P' V' M' Fm Tail];[congruence|].
rewrite P in P';rewrite V in V';rewrite M in M';injection P' as<-;injection V' as<-;injection M' as<-;exact(conj Fm Tail).
Qed.
  End QaeM.
Module QaeN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QZ Qap Qx4 QpM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QEg QaeM.
  Definition YdGM {F}(s:state 64 F)(ev:word 64):=exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ YdGJ s ev fp/\w2n fp<=w2n sp.
Definition YdGN(ev a:word 64):=a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w.
Lemma YdGO {F}(s t:state 64 F)ev fp fp':YdGJ s ev fp ->(forall a,YdGN ev a ->memory t a=memory s a) ->w2n fp<=w2n fp' ->YdGJ t ev fp'.
Proof.
intros(mem&len&cap&M24&M32&M40&L1&L2)Keep Le;exists mem,len,cap;unfold Yl in*.
rewrite !Keep by(unfold YdGN;tauto);repeat split;try assumption;lia.
Qed.
    Theorem pop_transfer {F}(s t:state 64 F)base rec ev parent prev kind m48 m56:chain_fmi s base rec ev ->rec<>base ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->Yl s rec 16=panSem.Word kind ->Yl s rec 48=panSem.Word m48 ->Yl s rec 56=panSem.Word m56 ->w2n m56<=w2n m48 -> (forall a,YdGN parent a ->memory t a=memory s a) ->(forall a,YNa prev parent a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m48) ->YdGM t parent/\chain_fmi t base prev parent.
Proof.
intros Ch Nb P V _ _ M Ord KeepF KeepM Fp Sp.
destruct(YdGL s base rec ev parent prev m56 Ch Nb P V M)as(Fm&Tail).
split;[exists m56,m48;repeat split;try assumption;exact(YdGO s t parent m56 m56 Fm KeepF(N.le_refl _))|].
exact(YdGK s t base prev parent Tail KeepM).
Qed.
      End QaeN.
Module QIQ.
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
Import QT QN QU Qa1 Qam QkO QaA QbX QdS QcL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaN Qt7 Qma Qhw QQ Qag QJ QEM QAH QCU QbI Qap Qx4 QpM Qeh Qs9 Qs1 Qvt QIy Qqa QcS Qrr QbQ QmR QwL QnH Qav QEg QJx QId QJM.
Import Parameters.
Import alignment.
  Lemma YdGP {F}(s t:state 64 F)base oev ocont rec0 ev0 kind msg fp sp len gas bank ret:mapped s ->Yx3 s base oev ocont rec0 ev0 ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n rec0 ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->empty_word s ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists(child rec:word 64),ret=ValWord child/\w2n child+280<=w2n sp/\w2n rec+104<=w2n child/\YH child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ Yl t rec 0=panSem.Word ev0/\Yl t rec 8=panSem.Word rec0/\Yl t rec 16=panSem.Word kind/\ marked_chain t base rec0 ev0/\Yl t base 0=panSem.Word oev/\Yl t base 8=panSem.Word ocont.
Proof.
intros M Placed K Msg Fp Sp Low Order Floor Place Room Len Fit Gas Bank Empty Run.
pose proof Placed as(Ev&Cc&Chain&O0&O8).
pose proof(YdAB s base rec0 ev0 Chain)as Fc.
destruct(YcMa s base rec0 ev0 Fc)as(B0&R0);destruct(Yuu ev0 R0)as(Hi0&_).
destruct(YcMX s t ev0 rec0 kind msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order ltac:(lia)Place Room Len Fit Gas Bank Empty Run)as(child&rec& -> &Record&Gap&Below&Evt&Rt&L0&L8&L16&Keep).
assert(Kept:forall a,YNa rec0 ev0 a ->memory t a=memory s a)by(intros a C;apply Keep;unfold YNa,YcMZ in C;lia).
assert(Base:forall k,k<=16 ->Yl t base k=Yl s base k).
{ intros k Kk;unfold Yl;apply Keep;destruct(YcMb s base rec0 ev0 Fc)as[<-|Far].
- rewrite(cell_offset rec0 ev0 k R0 B0 ltac:(lia));lia.
- rewrite(YcMd s base rec0 ev0 k Fc ltac:(lia));lia. }
exists child,rec;refine(conj eq_refl(conj Gap(conj Below(conj Record(conj Evt(conj Rt(conj L0(conj L8(conj L16(conj _(conj _ _))))))))))).
- exact(YdAD s t base rec0 ev0 Chain Kept).
- rewrite Base by lia;exact O0.
- rewrite Base by lia;exact O8.
Qed.
Example frame_start_fragment:Y1w(Yh guestFn_frame_start)=true/\decls_good YpF(Yh guestFn_frame_start)=true/\ excludes_site mark_store neutral(Yh guestFn_frame_start)=true/\excludes_site mark_store neutral Yf5=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjY.
  Definition YdGQ:list funname:=map strlit["frame_mem_alloc";"frame_mem_release";"mem_init"].
Definition YdGR:list funname:=map strlit["mem_init"; "frame_mem_alloc"; "frame_mem_release"; "extend_memory"; "charge_with_memory"; "frame_new";
"op_keccak"; "op_mstore"; "op_mstore8"; "op_mload"; "op_mcopy"; "op_log"; "copy_from_buffer";
"op_calldatacopy"; "op_codecopy"; "op_extcodecopy"; "op_returndatacopy"; "op_return"; "op_revert";
"op_dispatch"; "frame_open"; "finish_child"; "run_frames"; "start_child"; "process_message";
"process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call";
"op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition YdGS(f:funname):bool:=neutral f&&negb(existsb(fun g=>bool_decide(g=f))YdGR).
Example fp_closed:List.forallb(Qag.entry_ok(strlit "frame_mem_ptr")YdGS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_fp:keeps_key(strlit "frame_mem_ptr")YdGS Yf5=true.
Proof. vm_compute;reflexivity. Qed.
  Import Qnk QId.
  Example frame_start_sp:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\check_live false(Yh guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdGT:YrL(Yh guestFn_frame_start).
Proof. intros k In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Theorem marked_start_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdAL Rr fs_ok)root(start s t:state 64 F)msg kind ret base oev ocont rec0 ev0 m48 m56:code start=Yi ->YqZ root=true ->decls_good YpF root=true ->Yth YpF start ->YNO start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->mapped s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->kind<>n2w 0 ->empty_word s ->Yiz s YfL ->Ya s(strlit "child_mark")m48 ->Ya s(strlit "child_mem_mark")m56 ->w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->Yx3 s base oev ocont rec0 ev0 ->YeK(w2n rec0)(globals s) -> (forall p w rec,Rr p w ->Y1w p=true ->excludes_site YFp neutral p=true ->check_live false p=true ->YrL p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YeK(w2n rec)(globals w) ->YdAG p w) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists(child rec:word 64),w2n child+280<=w2n rec0/\Yx3 t base oev ocont rec child/\YeK(w2n rec)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&Fa&Da&Xa&La).
destruct frame_start_fragment as(Fs&Ds&Xs&Xmp).
assert(GlR:forall p w,reached root start p w ->Yth YpF w)by(intros p w P;exact(proj1(YcMy YpF guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YNO w).
{ intros p w P;destruct Es as(x&Gx&Sx);destruct(Yd9r root start p w _ _ P Gx)as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&endst& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(s0:=st)in Body end.
destruct(YdO Yf5 _ s0 endst ret(fun a b x Bad=>YiM Yf5 eq_refl a b _ Bad)Body)as(u&Prefix&Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::YfL) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn[YfL List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals u)?key]=>rewrite(Ybg key Yf5 eq_refl _ _ _ Prefix Logic.I)end;unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:Ya u(strlit "cm")msg/\Ya u(strlit "kind")kind).
{ split;unfold Ya;rewrite Keep_u by(cbn;auto);assumption. }
destruct(YPm _ _ _ _ _ _ _ Guard)as(G&Skip).
assert(Rs0:reached root start(Seq Yf5(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(Yh guestFn_start_child)s(Seq Yf5(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start Yf5 s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq Yf5(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr Yf5 s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Skip.
destruct(YrT _ _ _ _ _ _ Skip)as(args&pc&ls&sh&value&opened&A&L&Call&Rest).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call)as Normal.
assert(Ru:exists q,reached root start(Seq q YnP)u/\reached(Yh guestFn_start_child)s(Seq q YnP)u/\Rr(Seq q YnP)u/\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcRl g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcRl g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcRl g q _ _ _ eq_refl Guard))end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo&Ru&RuL&RuR&Nq).
assert(Rentry:reached root start YnP(set_locals(locals u)opened))by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr YnP(set_locals(locals u)opened))by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn[eval extra.OPT_MMAP]in A;rewrite(proj1 U),(proj2 U)in A;injection A as<-.
assert(Mu:mapped u)by exact(YI _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),Yae7 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st)in Call end.
  assert(P0:Yx3 s0 base oev ocont rec0 ev0)by exact(YMq s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:YeK(w2n rec0)(globals s0))by(unfold s0;cbn[set_locals globals];exact Order).
assert(C1:code s0=Yi)by(unfold s0;cbn[set_locals code];exact C).
destruct(YdAI Yf5 s0 s0 u Yf5 None base oev ocont rec0 ev0 C1(Y6i root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF Yf5 s0 rec0 RrP Fp Xp Lp YdAQ(proj1(proj2 P0))O0)Prefix)as(Pu&_).
pose proof(Y2Q Yf5 s0 u(w2n rec0)None C1 Xp Lp YdAQ O0 Prefix I)as Su.
  assert(Om0:YeK(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn[set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(Y2Q Yf5 s0 u(w2n msg)None C1 Xp Lp YdAQ Om0 Prefix I)as(fp&sp&Fpu&Spu&Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))by exact(Yao(strlit "frame_mem_ptr")YdGS fp_closed(Yf5,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn[set_var set_locals globals]in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(Yl u msg 120)as[len]eqn:Len;destruct(Yl u msg 40)as[gas]eqn:Gas;destruct(Yl u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' &sp' &Fg&Sg&O');rewrite Fpu in Fg;injection Fg as<-;rewrite Spu in Sg;injection Sg as<-.
assert(K:Ya frame(strlit "kind")kind/\Ya frame(strlit "msg")msg)by(split;unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) ||change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU&_).
pose proof(YH7 frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:empty_word frame).
{ destruct Ew as(w&Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(Yao(strlit "evm_empty")YdAS empty_closed(Yf5,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(YdGP frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu)) (YMq u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)as(child&rec& -> &Gap&Below&Record&Evt&Rt&N0&N8&N16&Tail&B0&B8).
destruct(YbqZ frame opened _(proj1 Mu)Call)as(_& (rec' &Rc&So)).
rewrite Rt in Rc;injection Rc as<-.
  set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=Yi).
{ change(code opened=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(YI _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:Yiz entry(strlit "csnap"::YfL)).
{ intros k[<-|In].
- pose proof(YbG1(strlit "csnap")Yf5 eq_refl s0 u None Prefix Logic.I)as Shape.
unfold YLC,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w&W);exists w;unfold Ya;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)as(entry2&final&out&At2r&Me2&Ge2&F48&F56&F0&Upper&Body2&End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,YNa rec0 ev0 a \/w2n rec0<=w2n a ->~Qnk.YIJ rec a).
{ intros a Where(off&Off& ->).
unfold YNa,YcMZ in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(YcMa opened base rec0 ev0(YdAB opened base rec0 ev0 Tail))as(Bt&_).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(YdAD opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(YdAB opened base rec0 ev0 Tail)as Fc.
rewrite(YcMd opened base rec0 ev0 k Fc ltac:(lia));destruct(YcMb opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(YcMa opened base rec0 ev0 Fc);lia. }
assert(P2:Yx3 entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+rewrite F0 by auto;exact N0.
+rewrite F0 by auto;exact N8.
+rewrite F0 by auto;exact N16.
+exact Nz.
+apply F48;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+apply F56;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+exact L1.
+exact L2.
+exact L3.
+lia.
+exact Tail2.
- split;unfold Yl;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF&LvF).
destruct(YdAI(Yh guestFn_frame_start)entry2 entry2 final(Yh guestFn_frame_start)_ base oev ocont rec child(proj1 Me2) (Y6i root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2(ResF _ entry2 rec At2r Fs XsF LvF YdGT ltac:(rewrite Ge2;exact Rt)ltac:(rewrite Ge2;exact So))Body2)as(Pf&_).
pose proof(Y2Q YnP entry endst(w2n rec)_ Ce Xa La YdAR So Rest I)as Send.
injection End2 as Mend Gend.
exists child,rec;split;[lia|split;[|exact Send]].
exact(YMq endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl(YMq final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End QIQ.
Module QBf.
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
Import QT QN QU QkO QaA QbX QdS QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QQ QJ Qaf QEM QCU.
Import QbI Qap Qx4 QpM Qeh Qs9 Qs1 Qvt QIy Qqa QcS QmR QwL QnH Qav QEg QJx QIQ QdS Qc0 ProtectedGlobal QEV QaA.
Import Parameters.
Import alignment.
Lemma YdGU {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma YdGV {F}(s:state 64 F)x v k w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma YdGW {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma YdGX:FLOOKUP Yi(strlit "frame_mem_release")=Some([(strlit "m",One)],(Yh guestFn_frame_mem_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdGY {F} pc ls rt(s t:state 64 F)m v:lookup_code Yi(strlit "frame_mem_release")[ValWord m]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->globals t=globals s|+ (strlit "frame_mem_ptr",ValWord m) /\memory t=memory s.
Proof.
unfold lookup_code;rewrite YdGX;destruct(_&&_)%bool;[intros[= <- <- <-]E|discriminate].
unfold Yh in E;cbn[guestFn_frame_mem_release body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E.
match type of E with context[eval ?entry ?ex]=>assert(V:eval entry ex=Some(ValWord m))by(change(FLOOKUP(FEMPTY|+ (strlit "m",ValWord m))(strlit "m")=Some(ValWord m));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_);[injection E as<- <-;auto|discriminate E].
Qed.
Fixpoint strip_decs(n:nat)(p:prog 64):prog 64:=match n,p with S n,Dec _ _ _ b=>strip_decs n b|_,_=>p end.
Definition YdGZ:=strip_decs 11(Yh guestFn_finish_child).
Definition Yvx:=match YdGZ with Seq a _=>a|_=>panLang.Skip end.
Definition Yyz:=match YdGZ with Seq _(Seq _(Seq _(Seq d _)))=>d|_=>panLang.Skip end.
Definition YJL:=match YdGZ with Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ g)))))=>g|_=>panLang.Skip end.
Definition ld(k:N):exp 64:=panLang.Load One(increment(strlit "rec")(n2w k)).
Example finish_body_shape:Yh guestFn_finish_child=Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev")) (Dec(strlit "parent")One(ld 0)(Dec(strlit "kind")One(ld 16)(Dec(strlit "msg")One(ld 40) (Dec(strlit "new_account_charged")One(ld 64)(Dec(strlit "child_mark")One(ld 48)(Dec(strlit "child_mem_mark")One(ld 56) (Dec(strlit "out_start")One(ld 72)(Dec(strlit "out_size")One(ld 80)(Dec(strlit "contract_address")One(ld 88) (Seq Yvx(Seq Y7B(Seq YZ2(Seq Yyz(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL)))))))))))))))).
Proof. vm_compute;reflexivity. Qed.
Example finish_fragments:Y1w Yvx=true/\decls_good YpF Yvx=true/\excludes_site mark_store neutral Yvx=true/\ no_return Yvx=true/\keeps_local(strlit "rec")Yvx=true/\keeps_local(strlit "parent")Yvx=true/\ keeps_local(strlit "child_mark")Yvx=true/\keeps_local(strlit "child_mem_mark")Yvx=true/\ Y1w Yyz=true/\decls_good YpF Yyz=true/\excludes_site mark_store neutral Yyz=true/\ no_return Yyz=true/\keeps_local(strlit "child_mark")Yyz=true/\keeps_local(strlit "child_mem_mark")Yyz=true/\ Y1w YJL=true/\decls_good YpF YJL=true/\excludes_site mark_store neutral YJL=true/\ YJL=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yvx Yyz YJL YdGZ strip_decs ld Y7B YZ2.
Ltac hw:=repeat first[exact(YdGW _ _ _)|(apply YdGV;[|discriminate])].
Lemma YdGa {F}(w:state 64 F)rec k v c:Ya w(strlit "rec")rec ->eval w(ld k)=Some v ->Yl w rec k=panSem.Word c ->v=ValWord c.
Proof.
intros H E G;destruct(Y0j _ _ _ _(Ybj _ _ _(n2w k)H)E)as(x& -> &M).
change(Yl w rec k=panSem.Word x)in M;rewrite G in M;injection M as ->;reflexivity.
Qed.
  Import Qnk Qqa QmR QnH.
Example finish_sp:excludes_site YFp neutral Yvx=true/\check_live false Yvx=true/\ excludes_site YFp neutral Yyz=true/\check_live false Yyz=true/\ excludes_site YFp neutral YJL=true/\check_live false YJL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdGb:YrL Yvx.
Proof. intros k In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdGc:YrL Yyz.
Proof. intros k In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YdGd:YrL YJL.
Proof. intros k In;cbn[YKZ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdGU _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdAL Rr fs_ok)root(start s t:state 64 F)base oev ocont rec ev ret:code start=Yi ->YqZ root=true ->decls_good YpF root=true ->Yth YpF start ->YNO start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->Yx3 s base oev ocont rec ev ->rec<>base ->YeK(w2n rec)(globals s) -> (forall p w rec,Rr p w ->Y1w p=true ->excludes_site YFp neutral p=true ->check_live false p=true ->YrL p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->YeK(w2n rec)(globals w) ->YdAG p w) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists prev parent,Yx3 t base oev ocont prev parent/\YeK(w2n prev)(globals t) /\w2n ev+280<=w2n prev.
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Yth YpF w)by(intros p w P;exact(proj1(YcMy YpF guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YNO w).
{ intros p w P;destruct Es as(x&Gx&Sx);pose proof(Yd9r root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdGa st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdGa st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YdGa st rec0 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdGa st rec0 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,Yx3 u11 base oev ocont prev parent/\YeK(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev).
{ destruct Final as(pr&pa&Pl&Ord&Rest);exists pr,pa;rewrite Gend.
split;[exact(YMq _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq Yvx(Seq Y7B(Seq YZ2(Seq Yyz(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq Yvx(Seq Y7B(Seq YZ2(Seq Yyz(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:YeK(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yx3 w base oev ocont rec0 ev0)by exact(YMq s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->YNa rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YNa,YcMZ;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(Yvx,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Yvx,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y7B,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y7B,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YZ2,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YZ2,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(Yyz,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Yyz,a)Nq _ _ Bad x eq_refl)).
  pose proof(YdO Yvx _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Rpre:reached root start Yvx w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr Yvx w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdAI Yvx w w y1 Yvx None base oev ocont rec0 ev0 Cw(Y6i root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF Yvx w rec0 RrPre Fp SXp SLp YdGb(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1&Keep1).
assert(Lk:forall key,keeps_local key Yvx=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeO key(Yvx,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:Yl y1 rec0 0=panSem.Word parent)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yl y1 rec0 16=panSem.Word kind)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:Yl y1 rec0 48=panSem.Word m48)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:Yl y1 rec0 56=panSem.Word m56)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
  pose proof(YdO Y7B _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(YdO YZ2 _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
destruct(YdAJ y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as(prev' &m48' &m56' &P3&Gap' &G48' &G56' &L1' &L2' &L3' &Mem3).
rewrite G48 in G48';injection G48' as<-;rewrite G56 in G56';injection G56' as<-.
assert(Ry3:reached root start(Seq Yyz(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(YcMU _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcMU _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:YeK(w2n prev')(globals y3)).
{ destruct(Y2Q Yvx w y1(w2n rec0)None Cw SXp SLp YdGb ZOw A1 I)as(zfp&zsp&ZF1&ZS1&ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq Yyz(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
  pose proof(YdO Yyz _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Rpost:reached root start Yyz y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr Yyz y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdAI Yyz y3 y3 y4 Yyz None base oev ocont prev' parent(YN _ _ C0 _ _ Rpost)(Y6i root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF Yyz y3 prev' RrPost Fq SXq SLq YdGc(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4&_).
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeO _(Yyz,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeO _(Yyz,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(YN _ _ C0 _ _ Ry4)as Cy4.
  pose proof E15 as E15'.
pose proof(YrT _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCq pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YJL)y5)by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(YN _ _ C0 _ _ Ry5)as Cy5.
  pose proof E16 as E16'.
pose proof(YrT _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdGY pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start YJL y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr YJL y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:YeK(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:Yx3 y6 base oev ocont prev' parent).
{ apply(YdAE y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
  pose proof(YdAI YJL y6 y6 _ YJL _ base oev ocont prev' parent(YN _ _ C0 _ _ Ry6)(Y6i root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6(ResF YJL y6 prev' RrY6 Ft SXt SLt YdGd(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend&_).
rewrite Tail in E17.
pose proof(YrT _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
pose proof(YN _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(Yuj _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
exists prev',parent;split;[|split;[|exact Gap']].
- refine(YMq _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn[globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
Qed.
End QBf.
Module RunInv.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QcI Qaf Qwl QbI Qbs Qvw Qaq.
Open Scope N_scope.
  Definition is_leaf(p:prog 64):bool:=match p with Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|panLang.Call _ _ _|DecCall _ _ _ _ _=>false|_=>true end.
Section RunInv.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->P t.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->YJ p f args ->entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->P z.
End RunInv.
End RunInv.
Module QwV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QaN QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr Qcf QCO Qi9.
Import QbN Ql1 Qav Qpy Qbs Qxa Q1c QSK QvR.
  Definition YdGe:=[strlit "charge_with_memory";strlit "op_mcopy";strlit "copy_from_buffer";strlit "op_call";strlit "op_callcode";strlit "op_create";strlit "op_create2";strlit "op_delegatecall";strlit "op_extcodecopy";strlit "op_keccak";strlit "op_log";strlit "op_return";strlit "op_returndatacopy";strlit "op_revert";strlit "op_staticcall"].
Definition YdGf:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory"))) (grow_preparation 15(List.flat_map(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>source_callees b|None=>[]end)YdGe)).
Definition YdGg:=Ydz YdGf.
Lemma YdGh:forallb(YaD YSP YdGg)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint quote_path2(active:bool)(p:prog 64):bool:=if excludes_site YSP YdGg p then true else negb(YSP p) &&match p with|Seq a b=>framed YdG7 a&&quote_path2 active a&&quote_path2 active b|If _ a b=>quote_path2 active a&&quote_path2 active b|Dec k _ _ b=>negb(bool_decide(k=YdG7)) &&quote_path2 active b|DecCall k _ f _ b=>YdGg f&& (if bool_decide(k=YdG7)then(bool_decide(f=strlit "extend_memory_cost2")||bool_decide(f=strlit "extend_memory_cost1")) &&quote_path2 true b else quote_path2 active b) |panLang.Call(Some(None,None))f[RField i(Var Local k)]=>active&&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=YdG7) |_=>false end.
Example cm_quote_sites:forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>quote_path2 false b|None=>false end)YdGe=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdGi {F}(s u:state 64 F)args b ls rt rv:code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost1")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->YdG8 true(set_var YdG7 rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdFz(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
Qed.
Theorem YdGj {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),code s=Yi ->YdG8 active s ->reached p s Ydm t ->YdG9 t.
Proof.
induction p;intros active Check start0 t C Track At;cbn[quote_path2]in Check;match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site YSP YdGg p)eqn:Free end;try solve[exfalso;pose proof(YaR _ _ YdGh _ _ _ _ C Free At)as Bad;assert(Mark:YSP Ydm=true)by reflexivity;congruence;discriminate];rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;apply Bool.negb_true_iff in Unmarked;destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(q&u&Step&More)];try solve[subst;assert(Mark:YSP Ydm=true)by reflexivity;congruence];assert(Cu:code u=Yi)by exact(YfE _ _ _ _ C Step);repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply YdFC in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(YdGA active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L]R];inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu| |exact More]. apply(YdGA active start0);[eapply Ybg;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn]Id]K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(YdGC start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ YdGh _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(YaR _ _ YdGh _ _ _ _ Cu Clean More)as Bad;assert(Mark:YSP Ydm=true)by reflexivity;congruence;discriminate.
+destruct(bool_decide(_=YdG7))eqn:Key in Rest.
*apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply YdGB|eapply YdGi];eassumption.
*eapply IHp;[exact Rest|exact Cu| |exact More]. apply(YdGA active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
  Corollary YdGk {F} f ps b sh(s t:state 64 F):In f YdGe ->FLOOKUP Yi f=Some(ps,(b,sh)) ->code s=Yi ->reached b s Ydm t ->YdG9 t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(YdGj _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
  Lemma YdGl(mem len cap fp sp d:word 64):w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->w2n len<=w2n cap ->w2n d<274877906944 ->w2n len+w2n d<1099511627776/\w2n cap<1099511627776.
Proof. intros;change scratchEnd with 2965299200 in*;lia. Qed.
End QwV.
Module QaeO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import QeM Qwf Qpy QvR.
Local Opaque Yi evaluate.
Definition YdGm:prog 64:=match Yh guestFn_extend_memory_cost1 with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ p))))))))=>p|_=>panLang.Skip end.
Lemma YdGn {F}(s t:state 64 F)before after fee delta:code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->evaluate(YdGm,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->fee<>Ykj ->w2n after<=w2n before+w2n delta.
Proof.
intros C B A Run Fin.
unfold YdGm,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(if w2n before<? w2n after then n2w 0 else n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(_<? _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail;destruct(N.ltb_spec(w2n before)(w2n after))as[L|L];[|lia].
quote_bind Tail C Args Look Child Next.
lazymatch type of Tail with evaluate(_,?st)=_=>let H:=fresh in assert(H:code st=Yi)by assumption;quote_bind Tail H Args2 Look2 Child2 Next2 end.
destruct(YdFx _ _ _ _ _ _ Tail)as[Max|(_&Last)].
{ injection Max as<- <-;contradiction. }
apply Yvs in Last.
assert(Keep:Ya mid0(strlit "after")after/\Ya mid0(strlit "before")before).
{ unfold mid0,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keep as[Af Be].
lazymatch type of Last with eval _(panLang.RStruct[?cost;_])=_=>remember cost as fe in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Be in Last;destruct(eval mid0 fe)as[costval|]in Last;[|discriminate Last]end.
injection Last as _ Eq;subst delta;rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End QaeO.
Module Qwx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qwf Qpy QeL QvR.
Local Opaque Yi evaluate.
Lemma YdGo {F}(s t:state 64 F)x y out:Ya s(strlit "a")x ->Ya s(strlit "b")y ->evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out<>ValWord Ykj ->exists sum,out=ValWord sum/\w2n sum=w2n x+w2n y.
Proof.
intros X Y E Fin;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum&u&Val&Run&_).
destruct(YB5 _ _ _ _ Val)as(a&b&V&U& ->).
change(FLOOKUP(locals s) (strlit "a")=Some(ValWord a))in V;rewrite X in V;injection V as<-.
change(FLOOKUP(locals s)(strlit "b")=Some(ValWord b))in U;rewrite Y in U;injection U as<-.
set(st:=set_var(strlit "s") (ValWord(x+y)%w)s)in*.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+y)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval st(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(if w2n(x+y)%w<? w2n x then n2w 1 else n2w 0)))by(cbn[eval];rewrite S,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as branch;destruct(N.ltb_spec(w2n(x+y)%w) (w2n x)).
- change(Some(ValWord(n2w 18446744073709551615))=Some out)in branch;injection branch as<-.
contradiction.
- change(evaluate(panLang.Return(Var Local(strlit "s")),st)=(Some(panSem.Return out),u))in branch.
apply Yvs in branch;change(FLOOKUP(locals st) (strlit "s")=Some out)in branch;rewrite S in branch;injection branch as<-;exists(x+y)%w;split;[reflexivity|].
unfold word_add in*;rewrite w2n_n2w in*;pose proof(w2n_lt x)as Xb;pose proof(w2n_lt y)as Yb.
destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Over];[now apply N.mod_small|].
assert(W:(w2n x+w2n y)mod dimword 64=w2n x+w2n y-dimword 64).
{ replace(w2n x+w2n y)with((w2n x+w2n y-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by lia;apply N.mod_small;lia. }
lia.
Qed.
End Qwx.
Module QaeP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import Qwx.
Lemma YdGp {F}(s t:state 64 F)x z:code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->z<>Ykj ->w2n z mod 32=0.
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as<-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia);exact Z.
- destruct(Ybd _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply Yvs in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdGo en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w&Eq&Exact)end.
injection Eq as<-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod(w2n x)32 ltac:(discriminate))as Parts;fold r in Parts.
replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End QaeP.
Module QaeQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qwf Qpy QaeP QvR.
Local Opaque Yi evaluate.
Lemma YdGq {F}(s mid:state 64 F)vs pc ls rt val:code s=Yi ->lookup_code(code s)(strlit "ceil32")vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->forall z,val=ValWord z ->z<>Ykj ->w2n z mod 32=0.
Proof.
intros C L Body z ->Fin.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool eqn:Test in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Test as[_ Types];apply bool_decide_spec in Types.
inversion Types as[|? arg ? rest Shape More];subst;inversion More;subst.
destruct arg as[[x]| |];try discriminate Shape.
lazymatch type of Body with evaluate(_,?en)=_=>exact(YdGp en mid x z C eq_refl Body Fin)end.
Qed.
Theorem YdGr {F}(s t:state 64 F)rv:code s=Yi ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->exists fee delta:word 64,rv=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta mod 32=0.
Proof.
intros C Run;unfold Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=Yi)by assumption;let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval&curout&Read&Tail&_);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=Yi)by assumption end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C1:code st=Yi)by assumption end.
quote_bind Run C1 ArgsB LookB CallB TailB.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C2:code st=Yi)by assumption end.
quote_bind Run C2 ArgsA LookA CallA TailA;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_|- _=>destruct(YdFy st x y H)as(before&after&Bef&Aft&Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=Yi)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memory_gas_cost")=Some([(strlit "size",One)],(Yh guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=Yi)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord Ykj)by(intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);pose proof(YdFv en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply Yvs in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _(panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;try(subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE)end.
injection Run as<-;exists f,(after-before)%w;split;[reflexivity|].
assert(Nonsat:forall w:word 64,w2n w<=w2n after ->w<>Ykj).
{ intros w Wle ->;change(18446744073709551615<=w2n after)in Wle;lia. }
assert(BA:w2n before mod 32=0).
{ eapply(YdGq _ _ _ _ _ _ _ C1 LookB CallB before);[|apply Nonsat;lia].
cbn[eval]in Bef;unfold mid4,mid3 in Bef;cbn[set_var set_locals locals]in Bef;rewrite !FLOOKUP_UPDATE in Bef;injection Bef as BeforeEq;exact BeforeEq. }
assert(AA:w2n after mod 32=0).
{ eapply(YdGq _ _ _ _ _ _ _ C2 LookA CallA after);[|apply Nonsat;lia].
cbn[eval]in Aft;unfold mid4 in Aft;cbn[set_var set_locals locals]in Aft;rewrite FLOOKUP_UPDATE in Aft;injection Aft as AfterEq;exact AfterEq. }
rewrite word_sub_w2n by(apply WORD_LS;lia).
pose proof(N.div_mod(w2n before)32 ltac:(discriminate));pose proof(N.div_mod(w2n after)32 ltac:(discriminate)).
replace(w2n after-w2n before)with((w2n after/32-w2n before/32)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End QaeQ.
Module QaeR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qpy QvR QaB QaO QaeQ.
  Definition YdGs(v:panSem.v 64):=exists fee delta:word 64,v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944/\w2n delta mod 32=0.
Lemma YdGt {F}(s t:state 64 F)k sh es p rv:code s=Yi ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->exists f d(mid last:state 64 F),w2n d<137438953472/\w2n d mod 32=0/\code mid=Yi/\locals mid=locals s|+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=Yi)by exact C end.
destruct(YdFz _ _ _ Ce Body)as(f&d& -> &Bound).
destruct(YdGr _ _ _ Ce Body)as(f' &d' &Eq&Ald);injection Eq as<- <-.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem YdGu {F}(s t:state 64 F)rv:code s=Yi ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->YdGs rv.
Proof.
intros C Run;destruct(YdGt _ _ _ _ _ _ _ C Run)as(a&x&m&u&X&AX&Cm&Lm&Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply YdFx in Tail as[Early|(_&Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as<-;exists a,x;split;[reflexivity|split;[lia|exact AX]]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved&q&Read&B&_).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaG store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(YdGt _ _ _ _ _ _ _ Cv After)as(b&y&m2&u2&Y&AY&Cm2&Lm2&Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(YaG store _ _ _ _ eq_refl Rest)as(fin&Second&Last)end.
pose proof(proj1(Ybr _ _ _ _ First))as Lv.
pose proof(proj1(Ybr _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply YdFx in Last as[Early|(_&Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as<-;exists b,y;split;[reflexivity|split;[lia|exact AY]]. }
apply Yvs in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0)in Last;injection Last as<-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
assert(W:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite W;split;[lia|rewrite N.Div0.add_mod,AX,AY;reflexivity].
Qed.
End QaeR.
Module Qyk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import QU Qap Qa2 Qpy Qa7 QaN QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO Qi9.
Import QbN Qav Qpy Qbs Qxa Q1c QvR QwV QaeR QaeQ.
  Definition YdGv {F}(active:bool)(s:state 64 F):=active=true ->exists fee d,FLOOKUP(locals s)YdG7=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944/\w2n d mod 32=0.
Definition YdGw {F}(s:state 64 F):=exists d,Ya s(strlit "expand_by")d/\w2n d<274877906944/\w2n d mod 32=0.
Lemma YdGx {F}active(s t:state 64 F):FLOOKUP(locals t)YdG7=FLOOKUP(locals s)YdG7 ->YdGv active s ->YdGv active t.
Proof. intros E H On;destruct(H On)as(f&d&Pair&Bound);exists f,d;rewrite E;exact(conj Pair Bound). Qed.
Lemma YdGy {F}(s u:state 64 F)args b ls rt rv:code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost2")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->YdGv true(set_var YdG7 rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdGu(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound&Al);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Bound Al)].
Qed.
Lemma YdGz {F}(s u:state 64 F)args b ls rt rv:code s=Yi ->QJ.entry_call s(strlit "extend_memory_cost1")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->YdGv true(set_var YdG7 rv(set_locals(locals s)u)).
Proof.
intros C(vs&_&L&_)Run _.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
destruct(YdFz(set_locals ls(dec_clock s))u _ C Run)as(f&d& -> &Bound).
destruct(YdGr(set_locals ls(dec_clock s))u _ C Run)as(f' &d' &Eq&Al);injection Eq as<- <-.
exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[lia|exact Al]].
Qed.
Lemma YdH0 {F}(s t:state 64 F)b ls rt:code s=Yi ->YdGv true s ->QJ.entry_call s(strlit "extend_memory")[Y6g]b ls rt ->reached b(set_locals ls(dec_clock s))Ydm t ->YdGw t.
Proof.
intros C T(vs&Args&L&_)At;destruct(T eq_refl)as(f&d&P&Bound&Al).
cbn[Y6g extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite<-(YdG6 en t C At)end;exists d;split;[reflexivity|exact(conj Bound Al)].
Qed.
Local Opaque YSP excludes_site Ydm.
Theorem YdH1 {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),code s=Yi ->YdGv active s ->reached p s Ydm t ->YdGw t.
Proof.
induction p;intros active Check start0 t C Track At;cbn[quote_path2]in Check;match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site YSP YdGg p)eqn:Free end;try solve[exfalso;pose proof(YaR _ _ YdGh _ _ _ _ C Free At)as Bad;assert(Mark:YSP Ydm=true)by reflexivity;congruence;discriminate];rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;apply Bool.negb_true_iff in Unmarked;destruct(Ya3 _ _ _ _ At)as[(Eq&_)|(q&u&Step&More)];try solve[subst;assert(Mark:YSP Ydm=true)by reflexivity;congruence];assert(Cu:code u=Yi)by exact(YfE _ _ _ _ C Step);repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply YdFC in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(YdGx active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L]R];inversion Step;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu| |exact More]. apply(YdGx active start0);[eapply Ybg;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn]Id]K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(YdH0 start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ YdGh _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(YaR _ _ YdGh _ _ _ _ Cu Clean More)as Bad;assert(Mark:YSP Ydm=true)by reflexivity;congruence;discriminate.
+destruct(bool_decide(_=YdG7))eqn:Key in Rest.
*apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply YdGy|eapply YdGz];eassumption.
*eapply IHp;[exact Rest|exact Cu| |exact More]. apply(YdGx active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
Corollary YdH2 {F} f ps b sh(s t:state 64 F):In f YdGe ->FLOOKUP Yi f=Some(ps,(b,sh)) ->code s=Yi ->reached b s Ydm t ->YdGw t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(YdH1 _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
End Qyk.
Module Qee.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN Qaa QZ Qap Qx4 QpM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QEg QaeM.
  Definition YdU {F}(s:state 64 F)(ev:word 64):=exists len:word 64,Yl s ev 32=panSem.Word len/\w2n len mod 32=0.
Inductive chain_aligned {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:= |al_base ev:chain_aligned s base base ev|al_link rec ev parent prev:w2n rec+104<=w2n ev ->YH ev ->w2n ev+280<=w2n prev ->w2n prev+104<=w2n parent ->YH parent ->Yl s rec 0=panSem.Word parent ->Yl s rec 8=panSem.Word prev ->YdU s parent ->chain_aligned s base prev parent ->chain_aligned s base rec ev.
Lemma Yty {F}(s t:state 64 F)ev:YdU s ev ->memory t(ev+n2w 32)%w=memory s(ev+n2w 32)%w ->YdU t ev.
Proof. intros(len&L&A)K;exists len;unfold Yl in*;rewrite K;exact(conj L A). Qed.
Lemma YdH3 {F}(s t:state 64 F)base rec ev:chain_aligned s base rec ev -> (forall a,YNa rec ev a ->memory t a=memory s a) ->chain_aligned t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev B R G1 G2 Rp P V La Tail IH];intros Keep;[constructor|].
destruct(Yuu ev R)as(Hi&_);destruct(Yuu parent Rp)as(Hp&_).
assert(Cell:forall k,k<=16 ->Yl t rec k=Yl s rec k).
{ intros k Kk;unfold Yl;apply Keep;unfold YNa,YcMZ;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(al_link t base rec ev parent prev B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- apply(Yty s t parent La);apply Keep;left;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia.
- apply IH;intros a A;apply Keep;left;right;destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in*;lia.
Qed.
  Lemma YdH4 {F}(t:state 64 F)child:Yl t child 32=panSem.Word(n2w 0) ->YdU t child.
Proof. intro Z;exists(n2w 0);split;[exact Z|reflexivity]. Qed.
  End Qee.
Module QaeS.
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
Import QT QN QU Qa1 QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY QAd Qad.
Import Parameters.
Import QZT.
Lemma YdH5 {F}(s t:state 64 F)fp sp n rv:code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->Ya s(strlit "n")n ->evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->rv=ValWord fp/\memory t=memory s/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord(Yac fp n)) /\ w2n fp+w2n n<=w2n(Yac fp n)<=w2n sp.
Proof.
intros C Fp Sp Order End Arg E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y6Y in First;[|exact C];destruct First as(Test&Next).
destruct(YQu _ _ _ Test)as(avail&req&Diff&Narg&Enough).
destruct(Ya8W _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord req))in Narg;rewrite Arg in Narg;injection Narg as<-.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Arg in Calc.
assert(Q:qv=ValWord(Yac fp n))by(unfold Yac;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y6Y in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YQu _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(Yavm _ _ _ fp(Yac fp n)_)in Done;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(Rv&Mem&G);repeat split;try assumption;exact(Yazj fp n sp Order End Enough).
Qed.
End QaeS.
Module QaeT.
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
Import QT QN QU Qam Qax QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields Qaa.
Import alignment.
Import QIY Qa5r.
Definition after_bitmap:=match after_header with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ QW4 QaAL QaAM QaAN.
Theorem YdH6 {F} (s t:state 64 F)e msg fp sp ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->evaluate(after_header,s)=(Some(panSem.Return ret),t) ->scratch_below t fp sp/\forall i,i<80 ->Yl t e i=Yl s e i.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybj s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbVX entry z len rv Map eq_refl Call)as Fit.
destruct(Y44 entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbT next u _(local_arg "jd")_ bm(Ybj next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybr _ _ _ _ Put)as(Lu&Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia. }
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(MapU:mapped u)by exact(YI _ _ _ _ Put(YI _ _ _ _ Call Map:mapped next)).
split.
- assert(Ceiling:scratch_below u fp sp)by(exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia).
exact(YbVV u last fp sp ret MapU Ceiling End).
- intros i Bound;assert(Addr:w2n(e+n2w i)%w=w2n e+i)by(apply Yq;lia).
unfold Yl;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(proj2(Yawl u last fp e _ ret MapU Ar Eu Room ltac:(rewrite Addr;lia)End)),Other.
+change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;lia.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Addr,Yq in Eq by lia;lia.
Qed.
End QaeT.
Module QbD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT.
Open Scope N_scope.
Import Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Definition Yad {F}(s:state 64 F)ev:=let base:=w2n(load_table(memory s)ev 24)in let len:=w2n(load_table(memory s)ev 32)in let cap:=w2n(load_table(memory s)ev 40)in exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=base/\len<=cap/\base+cap<=w2n fp.
End QbD.
Module QaeU.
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
Import QT QN QU Qam Qax QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields Qaa.
Import alignment.
Import QIY QQ Qa5p Qa61 Qbv QaeS QaeT QbD Qad.
Import Parameters.
Theorem YdH7 {F}(s t:state 64 F)e msg fm fp sp ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "mem_mark")fm ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e<=scratchEnd ->w2n e+280<=dimword 64 ->Yl s e 32=panSem.Word(n2w 0) ->evaluate(Yavv,s)=(Some(panSem.Return ret),t) ->Yl t e 24=panSem.Word fp/\Yl t e 32=panSem.Word(n2w 0) /\Yl t e 40=panSem.Word(n2w 1024) /\Yad t e.
Proof.
intros Mapping De Sr Mark Fp Sp Floor Ord Below Roof Bounds Zero E;pose proof(proj1 Mapping)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdH5 en z fp sp(n2w 1024)rv C Fp Sp Ord ltac:(lia)eq_refl Call)as(-> &M&Gl&Fit&Top)end.
set(q:=Yac fp(n2w 1024))in*;change(w2n fp+1024<=w2n q)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "mem")fp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0&Sr0&Mk&Mp).
destruct(Yc4 _ _ _ _ _ _ Body)as(v&Put&T1).
destruct(Ybr _ _ _ _ Put)as[Lv Gv].
destruct(YbT entry v _(local_arg "mem_mark")_ fm(Ybj _ _ _(n2w 224)De0)Mk Put)as(_&W224&Ov).
assert(Dev:Ya v(strlit "e")e/\ Ya v(strlit "mem")fp)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev&Pv).
destruct(Yc4 _ _ _ _ _ _ T1)as(w&Put24&T2).
destruct(Ybr _ _ _ _ Put24)as[Lw Gw].
destruct(YbT v w _(local_arg "mem")_ fp(Ybj v _ _(n2w 24)Dev)Pv Put24)as(_&W24&Ow).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;now rewrite Lw).
destruct(Yc4 _ _ _ _ _ _ T2)as(y&Put40&T3).
destruct(Ybr _ _ _ _ Put40)as[Ly Gy].
destruct(YbT w y _(panLang.Const(n2w 1024))_(n2w 1024) (Ybj w _ _(n2w 40)Dew)eq_refl Put40)as(_&W40&Oy).
assert(Keys:Ya y(strlit "e")e/\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(Yavh,y)=(Some(panSem.Return ret),last))in T3;rewrite Yavj in T3.
destruct(Yavg Yavi after_header y last e msg ret DeY SrY T3)as(u&Lu&Gu&Mu&Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(K:forall i,i=24 \/i=32 \/i=40 ->Yl u e i=Yl y e i).
{ intros i I;unfold Yl;rewrite Mu;apply Yaz9;intros d j In;cbn[Yavi List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as<- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail)as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Ld;split;congruence. }
assert(Gu':globals u=globals s|+ (strlit "frame_mem_ptr",ValWord q))by(rewrite Gu,Gy,Gw,Gv;exact Gl).
assert(Fu:FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord q))by(rewrite Gu',FLOOKUP_UPDATE;reflexivity).
assert(Su:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gu',FLOOKUP_UPDATE;exact Sp).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact DeY).
assert(Msg:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact SrY).
destruct(YdH6 u last e msg q sp ret(Map Mapping)Eu Msg Fu Su Top Below Bounds Tail)as[(lastsp&Final&_)Saved].
subst t;change(Yl last e 24=panSem.Word fp/\Yl last e 32=panSem.Word(n2w 0) /\Yl last e 40=panSem.Word(n2w 1024) /\Yad last e).
assert(B:Yl last e 24=panSem.Word fp)by(rewrite Saved,K by lia;unfold Yl;rewrite Oy by(apply DistinctSlots;lia);exact W24).
assert(L:Yl last e 32=panSem.Word(n2w 0))by(rewrite Saved,K by lia;unfold Yl;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 32)%w=panSem.Word(n2w 0));rewrite M;exact Zero).
assert(Cap:Yl last e 40=panSem.Word(n2w 1024))by(rewrite Saved,K by lia;exact W40).
split;[exact B|split;[exact L|split;[exact Cap|]]].
unfold Yad,load_table;unfold Yl in B,L,Cap;rewrite B,L,Cap;exists q;change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord q) /\scratchStart<=w2n fp/\0<=1024/\w2n fp+1024<=w2n q);repeat split;try assumption;lia.
Qed.
End QaeU.
Module QaeV.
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
Import QT QN QU Qam Qax QkO QbX QdS QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QaK QmZ Qap Qa7.
Import MessageFields QkU.
Import alignment.
Import QIY QUi QQ QmC Qa5l Qa5k QaAO QaeU QbD.
Import Parameters.
Lemma fresh_frame_zero_words {F} (s z:state 64 F)base pc ls sh value:code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+280<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->Yauz z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,Y0m in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
refine(YavA 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YdH8 {F}(s t:state 64 F)e msg sm fm fp top ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n e ->YH e ->evaluate(YaMU,s)=(Some(panSem.Return ret),t) ->Yl t e 24=panSem.Word fp/\Yl t e 32=panSem.Word(n2w 0) /\Yl t e 40=panSem.Word(n2w 1024) /\Yad t e.
Proof.
intros Map De Sr Sm Fm Fp Sp Floor Ord Below(Lo&Roof&Align)E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 4 ltac:(lia))as Fresh.
destruct(Y9D s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YAx in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YzG(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp9(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(Yc4 _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybr _ _ _ _ Put)as[Lx Gx].
destruct(YbT entry x _(local_arg "stack_mark")_ sm(Ybj _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(Yc4 _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybr _ _ _ _ Put8)as(Ly&Gy).
destruct(YbT x y _(local_arg "stk")_ stack(Ybj _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(Yc4 _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybr _ _ _ _ Put232)as(Lw&Gw).
destruct(YbT y w _(panLang.Const(n2w 32))_(n2w 32) (Ybj _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Mw:mapped w)by exact(Yawo _ _ _ _ Tail(YI _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as<-;rewrite Gz,Fp in Low;injection Low as<-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
assert(W32:Yl w e 32=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 32)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
apply(YdH7 w endstate e msg fm fp stack ret Mw Ew Sw Fw Fw' Sw' Floor Avail ltac:(lia)ltac:(lia)Bounds W32 Tail).
Qed.
End QaeV.
Module QaeW.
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
Import QT QN QU Qax QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields QkU.
Import alignment.
Import QIY QQ QbD.
Import Parameters.
Import QaeV.
Theorem YdH9 {F}(s t:state 64 F)msg fp sp ret:mapped s ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\YH child/\w2n child+280<=w2n sp/\ Yl t child 24=panSem.Word fp/\Yl t child 32=panSem.Word(n2w 0) /\Yl t child 40=panSem.Word(n2w 1024) /\Yad t child.
Proof.
intros Map Msg Fp Sp Low Order Hi E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP Yi(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(vm_compute;reflexivity).
assert(FM:FLOOKUP Yi(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(vm_compute;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;rewrite<-C in SM.
destruct(YaMW _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu&Cu& ->).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m&v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
rewrite<-C,<-Cu in FM;rewrite<-Gu in Fp.
destruct(YaMW _ _ _ _ _ _ _ _ _ FM Fp Look' M')as(Gv&Cv& ->).
destruct(Ybd _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &e&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YAx in Look''.
destruct(_&&_)%bool in Look'';[|discriminate Look''];injection Look'' as<- <- <-.
assert(Mz:mapped z)by exact(YI _ _ _ _ Alloc(YI _ _ _ _ M' (YI _ _ _ _ M Map):mapped v)).
apply(YzG(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p&low&S0&F0&Above&Room& -> &Mem&Globals).
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as<-;injection F0 as<-.
specialize(Room Order);change(w2n(Yp9(n2w 280)sp)+280<=w2n sp)in Room.
set(child:=Yp9(n2w 280)sp)in*.
assert(Fr:YH child).
{ split;[lia|split;[lia|unfold child,Yp9;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align]]. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")child/\Ya entry(strlit "msg")msg/\Ya entry(strlit "stack_mark")sp/\Ya entry(strlit "mem_mark")fp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity).
destruct Keys as(De&Sr&Sm&Fm).
assert(Gf:FLOOKUP(globals entry)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Globals,FLOOKUP_UPDATE;change(FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gv;exact Fp).
assert(Gs:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord child))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child));rewrite Globals,FLOOKUP_UPDATE;reflexivity).
exists child;split;[eapply(Y2k _ _ frame_constructor_returns_allocation);[exact De|exact Rest]|split;[exact Fr|split;[exact Room|]]].
exact(YdH8 entry last'' child msg sp fp fp child ret Mz De Sr Sm Fm Gf Gs Low Above ltac:(lia)Fr Rest).
Qed.
End QaeW.
Module Qjy.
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
Import QT QN QU Qa1 Qam QkO QbX QZ.
Open Scope N_scope.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY QAd Qad.
Import Parameters.
Import list.
Import alist.
Import Qad QEV Qam Qbs QtK Qa1 QAd Qav QEr QEM QJ Qaq Qeh Qag QZ QbI Qak Qbt QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Reach.
Context {F:Type}.
Lemma rs_seq a b(s:state 64 F)p u:reached(Seq a b)s p u -> (p=Seq a b/\u=s) \/reached a s p u \/exists s',evaluate(a,s)=(None,s') /\reached b s' p u.
Proof. intro R;destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;[left;exact R'|right;eexists;split;eassumption]. Qed.
Lemma rs_dec x sh e b(s:state 64 F)p u:reached(Dec x sh e b)s p u -> (p=Dec x sh e b/\u=s) \/exists v,eval s e=Some v/\reached b(set_var x v s)p u.
Proof. intro R;destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma rs_if g a b(s:state 64 F)p u:reached(If g a b)s p u -> (p=If g a b/\u=s) \/exists w,eval s g=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s p u.
Proof. intro R;destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma YdHA q(s:state 64 F)p u:reached q s p u ->(forall q' u',~child_run q s q' u') ->p=q/\u=s.
Proof. intros R N;destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(q' &t&E&_)];[auto|destruct(N _ _ E)]. Qed.
Lemma YdHB d f args(s:state 64 F)p u:reached(panLang.Call(Some(d,None))f args)s p u -> (p=panLang.Call(Some(d,None))f args/\u=s) \/exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))p u.
Proof. intro R;destruct(Ya3 _ _ _ _ R)as[(<- & <-)|(q&t&E&R')];[left;auto|right];inversion E;subst;do 3 eexists;split;eassumption. Qed.
End Reach.
Lemma YdHC(p n lim:word 64):w2n p<=w2n lim ->w2n n<=w2n(lim-p)%w ->w2n lim<4611686018427387904 ->w2n p+w2n n<=w2n(Yac p n).
Proof.
intros P Narg Lim;rewrite word_sub_w2n in Narg by(apply WORD_LS;assumption).
unfold Yac;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem YdHD {F}(s t:state 64 F)fp sp nv val:code s=Yi ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s(strlit "n")nv ->w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->exists q,w2n fp+w2n nv<=w2n q/\w2n q<=w2n sp/\globals t=globals s|+ (strlit "frame_mem_ptr",ValWord q) /\memory t=memory s.
Proof.
intros C Fp Sp Nv Ord Small E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P&First& ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as<-.
apply Y6Y in First;[|exact C];destruct First as(Test&Next).
destruct(YQu _ _ _ Test)as(avail&n&Diff&Narg&Enough).
destruct(Ya8W _ _ _ _ Diff)as(lim&p&High&Plocal& ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as<-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as<-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
unfold Ya in Nv;rewrite Nv in Narg;injection Narg as<-.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv&v&Calc&Second& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Nv in Calc.
assert(Q:qv=ValWord(Yac fp nv))by(unfold Yac;rewrite align_bitwise_and;injection Calc as<-;reflexivity).
subst qv;apply Y6Y in Second;[|exact C];destruct Second as(Test2&Done).
destruct(YQu _ _ _ Test2)as(z&q&High2&Qlocal&Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as<-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as<-.
apply(Yavm _ _ _ fp(Yac fp nv)_)in Done;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_&Mt&G);exists(Yac fp nv);split;[exact(YdHC fp nv sp Ord Enough Small)|split;[exact Cap|split;[cbn[globals set_locals];exact G|exact Mt]]].
Qed.
  Definition lv(k:string):exp 64:=Var Local(strlit k).
Definition YdHE:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub[lv "ncap";lv "cap"]]) (Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[panLang.Load One(YfP(strlit "ev")24);lv "cap"];Op asm.Sub[lv "ncap";lv "cap"]]) (panLang.Store(YfP(strlit "ev")40)(lv "ncap"))).
Definition YdHF:prog 64:=Dec(strlit "ncap")One(Panop Mul[lv "cap";panLang.Const(n2w 2)]) (Seq(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add[lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip)YdHE).
Definition YdHG:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[panLang.Load One(YfP(strlit "ev")24);lv "len"];lv "expand_by"]) (Seq(panLang.Store(YfP(strlit "ev")32)(lv "nlen"))(panLang.Return(panLang.Const(n2w 0)))).
Definition YdHH:prog 64:=Seq(If(Cmp asm.Equal(lv "expand_by")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip) (Dec(strlit "len")One(panLang.Load One(YfP(strlit "ev")32))(Dec(strlit "cap")One(panLang.Load One(YfP(strlit "ev")40)) (Dec(strlit "nlen")One(Op asm.Add[lv "len";lv "expand_by"])(Seq(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdHF panLang.Skip)YdHG)))).
Definition YdHI(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memzero")|_=>false end.
Definition YdHJ(f:funname):bool:=bool_decide(f=strlit "frame_mem_alloc") ||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "trap_with").
Example mz_table:forallb(YaD YdHI YdHJ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YdHK {F}(u:state 64 F)f args b ls rt q w a:code u=Yi ->QJ.entry_call u f args b ls rt ->YdHJ f=true ->reached b(set_locals ls(dec_clock u))q w ->YJ q(strlit "memzero")a ->False.
Proof.
intros C En Al R Here;pose proof(YaR YdHI YdHJ mz_table _ _ q w(C:code(set_locals ls(dec_clock u))=Yi)(YeI _ _ mz_table _ _ _ _ _ _ C En Al)R)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[YdHI]in Off;rewrite(proj2(bool_decide_spec _)eq_refl)in Off;discriminate Off.
Qed.
Lemma ev_load {F}(s:state 64 F)ev k v c:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(panLang.Load One(YfP(strlit "ev")k))=Some v ->Yl s ev k=panSem.Word c ->v=ValWord c.
Proof.
intros G E Cell;destruct(Y0j _ _ _ _(YdQ s _ ev k G)E)as(x& -> &M).
change(Yl s ev k=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
Lemma YdHL {F}(s:state 64 F)x v k w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma YdHM {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Ltac hwt:=repeat first[exact(YdHM _ _ _)|assumption|(apply YdHL;[|discriminate])].
Lemma lv_eq {F}(s:state 64 F)k w v:Ya s(strlit k)w ->eval s(lv k)=Some(ValWord v) ->v=w.
Proof. unfold Ya,lv;cbn[eval];intros H E;rewrite H in E;injection E as ->;reflexivity. Qed.
Lemma YKX {F}(s:state 64 F)x y v:eval s(Op asm.Add[x;y])=Some v ->exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a+b)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;split;[reflexivity|split;[reflexivity|]].
change(ValWord(a+(b+n2w 0))%w=ValWord(a+b)%w);rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma mul_inputs {F}(s:state 64 F)x c v:eval s(Panop Mul[x;panLang.Const c])=Some v ->exists a,eval s x=Some(ValWord a) /\v=ValWord(a*c)%w.
Proof. cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|];try discriminate;intros[= <-];exists a;split;reflexivity. Qed.
Lemma YdHN {A B}(f:A->option B)x0 x1 y0 y1:extra.OPT_MMAP f[x0;x1]=Some[y0;y1] ->f x0=Some y0/\f x1=Some y1.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1);intro H;try discriminate H;injection H as -> ->;auto. Qed.
Lemma YdHO {A B}(f:A->option B)x0 x1 vs:extra.OPT_MMAP f[x0;x1]=Some vs ->exists y0 y1,vs=[y0;y1] /\f x0=Some y0/\f x1=Some y1.
Proof. cbn[extra.OPT_MMAP];destruct(f x0)as[y0|],(f x1)as[y1|];intro H;try discriminate H;injection H as<-;exists y0,y1;auto. Qed.
Lemma YdHP {F}(s:state 64 F)x y v:eval s(Op asm.Sub[x;y])=Some v ->exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a-b)%w.
Proof.
intro E;destruct v as[[w]|vs|nm vs];try(cbn[eval extra.OPT_MMAP]in E;destruct(eval s x)as[[[a]| |]|],(eval s y)as[[[b]| |]|];discriminate E).
destruct(Ya8W _ _ _ _ E)as(a&b&A&B& ->);exists a,b;auto.
Qed.
Lemma wadd(a b:word 64):w2n a+w2n b<dimword 64 ->w2n(a+b)%w=w2n a+w2n b.
Proof. intro H;unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma YdHQ {F} g k ex(s t:state 64 F):evaluate(If g(Assign Local k ex)panLang.Skip,s)=(None,t) ->exists w,eval s g=Some(ValWord w) /\((w=n2w 0/\t=s) \/(w<>n2w 0/\exists v,eval s ex=Some v/\t=set_var k v s)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
intro E;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- left;split;[apply bool_decide_spec in Z;exact Z|congruence].
- right;split;[intro W;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|].
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E];exists v;auto.
Qed.
Lemma YdHR {F}(s:state 64 F)l r w:eval s(Cmp asm.Lower l r)=Some(ValWord w) ->exists a b,eval s l=Some(ValWord a) /\eval s r=Some(ValWord b) /\(w<>n2w 0 ->w2n a<w2n b) /\(w=n2w 0 ->w2n b<=w2n a).
Proof.
cbn[eval];destruct(eval s l)as[[[a]|fs|m fs]|],(eval s r)as[[[b]|ys|m' ys]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n a<?w2n b)eqn:O;intros[= <-];exists a,b;(split;[reflexivity|split;[reflexivity|]]).
- apply N.ltb_lt in O;split;[auto|intro Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
- apply N.ltb_ge in O;split;[intro N;contradiction N;reflexivity|auto].
Qed.
Lemma YdHS {F}(s:state 64 F)q:FLOOKUP(globals s|+ (strlit "frame_mem_ptr",ValWord q))(strlit "ev")=FLOOKUP(globals s)(strlit "ev").
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|reflexivity]. Qed.
Lemma YdHT {F} g c(s t:state 64 F):evaluate(If g(panLang.Return c)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[destruct(eval s c);[destruct(_<=?_)|];discriminate|congruence].
Qed.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->exists b ls rt v z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as<-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.
Example memzero_checked:YqZ(Yh guestFn_memzero)=true/\keeps_key(strlit "ev")neutral(Yh guestFn_memzero)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YdHU {F}(u z:state 64 F)args b ls rt v dst size a:code u=Yi ->QJ.entry_call u(strlit "memzero")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->Ya(set_locals ls(dec_clock u))(strlit "dst")dst ->Ya(set_locals ls(dec_clock u))(strlit "n")(n2w size) ->size+32<dimword 64 ->w2n dst+size<=w2n a ->memory z a=memory u a/\FLOOKUP(globals z)(strlit "ev")=FLOOKUP(globals u)(strlit "ev").
Proof.
intros C Entry Run D N Fit Le.
assert(Fn:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct memzero_checked as(Ck&Kev).
assert(Ce:code(set_locals ls(dec_clock u))=Yi)by exact C.
pose proof(YcOs _ dst size a D N Fit Le)as(T1&T2).
assert(L:YcMP(Yh guestFn_memzero)(set_locals ls(dec_clock u))a 0).
{ split;[intros e value s dst' v' R _;exact(T1 e value s dst' v' R)|intros e value s dst' R _;exact(T2 e value s dst' R)]. }
split.
- exact(YcMR _ _ _ _ Ce L(_,_)(reached_root _ _)Ck _ _ Run(N.le_0_l _)).
- destruct neutral_frame_globals as(Gev&_).
exact(Yao(strlit "ev")neutral Gev(_,_)Ce Kev _ _ Run).
Qed.
Theorem YdHV {F}(e:state 64 F)ev mem len cap x fp sp:code e=Yi ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ya e(strlit "expand_by")x ->Yl e ev 24=panSem.Word mem ->Yl e ev 32=panSem.Word len ->Yl e ev 40=panSem.Word cap ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->w2n ev<1099511627776 ->w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->forall p u args,reached YdHH e p u ->YJ p(strlit "memzero")args ->forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc p u args R Here d n A.
unfold YdHH in R.
destruct(rs_seq _ _ _ _ _ R)as[(-> & ->)|[R1|(e1&E1&R1)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R1)as[(-> & ->)|(w&_&R2)];[cbn in Here;contradiction|].
destruct(negb _);destruct(YdHA _ _ _ _ R2 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
apply YdHT in E1;subst e1.
destruct(rs_dec _ _ _ _ _ _ _ R1)as[(-> & ->)|(v1&V1&R2)];[cbn in Here;contradiction|].
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R2)as[(-> & ->)|(v2&V2&R3)];[cbn in Here;contradiction|].
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R3)as[(-> & ->)|(v3&V3&R4)];[cbn in Here;contradiction|].
destruct(YKX _ _ _ _ V3)as(a1&b1&A1&B1& ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in R4.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(C4:code e4=Yi)by exact C.
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
set(e5:=set_var(strlit "ncap")(ValWord(cap*n2w 2)%w)e4).
assert(K6gen:forall e6,evaluate(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add[lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip,e5)=(None,e6) ->exists nc,Ya e6(strlit "ncap")nc/\Ya e6(strlit "cap")cap/\Ya e6(strlit "len")len/\ Ya e6(strlit "nlen")(len+x)%w/\Ya e6(strlit "expand_by")x/\globals e6=globals e/\memory e6=memory e/\code e6=Yi/\ w2n len+w2n x<=w2n nc/\w2n nc<4398046511104).
{ intros e6 E6;destruct(YdHQ _ _ _ _ _ E6)as(w' &G' & [(-> & ->)|(Hw&v&Ve& ->)]).
- destruct(YdHR _ _ _ _ G')as(c3&nl3&Cv3&Nv3&_&Ge).
pose proof(fun H=>lv_eq _ _(cap*n2w 2)%w c3 H Cv3)as L6;specialize(L6 ltac:(hwt));subst c3.
pose proof(fun H=>lv_eq _ _(len+x)%w nl3 H Nv3)as L7;specialize(L7 ltac:(hwt));subst nl3.
specialize(Ge eq_refl);rewrite Wnl,W2 in Ge.
exists(cap*n2w 2)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite W2;lia.
- destruct(YKX _ _ _ _ Ve)as(a4&b4&A4&B4& ->).
pose proof(fun H=>lv_eq _ _(len+x)%w a4 H A4)as L8;specialize(L8 ltac:(hwt));subst a4.
cbn[eval]in B4;injection B4 as<-.
exists((len+x)+n2w 1024)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite wadd by(rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;lia. }
assert(K7gen:forall(e6 e7:state 64 F)nc,Ya e6(strlit "ncap")nc ->Ya e6(strlit "cap")cap ->globals e6=globals e ->memory e6=memory e ->code e6=Yi ->w2n cap<=w2n nc ->evaluate(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub[lv "ncap";lv "cap"]],e6)=(None,e7) ->exists q,w2n fp+(w2n nc-w2n cap)<=w2n q/\w2n q<=w2n sp/\globals e7=globals e|+ (strlit "frame_mem_ptr",ValWord q) /\ memory e7=memory e/\locals e7=locals e6/\code e7=Yi).
{ intros e6 e7 nc Hnc Hcap G6 M6 C6 Le E7.
destruct(call_none _ _ _ _ E7)as(b&ls&rt&v&z&En&Run& ->).
assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Ar&Look&_);rewrite C6 in Look.
destruct(Yed _ _ _ _ _ _ _ _ Dl Look)as(m& -> &Nm& ->).
cbn[extra.OPT_MMAP]in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(Ya8W _ _ _ _ Vm)as(a5&b5&A5&B5& ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(YdHD(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia)Run)as(q&Room&Qs&Gz&Mz).
rewrite word_sub_w2n in Room by(apply WORD_LS;lia).
exists q;split;[exact Room|split;[exact Qs|split;[cbn[globals set_locals];rewrite Gz;cbn[globals set_locals dec_clock set_clock];rewrite G6;reflexivity|split;[cbn[memory set_locals];rewrite Mz;exact M6|split;[reflexivity|]]]]].
cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6. }
  assert(K9:forall(e9:state 64 F),evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdHF panLang.Skip,e4)=(None,e9) ->FLOOKUP(globals e9)(strlit "ev")=Some(ValWord ev) /\Yl e9 ev 24=panSem.Word mem/\Ya e9(strlit "len")len/\ Ya e9(strlit "expand_by")x/\code e9=Yi/\w2n mem+(w2n len+w2n x)<=w2n sp).
{ intros e9 E9;rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval e4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(YdHR _ _ _ _ G)as(c1&nl1&Cv&Nv&Lt&Ge).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _(len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
rewrite Wnl in Lt,Ge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E9.
- rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9;injection E9 as<-.
apply bool_decide_spec in Z;specialize(Ge Z).
split;[exact Ev|split;[exact M24|split;[hwt|split;[hwt|split;[exact C|lia]]]]].
- assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
unfold YdHF in E9;rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval e4(Panop Mul[lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2&Cv2& ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ YdHE,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
change(set_locals(locals e4|+ (strlit "ncap",ValWord(cap*n2w 2)%w))e4)with e5 in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
destruct(K6gen e6 Q1)as(nc&Hnc&Hcap&Hlen&Hnl&Hx6&G6&M6&C6&Le6&Bn6).
unfold YdHE in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia)Q2)as(q&Room&Qs&G7&M7&L7&C7).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz&lz&rz&vz&z&Ez&Rz& ->).
assert(Fz:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs&Az&Lz&_);pose proof Lz as Lz';unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_&&_)%bool in Lz;[|discriminate Lz];injection Lz as<- <- _.
destruct(YdHO _ _ _ _ Az)as(y0&y1& -> &D1&D2).
destruct(YKX _ _ _ _ D1)as(a6&b6&A6&B6& ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,YdHS;exact Ev).
assert(M7c:Yl e7 ev 24=panSem.Word mem)by(unfold Yl;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold Ya;rewrite L7;exact Hcap)B6)as ->.
destruct(YdHP _ _ _ _ D2)as(a7&b7&A7&B7& ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold Ya;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold Ya;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(We24:w2n(ev+n2w 24)%w=w2n ev+24)by(rewrite wadd;change(w2n(n2w 24:word 64))with 24;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct(YdHU e7 z _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz ltac:(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,We24;lia))as(Mz&Gz).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(YfP(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as<-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z))(strlit "ev")=Some(ValWord ev))by(cbn[globals set_locals];rewrite Gz;cbn[globals set_locals dec_clock set_clock];exact Ev7).
rewrite(YdQ _ _ ev 40 Ev8)in Da;injection Da as<-.
unfold lv in Vv;cbn[eval locals set_locals]in Vv;rewrite L7 in Vv;unfold Ya in Hnc;rewrite Hnc in Vv;injection Vv as<-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z)(ev+n2w 24)%w).
{ refine(YEB _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite We24,wadd in Eq;change(w2n(n2w 40:word 64))with 40 in*;[lia|change(dimword 64)with 18446744073709551616;lia]. }
subst e9;split;[|split;[|split;[|split;[|split]]]].
+cbn[globals set_locals set_memory];exact Ev8.
+unfold Yl;cbn[memory set_locals set_memory];rewrite Keep;cbn[memory set_locals];rewrite Mz;unfold Yl in M7c;exact M7c.
+unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap")); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
+unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap")); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
+cbn[code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
+lia. }
destruct(rs_seq _ _ _ _ _ R4)as[(-> & ->)|[R5|(e9&E9&R5)]];[cbn in Here;contradiction| |].
- destruct(rs_if _ _ _ _ _ _ R5)as[(-> & ->)|(w&G&R6)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Tk; [|destruct(YdHA _ _ _ _ R6 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction].
destruct(YdHR _ _ _ _ G)as(c1&nl1&Cv&Nv&Lt&_).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _(len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
assert(Wn0:w<>n2w 0)by(intro Z;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Tk;discriminate Tk).
specialize(Lt Wn0);rewrite Wnl in Lt.
unfold YdHF in R6.
destruct(rs_dec _ _ _ _ _ _ _ R6)as[(-> & ->)|(v5&V5&R7)];[cbn in Here;contradiction|].
destruct(mul_inputs _ _ _ _ V5)as(c2&Cv2& ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
fold e5 in R7.
destruct(rs_seq _ _ _ _ _ R7)as[(-> & ->)|[R8|(e6&E6&R8)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R8)as[(-> & ->)|(w' &_&R9)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w'=n2w 0)));destruct(YdHA _ _ _ _ R9 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
destruct(K6gen e6 E6)as(nc&Hnc&Hcap&Hlen&Hnl&Hx6&G6&M6&C6&Le6&Bn6).
unfold YdHE in R8.
destruct(rs_seq _ _ _ _ _ R8)as[(-> & ->)|[R9|(e7&E7&R9)]];[cbn in Here;contradiction| |].
{ destruct(YdHB _ _ _ _ _ _ R9)as[(-> & ->)|(b&ls&rt&En&Rb)];[cbn in Here;destruct Here as[Ef _];discriminate Ef|].
exfalso;exact(YdHK e6 _ _ _ _ _ _ _ _ C6 En ltac:(vm_compute;reflexivity)Rb Here). }
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia)E7)as(q&Room&Qs&G7&M7&L7&C7).
destruct(rs_seq _ _ _ _ _ R9)as[(-> & ->)|[R10|(e8&E8&R10)]];[cbn in Here;contradiction| |].
+destruct(YdHB _ _ _ _ _ _ R10)as[(-> & ->)|(b' &ls' &rt' &En' &Rb')].
*cbn[YJ]in Here;destruct Here as[_ Ha];subst args;destruct(YdHN _ _ _ _ _ A)as(D1&D2).
destruct(YKX _ _ _ _ D1)as(a6&b6&A6&B6&Hd);injection Hd as ->.
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,YdHS;exact Ev).
assert(M7c:Yl e7 ev 24=panSem.Word mem)by(unfold Yl;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold Ya;rewrite L7;exact Hcap)B6)as ->.
destruct(Ya8W _ _ _ _ D2)as(a7&b7&A7&B7& ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold Ya;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold Ya;rewrite L7;exact Hcap)B7)as ->.
rewrite word_sub_w2n by(apply WORD_LS;lia);rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
*exfalso;exact(YdHK e7 _ _ _ _ _ _ _ _ C7 En' ltac:(vm_compute;reflexivity)Rb' Here).
+destruct(YdHA _ _ _ _ R10 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
- destruct(K9 e9 E9)as(Ev9&M9&Hl9&Hx9&C9&Bd9).
unfold YdHG in R5.
destruct(rs_seq _ _ _ _ _ R5)as[(-> & ->)|[R6|(e10&E10&R6)]];[cbn in Here;contradiction| |].
+destruct(YdHB _ _ _ _ _ _ R6)as[(-> & ->)|(b' &ls' &rt' &En' &Rb')].
*cbn[YJ]in Here;destruct Here as[_ Ha];subst args;destruct(YdHN _ _ _ _ _ A)as(D1&D2).
destruct(YKX _ _ _ _ D1)as(a6&b6&A6&B6&Hd);injection Hd as ->.
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M9)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
pose proof(lv_eq _ _ _ n Hx9 D2)as ->.
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
*exfalso;exact(YdHK e9 _ _ _ _ _ _ _ _ C9 En' ltac:(vm_compute;reflexivity)Rb' Here).
+destruct(rs_seq _ _ _ _ _ R6)as[(-> & ->)|[R7|(e11&_&R7)]];[cbn in Here;contradiction| |];destruct(YdHA _ _ _ _ R7 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
Qed.
End Qjy.
Module QaeX.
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
Import QT QN QU Qam Qax QkO QbX QdS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QaO QmZ Qap Qa7.
Import MessageFields QkU.
Import alignment.
Import QIY Qa5p QUi QQ QmC.
Import Parameters.
Open Scope N_scope.
Import Qbq Qc6 QcS Qbt QkU QQ Qa5p Qap Qjy.
Local Opaque evaluate Yi.
  Definition YdHW K(gs:fmap mlstring(panSem.v 64)):=exists fp sp,FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\ K<=w2n fp/\w2n fp<=w2n sp/\w2n sp<4611686018427387904.
Lemma YdHX K gs key v:YaD1 Global key=true ->YdHW K gs ->YdHW K(gs|+ (key,v)).
Proof.
intros H(fp&sp&Fp&Sp&Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma YdHY {F} K:@YtF(YdHW K)F YbQC.
Proof.
intros f H vs p ls sh L s t v Map(fp&sp&Fp&Sp&Kf&Ord&Small)Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(Yed _ _ _ _ _ _ _ _ YAx L)as(n&_&Arg& ->).
destruct(YzG n(set_locals ls s)t v(proj1 Map)Arg Run)as(old&low&S&Fp' &Low&Room&_&_&G).
cbn[globals set_locals]in S;cbn[globals set_locals]in Fp'.
rewrite Sp in S;injection S as<-;rewrite Fp in Fp';injection Fp' as<-;specialize(Room Ord).
exists fp,(Yp9 n sp);rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn L)as(n&_&Arg& ->).
destruct(YdHD(set_locals ls s)t fp sp n v(proj1 Map)Fp Sp Arg Ord Small Run)as(q&Room&Qs&G&_).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;repeat destruct(decide _);try congruence;lia.
Qed.
Lemma YdHZ {F} K:@YtF(YdHW K)F YbQE.
Proof. exact(Yp4 _ _(YE3 _(YdHX K)(F:=F))_ _(YdHY K)). Qed.
Example before_header_checked:arena_check YbQE Yavu=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdHa {F} K:@Yb6z(YdHW K)F Yavu.
Proof. exact(Yqo _(YdHX K)_(YdHZ K)_ before_header_checked). Qed.
Theorem YdHb {F}(s t:state 64 F)fp sp ret:mapped s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->evaluate(Yavv,s)=(Some(panSem.Return ret),t) ->YdHW(w2n fp+1024)(globals t).
Proof.
intros Map Fp Sp Ord Small E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of Call with evaluate(_,?st)=_=>assert(Mc:mapped st)by exact Map;assert(Hn:Ya st(strlit "n")(n2w 1024))by(unfold Ya;cbn;reflexivity)end.
destruct(YdHD _ z fp sp(n2w 1024)rv(proj1 Mc)Fp Sp Hn Ord Small Call)as(q&Room&Qs&G&_).
change(w2n(n2w 1024:word 64))with 1024 in Room.
assert(Mz:mapped z)by exact(YI _ _ _ _ Call Mc).
assert(Fl:YdHW(w2n fp+1024)(globals(set_var(strlit "mem")rv(set_locals(locals s)z)))).
{ exists q,sp;cbn[globals set_var set_locals];rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals dec_clock set_clock];repeat destruct(decide _);try congruence;repeat split;try assumption;lia. }
assert(Mv:mapped(set_var(strlit "mem")rv(set_locals(locals s)z)))by exact(conj(proj1 Mz)(proj2 Mz)).
pose proof(YdHa(w2n fp+1024)_ _ _ Mv Fl Body Logic.I)as Fu.
subst t;exact Fu.
Qed.
Theorem tail_floor {F}(s t:state 64 F)e fp top ret:mapped s ->Ya s(strlit "e")e ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n fp<=w2n top ->w2n top<=w2n e ->YH e ->evaluate(YaMU,s)=(Some(panSem.Return ret),t) ->YdHW(w2n fp+1024)(globals t).
Proof.
intros Map De Fp Sp Ord Below(Lo&Roof&Align)E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
destruct(Y9D s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&_).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YAx in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
apply(YzG(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp9(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
destruct(Yc4 _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybr _ _ _ _ Put)as[Lx Gx].
destruct(Yc4 _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybr _ _ _ _ Put8)as(Ly&Gy).
destruct(Yc4 _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybr _ _ _ _ Put232)as(Lw&Gw).
assert(Mw:mapped w)by exact(Yawo _ _ _ _ Tail(YI _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as<-;rewrite Gz,Fp in Low;injection Low as<-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
exact(YdHb w endstate fp stack ret Mw Fw' Sw' Avail ltac:(change(w2n e+280<=2965299200)in Roof;lia)Tail).
Qed.
End QaeX.
Module QaeY.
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
Import Parameters.
Import alignment.
Import QIQ QpM Qap.
  Definition YdHc {F}(s:state 64 F)(ev rec:word 64):=exists base cap,Yl s ev 8=panSem.Word base/\Yl s ev 232=panSem.Word cap/\ (w2n base+32*w2n cap<=w2n rec \/w2n rec+64<=w2n base).
  End QaeY.
Module QaeZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import QaeO.
Lemma YdHd {F}(s t:state 64 F)x rv:Ya s(strlit "v")x ->w2n x mod 32=0 ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return rv),t) ->rv=ValWord x.
Proof.
intros X Al Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(word_and(n2w 31:word 64)word_T)with(n2w 31:word 64)in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;rewrite Al in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(G:eval st(Cmp Equal(Var Local(strlit "r"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1)))by reflexivity.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early;change(FLOOKUP(locals st)(strlit "v")=Some rv)in Early;congruence.
Qed.
Lemma YdHe {F}(s t:state 64 F)key x name q rv:code s=Yi ->Ya s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->exists z(u last:state 64 F),code u=Yi/\locals u=locals s|+ (key,ValWord z) /\w2n x<=w2n z/\ (w2n x mod 32=0 ->z=x) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YaKx en mid x out C eq_refl Body)as(z& -> &Le);assert(Aligned:w2n x mod 32=0 ->z=x)by(intro Al;pose proof(YdHd en mid x(ValWord z)eq_refl Al Body)as H;injection H as Eq;exact Eq)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 7].
Qed.
Definition YdHf:=DecCall(strlit "before")One(strlit "ceil32")[Var Local(strlit "cur")] (DecCall(strlit "after")One(strlit "ceil32")[Var Local(strlit "endp")]YdGm).
Theorem YdHg {F}(s t:state 64 F)cur endpoint fee delta:code s=Yi ->Ya s(strlit "cur")cur ->Ya s(strlit "endp")endpoint ->w2n cur mod 32=0 ->evaluate(YdHf,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->fee<>Ykj ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Fin.
destruct(YdHe _ _ _ _ _ _ _ C Cur Run)as(before&u&last&Cu&Lu&_&Same&Tail);specialize(Same Al);subst before.
assert(E:Ya u(strlit "endp")endpoint)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(YdHe _ _ _ _ _ _ _ Cu E Tail)as(after&v&z&Cv&Lv&Le&_&Decision).
assert(B:Ya v(strlit "before")cur)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:Ya v(strlit "after")after)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
pose proof(YdGn v z cur after fee delta Cv B A Decision Fin);lia.
Qed.
End QaeZ.
