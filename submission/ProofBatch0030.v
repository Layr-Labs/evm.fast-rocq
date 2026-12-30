From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0025 ProofBatch0012.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
Module Qn8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qmb Qah Qqg Qa7o.
Definition YbF0:=panLang.Load One(increment(strlit "node")(n2w 48)):exp 64.
Definition YU8:=DecCall(strlit "rl")One(strlit "node_ref_len")[YbF0]
(Assign Local Yxu(Op Add[Var Local Yxu;Var Local(strlit "rl")])).
Definition YCA tag(p:prog 64):=If(Cmp Equal(Var Local(strlit "k"))(panLang.Const(n2w tag)))p panLang.Skip.
End Qn8.
Module Qpd.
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
Import QaC Qgu Qaj Qa02.
Import Qa0q Qy2 Qir Qay Qo7 QcJ QaB QaY QaO Q26.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Lemma YbF1 {F} (s t:state 64 F)start:Ya s(strlit "o")start ->evaluate(While compact_guard YaDh,s)=(None,t) ->exists last,Ya t(strlit "o")last/\w2n last+clock t<=w2n start+clock s.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t start Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t start Fuel O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s compact_guard)as[[[w]| | ]|];try discriminate E.
destruct(negb _)eqn:A;[|injection E as<-;exists start;split;[exact O|lia]].
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaDh,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Y01 YaDh eq_refl _ _ _ Step);destruct r;contradiction||discriminate E. }
pose proof(Yo2(strlit "o")YaDh 1 eq_refl(dec_clock s)start O)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
destruct(IH(clock mid)ltac:(lia)mid t _ eq_refl Next E)as(last&At&End).
assert(D:w2n(start+n2w 1)%w<=w2n start+1)by(change((w2n start+1)mod dimword 64<=w2n start+1);apply N.Div0.mod_le).
exists last;split;[exact At|lia].
Qed.
Theorem YbF2 {F} (s t:state 64 F)ret:mapped s ->evaluate(YaDg,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag&u&_&R1&_).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i&v&_&R2&_).
lazymatch type of R2 with evaluate(Seq ?p _,_)=_=>assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;lazymatch type of Early with evaluate(?p,_)=_=>exact(Y01 p eq_refl _ _ _ Early)end. }
destruct(Ydv _ _ _ _ _ NoEarly R2)as(before&Setup&Rest).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o&z& [= <-] &R3&_).
destruct(Ydv _ _ _ _ _(fun a b val Early=>Yb98 compact_guard YaDh(Y01 YaDh eq_refl)a b _ Early)R3)as(endst&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(While compact_guard YaDh,entry)=(None,endst))in Loop.
assert(Init:Ya entry(strlit "o")(n2w 1))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbF1 entry endst _ Init Loop)as(w&W&Size).
assert(B:@YsY F(While compact_guard YaDh)(1+heapEnd)).
{ apply(YaDe "nibs" _ _ 2);[exact YaDi|..];vm_compute;repeat split;discriminate||reflexivity. }
pose proof(B entry None endst(YQ _ _ _ _ Setup M)Loop ltac:(discriminate))as Clock.
exists w;split;[rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite W in Ret;destruct(_<=?_)in Ret;[now injection Ret|discriminate]|change(w2n(n2w 1:word 64))with 1 in Size;lia].
Qed.
End Qpd.
Module Qok.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg.
Lemma YbF3 {F} (s:state 64 F)key ptr off w got:Ya s key ptr ->memory s(ptr+n2w off)%w=panSem.Word w ->eval s(panLang.Load One(increment key(n2w off)))=Some(ValWord got) ->got=w.
Proof.
intros Ptr Cell Read;cbn[eval]in Read;rewrite(Ybe _ _ _ _ Ptr)in Read;cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _);[rewrite Cell in Read;now injection Read|discriminate].
Qed.
End Qok.
Module QpZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Lemma YbF4:FLOOKUP Yh(strlit "nibble_list_to_compact")=Some([(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)],(YaDg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbF5:FLOOKUP Yh(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(Yi guestFn_rlp_bytes_encoded_len,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Lemma YbF6 {F} (s t:state 64 F)args:mapped s ->evaluate(panLang.Call(Some(Some(Local,strlit "clen"),None))(strlit "nibble_list_to_compact")args,s)=(None,t) ->exists w,Ya t(strlit "clen")w/\w2n w<=heapEnd+2.
Proof.
intros M E;destruct(Yrh _ _ _ _ _ E)as(vs&b&ls&rt&val&z&_&L&Run& ->).
unfold lookup_code in L;rewrite(proj1 M),YbF4 in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbF2 entry _ _ M Run)as(w& -> &B).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact B].
Qed.
Definition YbF7:=match Yi guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Seq _(Dec _ _ _(Seq _ program))))_)_))))=>program|_=>panLang.Skip end.
End QpZ.
Module Qp0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import QpZ.
Definition YbF8:=match Yi guestFn__node_rlp_begin with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))))=>p|_=>panLang.Skip end.
End Qp0.
Module QqH.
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
Import QaC Qgu Qaj Qa02.
Import Qa0q Qy2 Qir Qay Qo7 QcJ QaB QaY QaO Q26.
Definition compact_guard:=Cmp Lower(local_arg "i")(local_arg "n"):exp 64.
Import Qdf Qbb QZ Qa0 QaL QbJ.
Lemma YbF9 {F} (s t:state 64 F)dst o len:Ya s(strlit "dst")dst ->Ya s(strlit "o")o ->w2n o<len ->w2n dst+len<=dimword 64 ->evaluate(YaDh,s)=(None,t) ->YdH s t(w2n dst)len.
Proof.
intros D O Below Room Run;destruct(Ya3 _ _ _ _ Run)as(u&Store&Tail).
assert(Addr:eval s(Op Add[Var Local(strlit "dst");Var Local(strlit "o")])=Some(ValWord(dst+o)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite D,O;change(Some(ValWord(dst+(o+n2w 0))%w)=Some(ValWord(dst+o)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(At:w2n(dst+o)%w=w2n dst+w2n o)by(rewrite<-(n2w_w2n o)at 1;apply Yq;lia).
destruct(YEV _ _ s u(dst+o)%w(w2n dst)len Addr ltac:(lia)Store)as(_&_&Keep).
destruct(Ya3 _ _ _ _ Tail)as(v&A&B).
destruct(YcY _ _ _ _ A)as(x&_& ->);destruct(YcY _ _ _ _ B)as(y&_& ->);exact Keep.
Qed.
Lemma YbFA {F} key delta(s t:state 64 F)w:counter_effect key YaDh=Some delta ->Ya s key w ->evaluate(YaDh,s)=(None,t) ->Ya t key(w+n2w delta)%w.
Proof. intros Check W Run;pose proof(Yo2 key YaDh _ Check s w W)as Next;rewrite Run in Next;exact Next. Qed.
Lemma YbFB {F} (s t:state 64 F)dst n i o:Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->Ya s(strlit "i")i ->Ya s(strlit "o")o ->2*w2n o<=w2n i+2 ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(While compact_guard YaDh,s)=(None,t) ->YdH s t(w2n dst)(w2n n/2+2).
Proof.
remember(clock s)as fuel;revert s t i o Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i o Fuel D Nn I0 O Count Fit Space Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s compact_guard)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection Run as<-;intros a _;reflexivity].
destruct(lower_true s _ _ _ G ltac:(intro Z;subst w;discriminate Active))as(idx&lim&Ix&Nx&Less).
unfold Ya in Ix;rewrite I0 in Ix;injection Ix as<-;change(FLOOKUP(locals s)(strlit "n")=Some(ValWord lim))in Nx;rewrite Nn in Nx;injection Nx as<-.
destruct(clock s=?0)eqn:Empty;[discriminate Run|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaDh,dec_clock s))as[[r|]mid]eqn:Step;
[pose proof(Y01 YaDh eq_refl _ _ _ Step);destruct r;contradiction||discriminate Run|].
assert(Off:w2n o<w2n n/2+2)by lia.
pose proof(YbF9(dec_clock s)mid dst o _ D O Off Space Step)as First.
pose proof(YbFA(strlit "i")2(dec_clock s)mid i eq_refl I0 Step)as NextI.
pose proof(YbFA(strlit "o")1(dec_clock s)mid o eq_refl O Step)as NextO.
pose proof(YbFA(strlit "n")0(dec_clock s)mid n eq_refl Nn Step)as NextN.
pose proof(YbFA(strlit "dst")0(dec_clock s)mid dst eq_refl D Step)as NextD.
rewrite(proj1 WORD_ADD_0)in NextD,NextN.
pose proof(evaluate_clock _ _ _ _ Step)as Clock;cbn[clock dec_clock set_clock]in Clock.
assert(Ratio:2*w2n(o+n2w 1)%w<=w2n(i+n2w 2)%w+2)by(rewrite !Yq by lia;lia).
pose proof(IH(clock mid)ltac:(lia)mid t _ _ eq_refl NextD NextN NextI NextO Ratio Fit Space Run)as Later.
intros a Away;rewrite Later by exact Away;exact(First a Away).
Qed.
Import Qji QiY.
Definition compact_first_byte:=match YaDg with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Lemma YbFC {F} (s t:state 64 F)dst len:Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w 0) ->0<len ->evaluate(compact_first_byte,s)=(None,t) ->YdH s t(w2n dst)len/\
(exists i,Ya t(strlit "i")i) /\ forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros D I0 Pos E;destruct(Yb4a _ _ _ _ _ E)as[Even|Odd].
- destruct(YEV(Var Local(strlit "dst"))_ s t dst(w2n dst)len D ltac:(lia)Even)as(Loc&_&Keep);split;[exact Keep|split;[exists(n2w 0);unfold Ya;rewrite Loc;exact I0|intros;rewrite Loc;reflexivity]].
- destruct(Ya3 _ _ _ _ Odd)as(u&Byte&Assign).
destruct(YEV(Var Local(strlit "dst"))_ s u dst(w2n dst)len D ltac:(lia)Byte)as(Loc&_&Keep).
destruct(YcY _ _ _ _ Assign)as(v& [= <-] & ->);split;[exact Keep|split;[exists(n2w 1);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;destruct(decide _);congruence]].
Qed.
Theorem YbFD {F} (s t:state 64 F)dst n ret:Ya s(strlit "dst")dst ->Ya s(strlit "n")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YaDg,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n dst)(w2n n/2+2).
Proof.
intros D Nn Fit Space E;destruct(returned_decl _ _ _ _ _ _ _ E)as(flag&u&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(i&v& [= <-] &R2& ->).
lazymatch type of R2 with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;assert(NoEarly:forall(a b:state 64 F)val,evaluate(p,a)<>(Some(panSem.Return val),b))end.
{ intros a b val Early;rewrite evaluate_eqn in Early;cbn[evaluate_body]in Early.
destruct(eval a _)as[[[w]| | ]|];try discriminate Early;destruct(negb _)in Early;lazymatch type of Early with evaluate(?p,_)=_=>exact(Y01 p eq_refl _ _ _ Early)end. }
destruct(Ydv _ _ _ _ _ NoEarly R2)as(before&Setup&Rest).
change(evaluate(compact_first_byte,entry)=(None,before))in Setup.
assert(De:Ya entry(strlit "dst")dst/\Ya entry(strlit "n")n/\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YbFC _ _ _(w2n n/2+2) (proj1 De)(proj2(proj2 De))ltac:(lia)Setup)as(First& (index&Ix) &Other).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(o&z& [= <-] &R3& ->).
destruct(Ydv _ _ _ _ _(fun a b val Early=>Yb98 compact_guard YaDh(Y01 YaDh eq_refl)a b _ Early)R3)as(last&Loop&Ret).
lazymatch type of Loop with evaluate(_,?st)=_=>set(row:=st)in*end.
assert(LoopKeys:Ya row(strlit "dst")dst/\Ya row(strlit "n")n/\Ya row(strlit "i")index/\Ya row(strlit "o")(n2w 1)).
{ unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite(Other(strlit "dst")ltac:(discriminate)),(Other(strlit "n")ltac:(discriminate));unfold Ya in*;intuition. }
destruct LoopKeys as(Dr&Nr&Ir&Or).
pose proof(YbFB row last dst n index(n2w 1)Dr Nr Ir Or ltac:(change(2<=w2n index+2);lia)Fit Space Loop)as Tail.
pose proof(YLk _ _ _ _ Ret)as ->.
intros a Away;change(memory last a=memory s a);rewrite Tail by exact Away;exact(First a Away).
Qed.
End QqH.
Module Qp1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import QpZ.
Definition YbFE:exp 64:=panLang.Load One(increment(strlit "node")(n2w 56)).
Definition YbFF:exp 64:=panLang.Load One(increment(strlit "node")(n2w 48)).
Definition YbFG:=DecCall(strlit "vl")One(strlit "rlp_value_encoded_len")[YbFF;YbFE]
(Assign Local Yxu(Op Add[Var Local Yxu;Var Local(strlit "vl")])).
Import Qp0.
Definition YbFH:=match YbF7 with Seq p _=>p|_=>panLang.Skip end.
Lemma YbFI {F}:@Y11 F(strlit "rlp_bytes_encoded_len").
Proof. apply(Ytn 4);vm_compute;reflexivity. Qed.
Local Opaque Yh.
End Qp1.
Module Qqc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1.
Definition YbFJ(n:word 64):word 64:=(word_lsr n 1+n2w 2)%w.
Lemma YbFK n:w2n(YbFJ n)=w2n n/2+2.
Proof.
assert(H:w2n(word_lsr n 1)=w2n n/2)by(rewrite w2n_lsr;reflexivity).
unfold YbFJ;rewrite Yq;[now rewrite H|rewrite H;pose proof(w2n_lt n);change(dimword 64)with 18446744073709551616 in*;lia].
Qed.
Definition YbFL:=match YbF8 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Lemma YbFM {F} (s t:state 64 F)hp n:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nlen")n ->evaluate(YbFL,s)=(None,t) ->Ya t(strlit "cbuf")hp/\memory t=memory s/\w2n hp+(w2n n/2+2)<=w2n Yz/\w2n n+2<dimword 64.
Proof.
intros C Hp Fit Nn E;destruct(Yrh _ _ _ _ _ E)as(vs&b&ls&rt&val&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args.
change(Some[ValWord(word_lsr n 1+(n2w 2+n2w 0))%w]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
change(lookup_code(code s)(strlit "alloc")[ValWord(YbFJ n)]=Some(b,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdU entry z(YbFJ n)val C eq_refl Run)as(p&Old&Room&End& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Fit);rewrite YbFK in Room.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Mem|split;[lia|]]].
change(w2n Yz)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia.
Qed.
Local Opaque Yh.
Theorem compact_call_range {F} (s t:state 64 F)dst n:code s=Yh ->Ya s(strlit "cbuf")dst ->Ya s(strlit "nlen")n ->w2n n+2<dimword 64 ->w2n dst+(w2n n/2+2)<=dimword 64 ->evaluate(YbFH,s)=(None,t) ->YdH s t(w2n dst)(w2n n/2+2).
Proof.
intros C Buf Len Fit Space E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&Args&L&Run& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "node")(n2w 32));Var Local(strlit "nlen");Var Local(strlit "isl");Var Local(strlit "cbuf")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One _))as[ptr|];[|discriminate Args].
change(eval s(Var Local(strlit "nlen"))=Some(ValWord n))in Len;change(eval s(Var Local(strlit "cbuf"))=Some(ValWord dst))in Buf.
rewrite Len,Buf in Args;destruct(eval s(Var Local(strlit "isl")))as[leaf|];[|discriminate Args];injection Args as<-.
change(lookup_code(code s)(strlit "nibble_list_to_compact")[ptr;ValWord n;leaf;ValWord dst]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite C,YbF4 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YbFD entry z dst n value eq_refl eq_refl Fit Space Run).
Qed.
End Qqc.
Module Qpx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q26 Qec.
Open Scope N_scope.
Import QaO.
Definition YI7 {F} (s:state 64 F)key:=option_map(@shape_of 64) (FLOOKUP(locals s)key).
Definition YbFN {F} key(p:prog 64) :=forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->resumes r ->YI7 t key=YI7 s key.
Lemma YbFO {F} key g b: @YbFN F key b -> @YbFN F key(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|apply N.eqb_neq in C].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(body _ _ _ B Logic.I)|rewrite(IH(clock u)ltac:(lia)u eq_refl t r E ok);exact(body _ _ _ B Logic.I)].
Qed.
Fixpoint shape_checked(p:prog 64) :bool:=match p with|Assign Local name _=>true|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>shape_checked b|Seq a b|If _ a b=>shape_checked a&&shape_checked b|Call(Some(None,None))_ _=>true|Call(Some(Some(Local,name),None))_ _=>true|panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|_=>false end.
Lemma YbFP {F} key name(s u t:state 64 F) :YI7 u key=YI7 t key ->
(key<>name ->YI7 t key=YI7 s key) ->option_map(@shape_of 64)(FLOOKUP(res_var(locals u) (name,FLOOKUP(locals s)name))key)=YI7 s key.
Proof. intros E same;unfold YI7 in*;rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma YbFQ {F} key name(st:state 64 F)value:is_valid_value st Local name value=true ->YI7(set_var name value st)key=YI7 st key.
Proof.
unfold is_valid_value,YI7;cbn[lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[->|];[|reflexivity].
destruct(FLOOKUP(locals st)key);[|discriminate];intro H;apply bool_decide_spec in H;cbn;congruence.
Qed.
Lemma YbFR {F} key p:shape_checked p=true -> @YbFN F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply YbFO,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(YbFP key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;unfold YI7;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[apply YbFQ,V|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ U ok).
+rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all:destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction];destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _)eqn:V;[|injection E as<- <-;contradiction];injection E as<- <-.
exact(YbFQ key name st v V).
+injection E as<- <-;reflexivity.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(YbFP key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;unfold YI7;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Qpx.
Module Qp4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Definition YbFS:=match YbF7 with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbFT {F}:@Y3U F YbFS.
Proof.
apply(YTh(arithmetic_function 5)(Ytn 5));vm_compute;reflexivity.
Qed.
Definition YbFU(base cell:word 64):=w2n cell+8<=w2n base \/w2n Yz<=w2n cell.
Theorem YbFV {F} (s t:state 64 F)hp:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(YbF8,s)=(None,t) ->forall a,YbFU hp a ->memory t a=memory s a.
Proof.
intros Code Hp Fit Run;destruct(YdV _ _ _ _ _ _ Run)as(n&u&Read&R1& ->).
destruct(Yg4 _ _ _ Read)as(nw& ->).
destruct(Ya3 _ _ _ _ R1)as(allocated&Alloc&R2).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(YbFL,entry)=(None,allocated))in Alloc.
assert(Nlen:Ya entry(strlit "nlen")nw)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbFM entry allocated hp nw Code Hp Fit Nlen Alloc)as(Buf&Same&Space&Nfit).
destruct(YdV _ _ _ _ _ _ R2)as(leaf&last&_&R3& ->).
destruct(Ya3 _ _ _ _ R3)as(mid&Mark&Pair).
lazymatch type of Mark with evaluate(?p,?st)=_=>set(flag_entry:=st)in*;set(mark:=p)in*end.
assert(CodeA:code allocated=Yh)by exact(eq_trans(evaluate_code_invariant _ entry _ _ Alloc)Code).
assert(Mem:memory mid=memory flag_entry).
{ refine(f_equal fst(Yf7 _ QcD.Yhb mark eq_refl flag_entry mid None CodeA Mark)). }
assert(CodeM:code mid=Yh)by exact(eq_trans(evaluate_code_invariant _ flag_entry _ _ Mark)CodeA).
assert(Bm:Ya mid(strlit "cbuf")hp).
{ unfold Ya;rewrite(Ybi(strlit "cbuf")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf. }
assert(Nm:Ya mid(strlit "nlen")nw).
{ unfold Ya;rewrite(Ybi(strlit "nlen")mark eq_refl _ _ _ Mark I);unfold flag_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
rewrite(Ybi(strlit "nlen")YbFL eq_refl _ _ _ Alloc I);exact Nlen. }
destruct(Ya3 _ _ _ _ Pair)as(encoded&Compact&Measure).
pose proof(compact_call_range mid encoded hp nw CodeM Bm Nm Nfit ltac:(pose proof(w2n_lt Yz);lia)Compact)as Range.
assert(C:code encoded=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compact)CodeM).
pose proof(f_equal fst(YbFT encoded last None C Measure))as After.
intros a Away;change(memory last a=memory s a);change(memory last=memory encoded)in After;rewrite After,Range.
- rewrite Mem;change(memory allocated a=memory s a);rewrite Same;reflexivity.
- unfold YbFU in Away;lia.
Qed.
End Qp4.
Module QjP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qn8 Qmb Qah Qji Qa5 QZ.
Definition YbFW:=match Yb6b with Seq _(Seq _(Seq _ tail))=>tail|_=>panLang.Skip end.
Definition YbFX(parent node:word 64):YaAS:=[(0,parent);(8,node);(16,n2w 0)].
Lemma header_store {F} (s t:state 64 F)key q off e v:Ya s key q ->eval s e=Some(ValWord v) ->evaluate(panLang.Store(increment key(n2w off))e,s)=(None,t) ->locals t=locals s/\ globals t=globals s/\
forall a,memory t a=if decide(a=(q+n2w off)%w)then panSem.Word v else memory s a.
Proof.
intros Base Value Run;pose proof(YbK s t _ e _ v(Ybe s key q(n2w off)Base)Value Run)as(_&Cell&Away).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybe _ _ _ _ Base),Value in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);[|discriminate].
injection Run as<-;split;[reflexivity|split;[reflexivity|]];intro a;destruct(decide _)as[->|N];auto.
Qed.
Theorem YbFY {F} (s t:state 64 F)q parent node:Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->evaluate(Yb6b,s)=(None,t) ->exists u,evaluate(YbFW,u)=(None,t) /\ locals u=locals s/\ globals u=globals s/\ code u=code s/\
forall a,memory u a=written_value q(YbFX parent node)a(memory s a).
Proof.
intros Cf Top Node Run.
destruct(Ya3 _ _ _ _ Run)as(x&A&R1);destruct(Ya3 _ _ _ _ R1)as(y&B&R2);destruct(Ya3 _ _ _ _ R2)as(u&D&Tail).
destruct(header_store s x _ q 0(Var Local(strlit "top"))parent Cf Top A)as(Lx&Gx&Mx).
assert(Cx:Ya x(strlit "cf")q)by(unfold Ya;rewrite Lx;exact Cf).
assert(Nx:Ya x(strlit "child")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ q 8(Var Local(strlit "child"))node Cx Nx B)as(Ly&Gy&My).
assert(Cy:Ya y(strlit "cf")q)by(unfold Ya;rewrite Ly,Lx;exact Cf).
destruct(header_store y u _ q 16(panLang.Const(n2w 0)) (n2w 0)Cy eq_refl D)as(Lu&Gu&Mu).
exists u;split;[exact Tail|split;[congruence|split;[congruence|split]]].
- exact(eq_trans(evaluate_code_invariant _ _ _ _ D)(eq_trans(evaluate_code_invariant _ _ _ _ B)(evaluate_code_invariant _ _ _ _ A))).
-
intro a;rewrite Mu,My,Mx;reflexivity.
Qed.
Import Qqo.
Lemma YbFZ q parent node a old:w2n q+48<=dimword 64 ->(w2n a<w2n q \/w2n q+48<=w2n a) ->written_value q(YbFX parent node)a old=old.
Proof.
intros Room Away;cbn[YbFX written_value];repeat match goal with|-context[decide ?p]=>destruct(decide p)as[Eq|?];[subst a;rewrite Yq in Away by lia;lia|]end;reflexivity.
Qed.
Lemma YbFa:FLOOKUP Yh(strlit "_node_rlp_begin")=Some([(strlit "fr",One);(strlit "node",One)],(Yi guestFn__node_rlp_begin,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
End QjP.
Module Qqr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP.
Lemma YbFb {F} (s t:state 64 F)p key w:shape_checked p=true ->Ya s key w ->evaluate(p,s)=(None,t) ->exists v,Ya t key v.
Proof.
intros Q W Run;pose proof(YbFR key p Q s t None Run I)as Shape;unfold YI7 in Shape;rewrite W in Shape.
destruct(FLOOKUP(locals t)key)as[[[v]| |]|]eqn:V;try discriminate Shape;exists v;exact V.
Qed.
Lemma YbFc {F} (s t:state 64 F)fr buf len pay ret:Ya s(strlit "fr")fr ->Ya s(strlit "cbuf")buf ->Ya s(strlit "clen")len ->Ya s Yxu pay ->evaluate(YbEp,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros Fr Buf Len Pay E;destruct(YcO _ _ _ _ _ _ E)as(u&A&E1).
destruct(YcO _ _ _ _ _ _ E1)as(v&B&E2).
destruct(YcO _ _ _ _ _ _ E2)as(z&D&Ret).
pose proof(Ypj _ _ _ Ret)as ->.
destruct(header_store s u _ fr 24(Var Local(strlit "cbuf"))buf Fr Buf A)as(Lu&Gu&Mu).
assert(FrU:Ya u(strlit "fr")fr)by(unfold Ya;rewrite Lu;exact Fr).
assert(L:Ya u(strlit "clen")len)by(unfold Ya;rewrite Lu;exact Len).
destruct(header_store u v _ fr 32(Var Local(strlit "clen"))len FrU L B)as(Lv&Gv&Mv).
assert(FrV:Ya v(strlit "fr")fr)by(unfold Ya;rewrite Lv;exact FrU).
assert(P:Ya v Yxu pay)by(unfold Ya;rewrite Lv,Lu;exact Pay).
destruct(header_store v z _ fr 40(Var Local Yxu)pay FrV P D)as(_&Gz&Mz).
split;[change(globals z=globals s);congruence|intros a N1 N2 N3;change(memory z a=memory s a);rewrite Mz,Mv,Mu;repeat destruct(decide _);congruence].
Qed.
Theorem YbFd {F} (s t:state 64 F)hp fr ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "fr")fr ->evaluate(Yi guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->forall a,YbFU hp a ->a<>(fr+n2w 24)%w ->a<>(fr+n2w 32)%w ->a<>(fr+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Hp Fit Fr E;destruct(returned_decl _ _ _ _ _ _ _ E)as(tag&u&Read&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(x&v& [= <-] &B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(y&z& [= <-] &C& ->).
destruct(returned_decl _ _ _ _ _ _ _ C)as(cl&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in*;set(choose:=p)in*;destruct(Ydv choose _ _ _ _(fun a b v R=>Yun choose eq_refl a b(Some(panSem.Return v))R)Run)as(mid&Prepare&Stores)end.
assert(Initial:Ya entry(strlit "cbuf")(n2w 0) /\Ya entry(strlit "clen")(n2w 0) /\Ya entry Yxu(n2w 0)).
{ unfold entry,Ya,Yxu;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Initial as(Buf&Len&Pay).
destruct(YbFb entry mid choose _ _ eq_refl Buf Prepare)as(b&Wb);destruct(YbFb entry mid choose _ _ eq_refl Len Prepare)as(l&Wl);destruct(YbFb entry mid choose _ _ eq_refl Pay Prepare)as(p&Wp).
assert(Fm:Ya mid(strlit "fr")fr).
{ unfold Ya;rewrite(Ybi(strlit "fr")choose eq_refl _ _ _ Prepare I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
destruct(YbFc mid last fr b l p _ Fm Wb Wl Wp Stores)as[_ Writes].
intros a Away N1 N2 N3;change(memory last a=memory s a);rewrite Writes by assumption.
destruct(Yqs _ _ entry mid Prepare)as[(w&_&_&Exec)| ->];[exact(YbFV entry mid hp M Hp Fit Exec a Away)|reflexivity].
Qed.
End Qqr.
Module Qpk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Theorem YbFe {F} (s t:state 64 F)q parent node hp:code s=Yh ->Ya s(strlit "cf")q ->Ya s(strlit "top")parent ->Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->w2n Yz<=w2n q ->w2n q+48<=dimword 64 ->evaluate(Yb6b,s)=(None,t) ->Ya t(strlit "top")q/\
memory t q=panSem.Word parent/\memory t(q+n2w 8)%w=panSem.Word node/\
forall a,YbFU hp a ->w2n a<w2n q \/w2n q+48<=w2n a ->memory t a=memory s a.
Proof.
intros C Cf Top Node Hp Bounded High Fit E;destruct(YbFY s t q parent node Cf Top Node E)as(u&Tail&Lu&Gu&Cu&Mu).
destruct(Ya3 _ _ _ _ Tail)as(v&Call&Assign).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "cf");Var Local(strlit "child")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Cf,Node in Args;injection Args as<-.
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord q;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,C,YbFa in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fr:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu;exact Hp).
pose proof(YbFd entry z hp q ret(eq_trans Cu C)H Bounded(proj1 Fr)Run)as Rest.
destruct(YcY _ _ _ _ Assign)as(value&Val& ->).
change(FLOOKUP(locals u)(strlit "cf")=Some value)in Val;rewrite Lu,Cf in Val;injection Val as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
assert(Cells:forall off,off=0 \/off=8 ->memory z(q+n2w off)%w=written_value q(YbFX parent node)(q+n2w off)%w(memory s(q+n2w off)%w)).
{ intros off Alt;rewrite Rest;try(unfold YbFU;right;rewrite Yq by lia;lia);try(intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia);apply Mu. }
assert(Valid:List.Forall(fun iw:N*word 64=>fst iw<dimword 64)(YbFX parent node))by repeat constructor.
split;[specialize(Cells 0(or_introl eq_refl));rewrite YUa in Cells by(exact Valid|| (vm_compute;reflexivity));rewrite(proj1 WORD_ADD_0)in Cells;exact Cells|split].
- specialize(Cells 8(or_intror eq_refl));rewrite YUa in Cells by(exact Valid|| (vm_compute;reflexivity));exact Cells.
- intros a Outside Away;change(memory z a=memory s a);rewrite Rest;try exact Outside;try(intro Eq;subst a;rewrite Yq in Away by lia;lia);change(memory u a=memory s a);rewrite Mu;apply YbFZ;assumption.
Qed.
Import Qfz.
End Qpk.
Module Qmx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Parameters.
Import Qfz.
Fixpoint packed_rlp_links(m:word 64->word_lab 64)low(frames:list(word 64)):Prop:=match frames with|[]=>low<=scratchEnd|q::rest=>low<=w2n q/\q<>n2w 0/\m q=panSem.Word(YEy rest) /\packed_rlp_links m(w2n q+48)rest end.
Lemma YbFf m low frames:packed_rlp_links m low frames ->low+48*N.of_nat(List.length frames)<=scratchEnd.
Proof.
revert low;induction frames as[|q rest IH];intros low Links;[change(low+0<=scratchEnd);rewrite N.add_0_r;exact Links|].
destruct Links as(Base&_&_&Tail);specialize(IH _ Tail);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbFg sp:=(sp-scratchStart)/48.
Definition walk_rank(sp:word 64) (frames:list(word 64)):=1+2*YbFg(w2n sp)+N.of_nat(List.length frames).
Definition YbFh:=1+2*YbFg scratchEnd.
Definition Ymk {F} (s:state 64 F)sp frames:=FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s YbL(YEy frames) /\packed_rlp_links(memory s)(w2n sp)frames.
Lemma YbFi {F} (s:state 64 F)sp frames:Ymk s sp frames ->0<walk_rank sp frames<=YbFh.
Proof.
intros(_&Low&_&Chain);pose proof(YbFf _ _ _ Chain);unfold walk_rank,YbFh,YbFg;lia.
Qed.
Definition YbFj(sp next:word 64)(before after:list(word 64)):Prop:=
(exists q,after=q::before/\w2n next+48<=w2n sp) \/
(exists q,before=q::after/\w2n next<=w2n sp).
Lemma YbFk sp next before after:scratchStart<=w2n next ->YbFj sp next before after ->walk_rank next after<walk_rank sp before.
Proof.
intros Low[(q& -> &Drop)|(q& -> &Drop)];unfold walk_rank,YbFg;cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Definition YbFl {F} root(start:state 64 F):=
(forall s,reached root start(While YiT YiB)s ->mapped s ->exists sp frames,Ymk s sp frames) /\
(forall s t sp frames,reached root start(While YiT YiB)s ->mapped s ->Ymk s sp frames ->Yb0M YiT s ->clock s<>0 ->evaluate(YiB,dec_clock s)=(None,t) ->Yb0M YiT t ->exists next after,Ymk t next after/\YbFj sp next frames after).
Theorem YbFm {F} root(start:state 64 F):YbFl root start ->Yb2 root start(While YiT YiB)
(4+(4+Ymm YiB YaE1)*YbFh).
Proof.
intros(Entry&Step)s r t k Site M Run Good Work;destruct(Entry s Site M)as(sp&frames&Layout).
set(inv:=fun st:state 64 F=>fun j:N=>reached root start(While YiT YiB)st/\mapped st/\
((~Yb0M YiT st/\j=0) \/exists ptr chain,Ymk st ptr chain/\j=walk_rank ptr chain)).
eapply N.le_trans with(m:=4+(4+Ymm YiB YaE1)*walk_rank sp frames);
[|pose proof(YbFi _ _ _ Layout);nia].
eapply(Ynt YI YiT YiB inv(Ymm YiB YaE1));
[|split;[exact Site|split;[exact M|right;exists sp,frames;auto]]|exact Run|exact Good|exact Work].
intros st j w res u(Here&Map&View)Guard NZ Clock Body NT.
assert(On:Yb0M YiT st)by(exists w;auto).
destruct View as[(Off&_)|(ptr&chain&Stack& ->)];[contradiction|].
split;[intros h H;exact(Yb0a(dec_clock st)res u h Map Body NT H)|].
pose proof(YbFi _ _ _ Stack)as B;destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(Yb1F YiB eq_refl F _ _ Body).
- assert(Next:reached root start(While YiT YiB)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Body|auto]]).
pose proof(YQ _ _ _ _ Body Map)as Mu;destruct(classical_dec(Yb0M YiT u))as[Active|Off].
+destruct(Step st u ptr chain Here Map Stack On ltac:(lia)Body Active)as(next&after&Packed&Move).
exists(walk_rank next after);split;[apply YbFk;[exact(proj1(proj2 Packed))|exact Move]|].
split;[exact Next|split;[exact Mu|right;exists next,after;auto]].
+exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
End Qmx.
Module Qp8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Example push_tail_global:call_global_check(strlit "scratch_ptr")(preserves_key(strlit "scratch_ptr")16)Yb6b=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbFn m m' frames low lower:lower<=low ->packed_rlp_links m low frames ->(forall a,low<=w2n a ->m' a=m a) ->packed_rlp_links m' lower frames.
Proof.
revert low lower;induction frames as[|p rest IH];intros low lower Le Chain Same.
- cbn[packed_rlp_links]in*;lia.
- destruct Chain as(Base&NZ&Link&More);cbn[packed_rlp_links];split;[lia|split;[exact NZ|split;[rewrite Same by lia;exact Link|]]].
apply(IH(w2n p+48));[lia|exact More|intros;apply Same;lia].
Qed.
Theorem YbFo {F} (s t:state 64 F)sp fp hp node frames:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbL(YEy frames) ->packed_rlp_links(memory s)(w2n sp)frames ->Ya s(strlit "child")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->w2n Yz<=w2n fp ->evaluate(YXO,s)=(None,t) ->exists q,w2n fp<=w2n q/\ w2n q+48<=w2n sp/\ Ya t YbL q/\
Ymk t q(q::frames) /\
memory t(q+n2w 8)%w=panSem.Word node/\
forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros C Sp Fp Range Top Stack Child Hp Fit Ordered Run;rewrite fill_push_code in Run.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YzS in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyZ(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yqi(n2w 48)sp)in*;specialize(Room(proj2 Range));change(w2n q+48<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "cf")q/\Ya entry YbL(YEy frames) /\Ya entry(strlit "child")node).
{ unfold entry,YbL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(M:memory entry=memory s)by exact Mem.
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }
destruct(YbFe entry u q(YEy frames)node hp(eq_trans Cz C) (proj1 Q) (proj1(proj2 Q))(proj2(proj2 Q))H Fit ltac:(lia)ltac:(pose proof(w2n_lt sp);lia)Fill)as(New&Link&Node&Away).
assert(Outside:forall a,w2n a+8<=w2n hp \/w2n sp<=w2n a ->memory u a=memory s a).
{ intros a A;rewrite Away;[rewrite M;reflexivity|unfold YbFU;lia|lia]. }
exists q;split;[exact Above|split;[exact Room|split;[apply YcI;[discriminate|exact New]|]]].
split;[|exact(conj Node Outside)].
assert(G:FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals entry)(strlit "scratch_ptr"))by(exact(YbI(strlit "scratch_ptr")_(Ybx _ 16)Yb6b push_tail_global entry u _(eq_trans Cz C)Fill)).
unfold Ymk;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity|].
split;[change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Ordered;lia|].
split;[apply YcI;[discriminate|exact New]|].
change(packed_rlp_links(memory u)(w2n q)(q::frames));split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Link|]]].
apply(YbFn(memory s) (memory u)frames(w2n sp) (w2n q+48)Room Stack);intros;apply Outside;auto.
Qed.
End Qp8.
Module Qa7p.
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
Import Qvt.
Inductive key_fact:=Unknown|Bytes|Nibbles|InsertEntry.
Definition YbFp(f:funname):=if bool_decide(f=strlit "mpt_set")then Bytes
else if bool_decide(f=strlit "_mpt_insert_node")then InsertEntry else Unknown.
Definition nibble_args:list(exp 64):=map(fun k=>Var Local(strlit k)) ["m";"key";"klen"].
Definition YbFq(e wanted:exp 64):=match e,wanted with|Var Local a,Var Local b=>bool_decide(a=b)
|RField i(Var Local a),RField j(Var Local b)=>N.eqb i j&&bool_decide(a=b)
|Const a,Const b=>bool_decide(a=b)
|_,_=>false end.
Fixpoint same_args es xs:=match es,xs with|[],[]=>true|e::tail,x::rest=>YbFq e x&&same_args tail rest|_,_=>false end.
Lemma YbFr e x:YbFq e x=true ->e=x.
Proof.
destruct e,x;cbn[YbFq];try discriminate;repeat match goal with|- context[match ?z with _=>_ end]=>destruct z;try discriminate end;intros H;first[apply bool_decide_spec in H;congruence|apply andb_true_iff in H as[A B];apply N.eqb_eq in A;apply bool_decide_spec in B;congruence].
Qed.
Lemma YbFs es xs:same_args es xs=true ->es=xs.
Proof. revert xs;induction es;intros[|x xs];cbn;try discriminate;auto.
intro H;apply andb_true_iff in H as[A B];rewrite(YbFr _ _ A),(IHes _ B);reflexivity. Qed.
Definition YbFt tag k f(args:list(exp 64)):=match tag with|Bytes=>if bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key") &&same_args args nibble_args then Nibbles else Unknown|_=>Unknown end.
Definition YbFu tag k:=match tag with Nibbles=>if bool_decide(k=strlit "nk")then Unknown else Nibbles|_=>Unknown end.
Definition YbFv(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "result") &&bool_decide(b=strlit "slot") &&bool_decide(c=strlit "go")|_=>false end.
Definition YbFw tag f args:=if bool_decide(f=strlit "_mpt_insert_node")then
match tag with Nibbles=>same_args args Yb1g|_=>false end else true.
Fixpoint check_keys tag(p:prog 64):bool:=
(if YbFv p then match tag with InsertEntry=>true|_=>false end else true) &&match p with|Seq a b=>check_keys tag a&&check_keys Unknown b|If _ a b=>check_keys tag a&&check_keys tag b|While _ b=>check_keys Unknown b|Dec k _ _ b=>check_keys(YbFu tag k)b|DecCall k _ f args b=>match YbFp f with Unknown=>check_keys(YbFt tag k f args)b|_=>false end|Call(Some(_,Some(_,(_,h))))f args=>YbFw tag f args&&check_keys Unknown h|Call _ f args=>YbFw tag f args|_=>true end.
Definition key_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=check_keys(YbFp(fst d))(fst(snd(snd d))).
Example guest_keys_checked:forallb key_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_marked:YbFv(Yi guestFn__mpt_insert_node)=true.
Proof. reflexivity. Qed.
End Qa7p.
Module Qa7q.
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
Definition YbFx known(f:funname) (args:list(exp 64)):bool:=if bool_decide(f=strlit "mpt_set")then match args with|[_;_;Const n;_;_]=>w2n n<=?32|[_;_;Var Local k;_;_]=>known&&bool_decide(k=strlit "klen")
|_=>false end else true.
Definition YbFy k f:=bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word").
Fixpoint short_setters(known:bool) (p:prog 64):bool:=match p with|Seq a b=>short_setters known a&&short_setters false b|If _ a b=>short_setters known a&&short_setters known b|While _ b|Dec _ _ _ b=>short_setters false b|DecCall k _ f args b=>YbFx known f args&&short_setters(YbFy k f)b|Call(Some(_,Some(_,(_,h))))f args=>YbFx known f args&&short_setters false h|Call _ f args=>YbFx known f args|_=>true end.
Definition YbFz(d:funname*(list(varname*shape)*(prog 64*shape))) :=short_setters false(fst(snd(snd d))).
Example all_setter_sites_checked:forallb YbFz(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbG0 f ps b sh:FLOOKUP Yh f=Some(ps,(b,sh)) ->short_setters false b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->short_setters false b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof all_setter_sites_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
End Qa7q.
Module Qa7r.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QaO Qaw Qap.
Open Scope N_scope.
Local Opaque evaluate.
Definition YbG1(length:word 64) (ret:panSem.v 64):=exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ (w=n2w 64 \/w=(n2w 2*length)%w).
Definition YbG2 {F} (p:prog 64):=forall(s t:state 64 F)len ret,Ya s(strlit "klen")len ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YbG1 len ret.
Lemma YbG3 {F} a b:framed(strlit "klen")a=true ->@YbG2 F a ->@YbG2 F b ->@YbG2 F(Seq a b).
Proof.
intros Frame A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]u]eqn:R;[injection E as -> ->;eapply A;eassumption|].
eapply B;[unfold Ya;rewrite(Ybi _ _ Frame s u None R I);exact Len|exact E].
Qed.
Lemma YbG4 {F} g a b:@YbG2 F a ->@YbG2 F b ->@YbG2 F(If g a b).
Proof.
intros A B s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma YbG5 {F} name sh f es p:strlit "klen"<>name ->@YbG2 F p ->@YbG2 F(DecCall name sh f es p).
Proof.
intros D P s t len ret Len E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&u&last&_&_&_&Tail&_).
eapply P;[|exact Tail];unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Len.
Qed.
Lemma YbG6 {F} p:YaMa p=true ->@YbG2 F p.
Proof. intros C s t len ret _ E;exact(False_rect _(Ymq p C s t ret E)). Qed.
Theorem YbG7 {F}:@YbG2 F(Yi guestFn_mpt_nibble_key).
Proof.
cbn[Yi guestFn_mpt_nibble_key body].
repeat first[apply YbG3;[reflexivity| |]|apply YbG4|apply YbG5;[discriminate|]|solve[apply YbG6;reflexivity]].
all:intros s t len ret Len E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;try discriminate E;try rewrite Len in E;destruct(FLOOKUP _ _)as[ptr|]eqn:P in E;try discriminate;cbn[option.OPTION_BIND ValWord andb list.EVERY forallb List.map pan_op option_map]in E.
all:destruct(_<=?_)in E;try discriminate E;injection E as<- _.
all:eexists;eexists;split;[reflexivity|].
- left;reflexivity.
- right;reflexivity.
Qed.
Corollary YbG8 {F} (s t:state 64 F)len ret:Ya s(strlit "klen")len ->w2n len<=32 ->evaluate(Yi guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->exists ptr w,ret=panSem.RStruct[ptr;ValWord w] /\ w2n w<=64.
Proof.
intros L Size E;destruct(YbG7 s t len ret L E)as(ptr&w&R& [->| ->]);eexists;eexists;split;[exact R| |exact R|];[reflexivity|].
replace(n2w 2*len)%w with(n2w(2*w2n len):word 64)by(rewrite<-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small;[lia|change(2*w2n len<18446744073709551616);lia].
Qed.
End Qa7r.
Module Qa7s.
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
Import Qa7q.
Definition YbG9 {F} (s:state 64 F)known:=known=true ->exists w,Ya s(strlit "klen")w/\w2n w<=32.
Definition YbGA {F} p(s:state 64 F):=exists known,short_setters known p=true/\YbG9 s known.
Lemma YbGB {F} (s:state 64 F):YbG9 s false.
Proof. discriminate. Qed.
Definition YbGC {F} :=forall(s t:state 64 F)args b ls sh v,code s=Yh ->entry_call s(strlit "rlp_encode_word")args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\w2n w<=32.
Local Opaque Yh evaluate.
Lemma YbGD {F} (s:state 64 F)f es b ls sh:code s=Yh ->entry_call s f es b ls sh ->short_setters false b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yh f)as[[ps[p rt]]|]eqn:D;[|discriminate].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok end;[|discriminate].
injection Look as<- _ _;exact(YbG0 _ _ _ _ D).
Qed.
Lemma YbGE {F} p(s:state 64 F)q u:@YbGC F ->code s=Yh ->child_run p s q u ->YbGA p s ->YbGA q u.
Proof.
intros Enc C Step(known&Syntax&Bound);destruct Step;cbn[short_setters]in Syntax.
- exists false;auto using YbGB.
- exists known;apply andb_true_iff in Syntax;tauto.
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbGB].
- exists known;destruct(negb _);apply andb_true_iff in Syntax;tauto.
- exists false;split;[eapply YbGD;eassumption|apply YbGB].
- exists false;split;[eapply YbGD;eassumption|apply YbGB].
- exists false;auto using YbGB.
- exists false;split;[exact Syntax|apply YbGB].
- exists false;apply andb_true_iff in Syntax;split;[tauto|apply YbGB].
- exists(YbFy key f);apply andb_true_iff in Syntax;split;[tauto|].
unfold YbG9,YbFy;intro Mark;apply andb_true_iff in Mark as[K Fn];apply bool_decide_spec in K,Fn;subst key f.
destruct(Enc s u args body ls rt val C H H0)as(w& -> &Small).
exists w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Small].
Qed.
Theorem YbGF {F} root(start:state 64 F)p s:
@YbGC F ->code start=Yh ->short_setters false root=true ->reached root start p s ->YbGA p s.
Proof.
intros Enc C Entry R;induction R;[exists false;auto using YbGB|].
exact(YbGE _ _ _ _ Enc(YP _ _ C _ _ R)H IHR).
Qed.
End Qa7s.
Module Qa7t.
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
Import Qa7q Qa7s Qa6R.
Local Opaque Yh.
Lemma YbGG {F} known(s:state 64 F)args vs:YbG9 s known ->YbFx known(strlit "mpt_set")args=true ->OPT_MMAP(eval s)args=Some vs ->exists a b w d e,vs=[a;b;ValWord w;d;e] /\w2n w<=32.
Proof.
intros Known OK Args;destruct args as[|a[|b[|l[|d[|e tail]]]]];try discriminate OK;try solve[destruct l;try destruct v;discriminate OK].
destruct tail;[|destruct l;try destruct v;discriminate OK].
assert(Len:exists w,eval s l=Some(ValWord w) /\ w2n w<=32).
{ destruct l;cbn[YbFx]in OK;try discriminate OK.
- eexists;split;[reflexivity|apply N.leb_le;exact OK].
- destruct v;[|discriminate OK];change(known&&bool_decide(m=strlit "klen")=true)in OK.
apply andb_true_iff in OK as[K Eq];apply bool_decide_spec in Eq;subst m;exact(Known K). }
destruct Len as(w&V&Small);cbn[OPT_MMAP]in Args;rewrite V in Args.
destruct(eval s a), (eval s b), (eval s d), (eval s e);try discriminate Args.
injection Args as<-;repeat eexists;exact Small.
Qed.
Theorem YbGH {F} known(s:state 64 F)args pc ls sh:YbG9 s known ->YbFx known(strlit "mpt_set")args=true ->code s=Yh ->entry_call s(strlit "mpt_set")args pc ls sh ->exists w,Ya(set_locals ls(dec_clock s))(strlit "klen")w/\w2n w<=32.
Proof.
intros K Ok C(vs&Args&Look&_);destruct(YbGG known s args vs K Ok Args)as(a&b&w&d&e& -> &Small).
unfold lookup_code in Look;rewrite C,Yb1b in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh;exists w;split;[|exact Small].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qa7t.
Module Qa7u.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfu QF1 Qa7k QdS Qaw QaB QaO QU QT QN Qay QaC.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YbGI(ret:panSem.v 64):=exists size,ret=ValWord(n2w size) /\ 1<=size<=9.
Lemma YbGJ {F} g a b tail(s t:state 64 F)ret:evaluate(Seq(If g(Seq(StoreByte a b)(panLang.Return(Const(n2w 1))))Skip)tail,s)=(Some(panSem.Return ret),t) ->YbGI ret \/evaluate(tail,s)=(Some(panSem.Return ret),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;auto].
destruct(evaluate(Seq _ _,s))as[[r|]u]eqn:R.
- injection E as -> ->;destruct(Yb90 _ _ _ _ _ _ R)as(z&_&End).
left;exists 1;split;[exact(proj1(Yl7 z _(Const(n2w 1))_ _ eq_refl End))|lia].
- rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(StoreByte a b,s))as[[r|]z];[discriminate|rewrite evaluate_eqn in R;discriminate].
Qed.
Theorem YbGK {F} (s t:state 64 F)ret:code s=Yh ->evaluate(Y2C,s)=(Some(panSem.Return ret),t) ->YbGI ret.
Proof.
intros C E;destruct(YbGJ _ _ _ _ _ _ _ E)as[Done|Tail];[exact Done|].
destruct(YbGJ _ _ _ _ _ _ _ Tail)as[Done|Long];[exact Done|].
destruct(Ybb _ _ _ _ _ _ _ _ Long)as(vs&pc&ls&sh&rv&mid&last&Args&Look&Run&Rest&_).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "w"))as[v|];[injection Args as<-|discriminate].
assert(D:FLOOKUP Yh(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yi guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok eqn:Accept in Look end;[|discriminate Look].
injection Look as Pc Ls Sh;subst pc ls sh.
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Other];subst.
destruct v as[[w]| |];try discriminate Shape.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDS entry mid w rv V Run)as(n& -> &Bound).
destruct(Yb90 _ _ _ _ _ _ Rest)as(u&Byte&More).
destruct(YaD(YbDh(strlit "w"))YbDc u last ret eq_refl More)as(z&Call&End).
assert(Nz:Ya z(strlit "ll")(n2w n)).
{ unfold Ya;rewrite(Ybi(strlit "ll") (YbDh(strlit "w"))eq_refl u z None Call I),(Yb91 _ _ _ _ Byte).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Rv:eval z(Op asm.Add[Const(n2w 1);Var Local(strlit "ll")])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP];rewrite Nz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exists(1+n);split;[exact(proj1(Yl7 _ _ _ _ _ Rv End))|lia].
Qed.
End Qa7u.
Module Qa7v.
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
Import Qa7q.
Import lemmas.
Import QG Qa7q Qa7s Qa7t Qa7u QF1.
Local Opaque Yh evaluate.
Theorem YbGL {F}:@YbGC F.
Proof.
intros s t args b ls sh v C(vs&_&Look&_)E.
assert(D:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B _ _;subst b;destruct(YbGK(set_locals ls(dec_clock s))t v C E)as(n& -> &Small).
exists(n2w n);split;[reflexivity|];rewrite w2n_n2w,N.mod_small;[lia|change(n<18446744073709551616);lia].
Qed.
Theorem YbGM {F} (start s:state 64 F)kind args b ls sh:code start=Yh ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)s ->QJ.entry_call s(strlit "mpt_set")args b ls sh ->exists n,Ya(set_locals ls(dec_clock s))(strlit "klen")n/\w2n n<=32.
Proof.
intros C Site Args;destruct(YbGF QG.entry_call start _ s YbGL C eq_refl Site)as(known&Q&K).
eapply(YbGH known s args b ls sh K);[|exact(YP _ _ C _ _ Site)|exact Args].
destruct kind as[[dst[[tag[key h]]|]]|];cbn[short_setters]in Q;try exact Q;apply andb_true_iff in Q;tauto.
Qed.
End Qa7v.
Module Qa7w.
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
Import Qa7q Qa7p Qvt Qa7r.
Definition YbGN {F} tag(s:state 64 F):Prop:=match tag with|Unknown=>True|Bytes=>exists w,Ya s(strlit "klen")w/\w2n w<=32|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64|InsertEntry=>exists n,Ya s(strlit "klen")n/\Ya s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque Yh evaluate.
Lemma YbGO {F} (s u:state 64 F)tag key f args b ls sh v:code s=Yh ->YbGN tag s ->entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->YbGN(YbFt tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K(vs&Args&Look&_)E;destruct tag;cbn[YbFt];try exact I.
destruct(_&&_)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as[Mark As];apply andb_true_iff in Mark as[Key Fn].
apply bool_decide_spec in Key,Fn;apply YbFs in As;subst key f args.
destruct K as(len&L&Small);cbn[nibble_args List.map OPT_MMAP eval]in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m"))as[m|],(FLOOKUP(locals s)(strlit "key"))as[k|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],
(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(B:Ya entry(strlit "klen")len)by(unfold entry,Ya;cbn[locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbG8 entry u len v B Small E)as(ptr&n& -> &Bound).
exists ptr,n;split;[cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma YbGP {F} (s:state 64 F)tag key val:YbGN tag s ->YbGN(YbFu tag key)(set_var key val s).
Proof.
destruct tag;cbn[YbFu];try exact(fun _=>I).
intros(ptr&n&P&B);destruct(bool_decide _)eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true)by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qa7w.
Module Qa7x.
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
Import Qa7q Qa7p Qvt Qa7r QG Qa7v Qa7w Qa6Q Qa6S QcT QQ.
Local Opaque evaluate.
Lemma YbGQ f ps b sh:FLOOKUP Yh f=Some(ps,(b,sh)) ->check_keys(YbFp f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->check_keys(YbFp f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yh.
Lemma YbGR {F} (s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->check_keys(YbFp f)b=true.
Proof.
intros C(vs&_&Look&_);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yh f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as<- _ _;exact(YbGQ _ _ _ _ D).
Qed.
Lemma YbGS {F} (start s:state 64 F)tag kind f args b ls sh:code start=Yh ->reached QG.entry_call start(Call kind f args)s ->YbGN tag s ->YbFw tag f args=true ->QJ.entry_call s f args b ls sh ->YbGN(YbFp f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold YbFp;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
- apply bool_decide_spec in S;subst f;exact(YbGM start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node"))eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold YbFw in Ok.
change(match tag with Nibbles=>same_args args Yb1g|_=>false end=true)in Ok.
destruct tag;try discriminate Ok;apply YbFs in Ok;subst args.
destruct K as(ptr&n&P&Size);destruct(Yb1h s ptr n b ls sh P Args(YP _ _ C _ _ Site))as(_&Len&Zero).
exists n;auto.
Qed.
Definition YbGT {F} p(s:state 64 F):=exists tag,check_keys tag p=true/\YbGN tag s.
Theorem YbGU {F} (start:state 64 F)p s:code start=Yh ->reached QG.entry_call start p s ->YbGT p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as(tag&Syn&K).
pose proof(YP _ _ C _ _ R)as Code.
destruct H;cbn[check_keys]in Syn;apply andb_true_iff in Syn as[_ Syn].
+exists(YbFu tag x);split;[exact Syn|apply YbGP;exact K].
+exists tag;apply andb_true_iff in Syn;tauto.
+exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+exists(YbFp f);split;[eapply YbGR;eassumption|].
eapply(YbGS start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as[[dst[[exc[key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+pose proof(YbGR s f args body ls rt Code H)as Ch.
exists(YbFp f);split;[exact Ch|destruct(YbFp f);try discriminate Syn;exact I].
+exists Unknown;exact(conj Syn I).
+exists Unknown;exact(conj Syn I).
+exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+exists(YbFt tag key f args);destruct(YbFp f);try discriminate Syn;split;[exact Syn|].
exact(YbGO s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem YbGV {F} (start s:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn__mpt_insert_node)s ->YbGN InsertEntry s.
Proof.
intros C Site;destruct(YbGU start _ s C Site)as(tag&Syn&K).
assert(Sound:forall p,check_keys tag p=true ->YbFv p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn[check_keys]in Q;apply andb_true_iff in Q as[Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked)as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End Qa7x.
Module Qa7y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Definition YbGW(p:prog 64):=match p with|DecCall k _ f[Op asm.Add[Var Local a;Var Local b]]_=>bool_decide(k=strlit "buf") &&bool_decide(f=strlit "alloc") &&bool_decide(a=strlit "hl") &&bool_decide(b=strlit "payload")
|_=>false end.
Definition YbGX k f(args:list(exp 64)):=bool_decide(k=strlit "hl") &&bool_decide(f=strlit "rlp_list_header_len") &&same_args args[Var Local(strlit "payload")].
Fixpoint check_header fresh(p:prog 64):bool:=
(if YbGW p then fresh else true) &&match p with|Seq a b|If _ a b=>check_header false a&&check_header false b|While _ b|Dec _ _ _ b=>check_header false b|DecCall k _ f args b=>check_header(YbGX k f args)b|Call(Some(_,Some(_,(_,h))))_ _=>check_header false h|_=>true end.
Local Opaque Yh.
End Qa7y.
Module Qa7z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Definition payload_room {F} root(start:state 64 F):=forall s,reached root start YbEz s ->mapped s ->forall n,Ya s(strlit "payload")n ->w2n n+9<dimword 64.
End Qa7z.
Module Qa80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Import Qa7z.
Section HeaderPost.
Context {F:Type}.
Variable post:state 64 F->Prop.
Hypothesis installed:forall(s u:state 64 F)k f args b ls rt val,code s=Yh ->YbGX k f args=true ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->post(set_var k val(set_locals(locals s)u)).
End HeaderPost.
End Qa80.
Module Qa81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Import Qa7z Qa80.
Import lemmas.
Lemma YbGY {F} (s:state 64 F)a b:Ya s(strlit "hl")a ->Ya s(strlit "payload")b ->eval s YbEy=Some(ValWord(a+b)%w).
Proof. intros A B;unfold YbEy;cbn[eval extra.OPT_MMAP];rewrite A,B;change(Some(@ValWord 64(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
End Qa81.
Module Qa82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import Qa7o QnN Qm7 Qa81.
Import lemmas.
Definition YbGZ:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local Yxu]YbEz.
End Qa82.
Module Qa83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qn8 Qmb Qah Qji.
Definition YwH:=match YiB with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _))))=>p|_=>panLang.Skip end.
Definition YbGa:=[strlit "_node_needs_rlp"].
Lemma YbGb {F} p(s t:state 64 F)r:arithmetic_body(reader_env YbGa)p=true ->code s=Yh ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(YTh _(YbDv YbGa _)p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma YbGc {F} (s t:state 64 F):evaluate(While YaDp child_step,s)=(None,t) ->exists i,Ya t(strlit "i")i.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDp)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active.
- destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Yun child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
exact(IH(clock mid)ltac:(lia)mid t eq_refl E).
- injection E as<-;unfold YaDp,YaDo,YaDm in G;cbn[local_arg eval extra.OPT_MMAP]in G.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:L;try discriminate G;exists i;exact L.
Qed.
Theorem YbGd {F} (s t:state 64 F)top a:code s=Yh ->Ya s(strlit "top")top ->a<>(top+n2w 16)%w ->evaluate(YwH,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(Yb4a _ _ _ _ _ E)as[Ext|Other].
- destruct(Yb4a _ _ _ _ _ Ext)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity].
destruct(Ya3 _ _ _ _ Take)as(u&Store&Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(YbGb p u t None eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Store)Code)Tail)end.
exact(proj2(proj2(YbK s u _(panLang.Const(n2w 1))_(n2w 1) (Ybe s _ top(n2w 16)Top)eq_refl Store))a Away).
- destruct(Yb4a _ _ _ _ _ Other)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity].
destruct(YdV _ _ _ _ _ _ Take)as(v&u&Read&Run& ->).
destruct(Ya3 _ _ _ _ Run)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(While YaDp child_step,entry)=(None,mid))in Loop.
destruct(YbGc entry mid Loop)as(i&Idx).
assert(T:Ya mid(strlit "top")top).
{ unfold Ya;rewrite(Ybi(strlit "top")(While YaDp child_step)eq_refl _ _ _ Loop I).
unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(YbK mid u _(Var Local(strlit "i"))_ i(Ybe mid _ top(n2w 16)T)Idx Store))a Away).
rewrite(YbGb(While YaDp child_step)entry mid None eq_refl Code Loop);reflexivity.
Qed.
Import Qfz QZ QaL.
End Qa83.
Module Qpo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qmb Qah Qqg Qa7o Qn8 Qa82 QcX QpO Qec Qa0 Qok Qqo Qa83 Qjy.
Lemma YbGe:FLOOKUP Yh(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yi guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh.
Definition YbGf:=match YwH with If _ _ p=>p|_=>panLang.Skip end.
End Qpo.
Module QoC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy.
Definition YbGg:=match Yi guestFn__node_rlp_fill with|DecCall _ _ _ _(DecCall _ _ _ _(Seq a(Seq b(Seq c(Seq d _))))) =>Seq a(Seq b(Seq c d))
|_=>panLang.Skip end.
Example setup_keeps_scratch:call_global_check(strlit "scratch_ptr") (preserves_key(strlit "scratch_ptr")16)YbGg=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbGh {F} (s t:state 64 F)fr node hp:code s=Yh ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->evaluate(YbGg,s)=(None,t) ->Ymk(set_var YbL(ValWord fr)t)fr[fr] /\
memory t(fr+n2w 8)%w=panSem.Word node/\Ya t(strlit "fr")fr.
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
pose proof(YbI _ _(Ybx _ 16)YbGg setup_keeps_scratch s t _ C Run)as Scratch.
assert(FrT:Ya t(strlit "fr")fr)by(unfold Ya;rewrite(Ybi(strlit "fr")YbGg eq_refl _ _ _ Run Logic.I);exact Fr).
destruct(Ya3 _ _ _ _ Run)as(x&A&R1).
destruct(Ya3 _ _ _ _ R1)as(y&B&R2).
destruct(Ya3 _ _ _ _ R2)as(u&D&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as<-.
assert(Cu:code u=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbFa in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbFd entry z hp fr ret Cu HE Fit FE Exec)as Rest.
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Lo:w2n Yz<=w2n fr)by(exact Low).
assert(Cells:forall off,off=0 \/off=8 ->memory z(fr+n2w off)%w=memory u(fr+n2w off)%w).
{ intros off Alt;apply Rest;try(unfold YbFU;right;rewrite Yq by lia;lia);intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Sep:forall i j,i<48 ->j<48 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Root:memory z fr=panSem.Word(n2w 0)).
{ rewrite<-((proj1 WORD_ADD_0)fr)at 1;rewrite Cells by auto;rewrite Mu,My,Mx.
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 0 16 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 0 8 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _);congruence. }
assert(Child:memory z(fr+n2w 8)%w=panSem.Word node).
{ rewrite Cells by auto;rewrite Mu,My.
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 8 16 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _);congruence. }
split;[|exact(conj Child FrT)].
split;[exact(eq_trans Scratch Sp)|split;[exact Low|split]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[intro Eq;rewrite Eq in Low;change(2952790016<=0)in Low;lia|exact(conj Root Room)]].
Qed.
End QoC.
