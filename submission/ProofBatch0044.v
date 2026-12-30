From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0005 ProofBatch0010 ProofBatch0003 ProofBatch0009 ProofBatch0027 ProofBatch0004 ProofBatch0011 ProofBatch0028 ProofBatch0012 ProofBatch0001 ProofBatch0007 ProofBatch0006 ProofBatch0014 ProofBatch0024 ProofBatch0039 ProofBatch0026 ProofBatch0043 ProofBatch0008 ProofBatch0042 ProofBatch0019 ProofBatch0041 ProofBatch0030 ProofBatch0029 ProofBatch0017 ProofBatch0018 ProofBatch0020 ProofBatch0013 ProofBatch0022 ProofBatch0015 ProofBatch0034 ProofBatch0023 ProofBatch0037 ProofBatch0025 ProofBatch0021 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0036 ProofBatch0035 ProofBatch0040 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters Challenge SourceSemantics NatE SubmissionModel Observations.
From Stdlib Require FunctionalExtensionality.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
Module QaK1.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg.
Definition YcBy:=sourceBase-8.
Definition YcBz(address:N):=1+(heapEnd+39-N.max YcBy address)/40.
Definition YcC0:=Eval vm_compute in YcBz 0.
End QaK1.
Module QaK2.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab.
Definition YcC1:=4+(4+Ymm Yp8 YaE0)*YcC0.
Definition YcC2:=Eval vm_compute in(2+(2+(2+(1+(Yc9t+(1+(YcC1+2))))))).
Local Opaque Ymm.
End QaK2.
Module QaK3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Import QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT.
Import asm.
Import Qa6K QaFm.
Local Opaque evaluate.
Import QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaG3 Qa6S QbR Qa7x Qa7w.
Definition YcC3 {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->exists n,Ya s(strlit "node")n.
Lemma YcC4 {F}:@YcC3 F Yta.
Proof.
intros s t E;let p:=eval hnf in Yta in change(evaluate(p,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma YcC5 {F} k sh e p:k<>strlit "node" ->@YcC3 F p ->@YcC3 F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(YdV _ _ _ _ _ _ E)as(val&z&_&B&_).
destruct(P _ _ B)as(n&N);exists n;unfold Ya in*;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma YcC6 {F}:@YcC3 F Yec.
Proof.
repeat(apply YcC5;[discriminate|]).
intros s t E;destruct(YpV _ _ _ _ E)as(u&Reset&Rest).
destruct(YpV _ _ _ _ Rest)as(v&Choice&Tail).
destruct(YcC4 u v Choice)as(n&N);exists n;unfold Ya in*.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(Ybi(strlit "node")p eq_refl s u None Reset I)in N end;exact N.
Qed.
End QaK3.
Module QaK4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6F Qlf QlV QaN QaO QaC QJ QhW QTA Qdf QU QlR Qh1 QN.
Open Scope N_scope.
Import QbJ.
Definition YcC7 {F}(s:state 64 F):=Ya s(strlit "go")(n2w 0) \/Ya s(strlit "go")(n2w 1).
Definition YcC8(p:prog 64):bool:=match p with|Assign Local key(panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post YcC8[strlit "go"]Yec=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcC9 {F}(s t:state 64 F):YcC7 s ->evaluate(Yec,s)=(None,t) ->YcC7 t.
Proof.
intros Old Run;refine(Yb0g Yec s[strlit "go"]YcC7 _ YcC8 _
Yec insert_flag_writes s t(reached_root _ _)Run Old).
- intros a b S;unfold YcC7,Ya;rewrite(S _(or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold YcC8 in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];destruct(YcY _ _ _ _ E)as(v& [= <-] & ->);unfold YcC7,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QaK4.
Module QaK5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Import QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT.
Import asm.
Import Qa6K QaFm.
Local Opaque evaluate.
Import QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import Qg5 Qnw QaDf.
Import Parameters.
Lemma YcCA {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Yta,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in Yta in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(YnW _ _ _ _ Guard)in E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&Read&_).
destruct(Y7U false(increment(strlit "node")(n2w 0))s val(proj2 Map)Read)as(addr&A&R).
rewrite(Ybe _ _ _ _ N),(proj1 WORD_ADD_0)in A;injection A as<-;lia.
Qed.
Lemma YcCB {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Yec,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4(destruct(YdV _ _ _ _ _ _ Run)as(?x& ?u& ?Read&Tail&_);clear Run;rename Tail into Run).
destruct(YpV _ _ _ _ Run)as(v&Reset&Rest).
destruct(YpV _ _ _ _ Rest)as(z&Choose&Last).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(YcCA st z node);[exact Map| |exact Choose]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition YcCC:=heapEnd+24.
Lemma YcCD {F}(s t:state 64 F)a:mapped s ->Ybu9 s ->evaluate(Yec,s)=(None,t) ->~inactive(strlit "go")t ->memory t a<>memory s a ->w2n a<YcCC.
Proof.
intros Map Cur Run On Changed;destruct(YbuJ s t(proj1 Map)Cur Run)as[Off|(_&node&slot&N&S&Foot)];[contradiction|].
pose proof(YcCB s t node Map N Run)as Bound.
rewrite Foot in Changed;destruct(bool_decide(YbuA slot node a))eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]]_];unfold YcCC,word_add;rewrite w2n_n2w;change(heapEnd)with 33806089704 in*;change(dimword 64)with 18446744073709551616;change(w2n(n2w 8:word 64))with 8||change(w2n(n2w 16:word 64))with 16||change(w2n(n2w 24:word 64))with 24;rewrite N.mod_small by lia;lia.
Qed.
End QaK5.
Module QaK6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Import QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT.
Import asm.
Import Qa6K QaFm.
Local Opaque evaluate.
Import QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Definition YcCE(slot node:word 64):N:=if bool_decide(slot=n2w 0)then w2n node
else if bool_decide(node=n2w 0)then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma YcCF slot node:YcCE slot node<3*dimword 64.
Proof. unfold YcCE;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma YcCG m slot node slot' node':
(slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) ->
(slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->YcCE slot node=YcCE slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold YcCE;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0))eqn:S0;destruct(bool_decide(slot'=n2w 0))eqn:S1;destruct(bool_decide(node=n2w 0))eqn:N0;destruct(bool_decide(node'=n2w 0))eqn:N1;repeat match goal with H:bool_decide ?P=true|- _=>apply bool_decide_spec in H|H:bool_decide ?P=false|- _=>let N:=fresh in assert(N:~P)by(intro K;pose proof(proj2(bool_decide_spec P)K);congruence);clear H end;intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot')by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node)by auto;assert(B:m slot=panSem.Word node')by auto;congruence.
Qed.
Definition YcCH {F}(s:state 64 F)k:word 64:=n2w(YML s k).
Lemma YJu {F}(s:state 64 F)k w:Ya s(strlit k)w ->YcCH s k=w.
Proof. intro H;unfold YcCH,YML;rewrite(Ywj w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition YcCI {F}(s:state 64 F):=YcCE(YcCH s "slot")(YcCH s "node").
Definition YcCJ:=map strlit["level";"result"].
Definition YcCK:=3*dimword 64.
Definition YcCL {F}(s:state 64 F):=YcCI s+YcCK*encode_slots YcCJ s.
Definition YcCM:=YcCK*YbuW YcCJ.
Lemma YcCN {F}(s:state 64 F):YcCL s<YcCM.
Proof.
unfold YcCL,YcCM,YcCK,YcCI;pose proof(YcCF(YcCH s "slot")(YcCH s "node")).
pose proof(YbuX YcCJ s);change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YcCO {F}(s:state 64 F):Ybu9 s ->let p:=YcCH s "slot" in let n:=YcCH s "node" in
p<>n2w 0 ->n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros[(p&n&P&N&H)|N];cbv zeta;rewrite(YJu _ _ _ N).
- rewrite(YJu _ _ _ P);auto.
- contradiction.
Qed.
Lemma YcCP {F}(s u:state 64 F):Ybu9 s ->Ybu9 u ->memory s=memory u ->YcCL s=YcCL u ->encode_slots(map strlit["node";"slot";"level";"result"])s=encode_slots(map strlit["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold YcCL in Eq.
pose proof(YcCF(YcCH s "slot")(YcCH s "node"))as L.
pose proof(YcCF(YcCH u "slot")(YcCH u "node"))as R.
fold(YcCI s)in L;fold(YcCI u)in R;unfold YcCK in Eq.
change(dimword 64)with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots YcCJ s=encode_slots YcCJ u)by lia.
assert(Label:YcCI s=YcCI u)by lia.
pose proof(YcCO s S)as Cs;pose proof(YcCO u U)as Cu;rewrite<-Mem in Cu.
destruct(YcCG _ _ _ _ _ Cs Cu Label)as[Slot Node].
unfold YcCH in Slot,Node;apply(f_equal w2n)in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall(st:state 64 F)key,YML st key<dimword 64).
{ intros st key;unfold YML,YuD;destruct(FLOOKUP(locals st)(strlit key))as[[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(YML s "node"+dimword 64*(YML s "slot"+dimword 64*encode_slots YcCJ s)=YML u "node"+dimword 64*(YML u "slot"+dimword 64*encode_slots YcCJ u)).
rewrite Slot,Node,Reg;reflexivity.
Qed.
End QaK6.
Module QaK7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Import QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT.
Import asm.
Import Qa6K QaFm.
Local Opaque evaluate.
Import QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaG3 QaK4 QaK5 QaK6.
Definition YcCQ:=map strlit["node";"slot";"level";"result"].
Lemma YcCR {F}(s:state 64 F)xs ys:encode_slots(xs++ys)s=encode_slots xs s+YbuW xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn[List.app encode_slots];rewrite IH.
unfold YbuW;cbn[List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition Y4f {F}(entry s:state 64 F):=YbvB entry s/\Ya s(strlit "go")(n2w 1).
Lemma YcCS {F}(entry s u:state 64 F):Y4f entry s ->Y4f entry u ->encode_slots YcCQ s=encode_slots YcCQ u ->YbvC s=YbvC u ->set_clock(clock s)u=s.
Proof.
intros[S Go] [U Go']Index Env;apply(YbvD entry s u S U);[|exact Env].
change(encode_slots(YcCQ++[strlit "go"])s=encode_slots(YcCQ++[strlit "go"])u).
rewrite !YcCR,Index;cbn[encode_slots];rewrite(Ywj w2n _ _ _ Go),(Ywj w2n _ _ _ Go');reflexivity.
Qed.
Definition YcCT:=1+(1+YcCC)*YcCM.
Definition YcCU:=4+(4+Ymm Yec YaDy)*YcCT.
Local Opaque YcCC occupied_prefix YbuQ YbuW encode_slots Yec Ymm.
Theorem YcCV {F} (s:state 64 F):mapped s ->Ybu9 s ->YbuV YbuU s ->Ya s(strlit "go")(n2w 1) ->QcT.YbM s(While Ye3 Yec)YcCU.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:Y4f s s)by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(YbvA YI Ye3 Yec(Y4f s)
(fun st=>occupied_prefix(N.to_nat YcCC)(memory st))YcCL YbvC
YcCM(Ymm Yec YaDy)Yb0X(fun st H=>proj1(proj1 H)) (fun st _=>YcCN st)
(fun a b Sa Sb Lab Env=>YcCS s a b Sa Sb(YcCP a b(proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env)Lab)Env))as Bound.
assert(Step:forall st res u,Y4f s st ->0<clock st ->evaluate(Yec,dec_clock st)=(res,u) ->Yk8 res=true ->
(Y4f s u/\occupied_prefix(N.to_nat YcCC)(memory u)<=occupied_prefix(N.to_nat YcCC)(memory st) /\
(occupied_prefix(N.to_nat YcCC)(memory u)=occupied_prefix(N.to_nat YcCC)(memory st) ->YbvC u=YbvC st)) \/Yam Ye3 u=false).
{ intros st res u[(Map&Link&Slots&Frame)Flag]_ E Repeats.
destruct res as[o|];[destruct o;try discriminate Repeats;exfalso;exact(YbvG _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u))as[Off|Live].
- right;unfold Yam;cbn[Ye3 Yyf eval];unfold inactive,Ya in Off;rewrite Off;reflexivity.
- left;destruct(YbuT st u(proj1 Map)Link E Live)as[Next Clear].
split.
+split;[|destruct(YcC9(dec_clock st)u(or_intror Flag)E)as[Z|One];[contradiction|exact One]].
split;[exact(YQ _ _ _ _ E Map)|split;[exact Next|split;[exact(YbuZ YbuU(dec_clock st)u Slots E)|]]].
intros key Out;rewrite(Ybue _ _ E key Out);exact(Frame key Out).
+split;[exact(YbuO _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a))as[Eq|Diff];[exact Eq|].
pose proof(YcCD(dec_clock st)u a Map Link E Live Diff)as Inside.
pose proof(YbuP(N.to_nat YcCC) (memory st) (memory u)Clear(N.to_nat(w2n a))
(YbuR _ _ Inside)ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(Ybv4(dec_clock st)u(proj1 Map)E)as[Stop|Unchanged];[contradiction|].
unfold YbvC;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold YcCU,YcCT.
change(YI(While Ye3 Yec))with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap(N.to_nat YcCC)(memory s))as Cap;rewrite N2Nat.id in Cap;exact Cap.
Qed.
End QaK7.
Module QaK8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qlf Qh1 QlV Qa6L Qa6Q Qdf QU QcT Qa0Y QPk QQ QJ Qat.
Open Scope N_scope.
Import QhW QaG QaL Qa0 Qa6H Qa6G Qay QaO QfT.
Import asm.
Import Qa6K QaFm.
Local Opaque evaluate.
Import QaFn QaFo Qql Qah QTA QaC QlR QaFp QaFq QDV Q5q QaFr QaFs QaFv QaFu QaFx QaFw QaFz QaFy QaFt QaG2 Qac Qjb Qd1 Qlb QaE Qa1.
Import FunctionalExtensionality.
Import QaG3 Qa6S QaK3 QaK7 QaG4 Qa7w Qa7x QG.
Definition YcCW:=declaration_work Yb1f(1+YcCU+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque YcCU.
Theorem YcCX {F} (s:state 64 F)node level:mapped s ->Ya s(strlit "node")node ->Ya s(strlit "level")level ->QcT.YbM s(Yi guestFn__mpt_insert_node)YcCW.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply YWn.
cbn[Yb1f Yb1e Yb1d after_declarations];intros x[= <-]y[= <-]z[= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:YbuV YbuU entry).
{ intros key K;cbn[YbuU List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:Ybu9 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(YaIW(While Ye3 Yec)_ entry t r k _ _ E NT W).
apply(YcCV entry M Link Scalars);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import QbR.
Lemma YcCY {F} (s:state 64 F)iterations:1<=iterations ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QcT.YbM s(While Ye3 Yec) (4+(4+Ymm Yec YaDy)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=Ymm Yec YaDy).
assert(B:k<=YI(While Ye3 Yec)+(YI(While Ye3 Yec)+price)*1).
{ eapply(Ynt YI Ye3 Yec(fun st j=>st=s/\j=1)price);
[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos B Ok;split;[intros h H;exact(Yb0X(dec_clock s)_ _ _ M B Ok H)|].
destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbvG _ _ B)|exact(Bad(YcC6(dec_clock s)u B))]. }
change(YI(While Ye3 Yec))with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent YcCU.
Lemma YcCZ {F} (s:state 64 F)level:mapped s ->Ya s(strlit "level")level ->QcT.YbM s(Yi guestFn__mpt_insert_node)YcCW.
Proof.
intros M L;destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[n N]|Bad].
- exact(YcCX s n level M N L).
- rewrite insertion_prologue_checked;apply YWn.
cbn[Yb1f Yb1e Yb1d after_declarations];intros x[= <-]y[= <-]z[= <-].
intros r t k E NT W;eapply YaIW;[|exact E|exact NT|exact W].
apply(YcCY _ YcCT);[unfold YcCT;lia|exact M|];intros(n&N);apply Bad;exists n.
unfold Ya in*;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem YcCa {F} (start:state 64 F):code start=Yh ->Yb2 QG.entry_call start(Yi guestFn__mpt_insert_node)YcCW.
Proof.
intros C s r t k Site M;destruct(YbGV start s C Site)as(n&K&Zero&Bound).
exact(YcCZ s(n2w 0)M Zero r t k).
Qed.
End QaK8.
Module Qm6.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab QaK2 QaK8.
Definition YcCb:=fold_left YPk Yb0V(Yb0Q|+ (strlit "_mpt_insert_node",YcCW) |+ (strlit "_mpt_delete_node_body",YcC2)).
Definition YcCc:=Eval vm_compute in match YaW YcCb(strlit "mpt_set")with Some n=>n|None=>0 end.
Lemma YcCd:YaW YcCb(strlit "mpt_set")=Some YcCc.
Proof. vm_compute;reflexivity. Qed.
End Qm6.
Module Qna.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx QaF7 QFN QaF8 Qtu QTO Qam QFA QiD QcB QlV Qa6R QqL QfK Qpn Qa4v.
Import HostMemory.
Import FrameIterationWork.
Import QaF9 QaFA QuD Qa7Q Qia Qyt QaFF QcU QFc QrV Qpu Qa5f QFb QFv QFW QAb Qju QBO QqB QaFR QaFS QFT QAO Qr5 Qa6Q QaFl QaG5 Qa7o QaJI QaDg QII Q0v QF6 QEj QF7 QF8 QaJP QmW Q0q Qaj QFO Qjj Qjd Qat QU Qaa Qjb QzU QBz Qbf QbR Qa4y Qav Qo4 QaJa QaJY QaJU Qjl QY Qa1 QQc QQA QgQ QaJQ QaJe QMZ QaAy Qak Qaw QaJZ.
Import words.
Import QaJs Qbc QaE Qat QaJt QoP QPk Qba Qy6 Qjc QaJu Qby Qeh QP1 QBh QBl QaFg QAO Qbl QbV Q83 Qa8 QqB QaJv.
Import Parameters.
Import Qyu QnN QaJz QaJw QaJx Qa81 Qa7z Qa82 QaJy Qa7y Qqg Q0q Qnf Qaf QzU QaK0 QaK1 QaK2 Qm6.
Definition YcCe:=Ybrp YcCc Y81 YasG.
Definition YcCf:=Eval vm_compute in match YcCe with Some n=>n|None=>0 end.
Lemma YcCg:YcCe=Some YcCf.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbqR Ybsd YcAT Ybse Ybrp Y6J YbqU Ybsb.
End Qna.
Module QaK9.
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
Import Qpw Qpj QdA QLf Qcs QLb QG Qy4 QpR QkV.
Definition YcCh a f args names:=if bool_decide(f=Yb2Z a)then(match a with ScratchMark=>YbLW args|FrameMark=>false end) ||match args with[e]=>Yb2c a e names|_=>false end else true.
Fixpoint record_sources a names(p:prog 64):bool:=match p with|Seq l r=>record_sources a names l&&record_sources a(Yb2h l names)r|If _ l r=>record_sources a names l&&record_sources a names r|While _ b=>record_sources a(Yb2h b names)b|Dec k _ e b=>record_sources a(Yb2e a k e names)b|DecCall k _ f args b=>YcCh a f args names&&record_sources a(erase_mark k names)b|panLang.Call(Some(_,Some(_, (k,b))))f args=>YcCh a f args names&&record_sources a(erase_mark k names)b|panLang.Call _ f args=>YcCh a f args names|_=>true end.
Definition YcCi a(d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a[] (fst(snd(snd d))).
Example checked_record_sources a:forallb(YcCi a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YcCj {F} a(s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->record_sources a[]b=true.
Proof.
intros C(vs&V&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof(checked_record_sources a)as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yh evaluate.
Section Records.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Let origin v:=exists p s e,reached root start p s/\Yb2n p e/\Yb2b a e=true/\eval s e=Some v.
End Records.
End QaK9.
Module QaKA.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Local Opaque guestAst Yh evaluate.
Import QaK9 Qkr Qxw Qmn QpR QLb Qax QaJz.
Import alignment.
Definition YcCk(sp w:word 64):bool:=
(scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).
Lemma YcCl sp w:YcCk sp w=true<->YW8 sp w.
Proof. unfold YcCk,YW8;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change(2^3)with 8;tauto. Qed.
End QaKA.
Module QaKB.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qao QxU.
Lemma YcCm p f args:complete_pairs p=true ->YN p f args ->Ybeu f args=true.
Proof.
destruct p;cbn[YN];try contradiction;intros Checked[<- <-].
- destruct o as[[dest handler]|];[destruct handler as[[name[key tail]]|]|];cbn[complete_pairs]in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn[complete_pairs]in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.
Lemma YcCn args:Ybeu(strlit "scratch_release")args=true ->args=[Var Local(strlit "mark")].
Proof.
change((match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true ->args=[Var Local(strlit "mark")]).
destruct args as[|e[|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.
Lemma YcCo args:Ybeu(strlit "frame_mem_release")args=false.
Proof. reflexivity. Qed.
End QaKB.
Module Qc8.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Local Opaque guestAst Yh evaluate.
Import QaK9 Qkr Qxw Qmn QpR QLb Qax QaJz Qaf.
Import alignment.
Import QaKA Qa6r Qjc.
Import extra.
Import Qai Qcw QaKB QbE.
Definition YcCp {F} tag(s:state 64 F) :=match YcBw s(Yb5O tag),YcBw s(Yb5P tag)with|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) &&YcCk scratch frame|_,_=>true
end.
Lemma YcCq {F} tag(s:state 64 F)scratch frame:eval s(Yb5O tag)=Some(ValWord scratch) ->eval s(Yb5P tag)=Some(ValWord frame) ->YcCp tag s=true ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YW8 scratch frame.
Proof.
intros S Fm;unfold YcCp;rewrite(YcBx _ _ _ S),(YcBx _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,YcCl.
change(2^3)with 8;tauto.
Qed.
Definition YcCr {F} (start:state 64 F):=forall tag s,reached QG.entry_call start(Ybex tag)s ->YD QG.entry_call start(clock s+1) ->YC QG.entry_call start(clock s+1) ->YcCp tag s=true.
Lemma YcCs {F} root(start:state 64 F)lo hi:lo<=hi ->YD root start lo ->YC root start lo ->YD root start hi/\ YC root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.
Lemma YcCt {F} (start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YcCr start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YD QG.entry_call start lower/\YC QG.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+intros ->;refine(Yvw start M B p s args b ls sh w Site _(N.le_0_l _)Enter W);destruct p;exact Here.
+pose proof(YcCm _ _ _ Check Here)as Form.
split.
*intros ->;rewrite YcCo in Form;discriminate.
*intros ->;apply YcCn in Form;subst args.
apply(YbLo QG.entry_call start s p b ls sh w hp fp sp(proj1 M)eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(Ymp start st(DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1)M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(YcCs QG.entry_call start(lower+1) (clock s+1)ltac:(lia)Prior Pairs)as[P R].
exact(YcCq tag s scratch frame S Fm(Checked tag s At P R)).
Qed.
Theorem YgD {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YcCr start ->YD QG.entry_call start 0/\YC QG.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->YD QG.entry_call start lower/\ YC QG.entry_call start lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- split.
+intros p s f args b ls sh _ At _ _ Low;pose proof(YaE _ _ _ _ At);lia.
+intros tag s scratch frame At Low;pose proof(YaE _ _ _ _ At);lia.
- destruct(IH(fuel-1)ltac:(lia) (lower+1)ltac:(lia))as[Prior Pairs].
exact(YcCt start lower M B Sites Prior Pairs). }
apply(R(clock start+1)0);lia.
Qed.
End Qc8.
Module Q0h.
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
Import QaM Qbt.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).
Theorem YcCu(x:prog 64*state 64 F) :forall t,evaluate x=(target,t) ->exists label e u,reached(fst x)(snd x)(Raise label e)u/\ label=tag/\eval u e=Some err.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);intros t Run;cbn[fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->exists label e v,reached p s(Raise label e)v/\label=tag/\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(YMs _ _ _ _ Edge)z Body)as(label&e&v&R&T&E).
exists label,e,v;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|auto]. }
clear IH;destruct p.
all:try solve[rewrite evaluate_eqn in Run;discriminate Run].
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[case_evals Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end;discriminate Run].
- destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:Shape;[|discriminate Run].
destruct(evaluate(p,set_locals(locals s|+ (m,v))s))as[r u]eqn:Body.
injection Run as ->_.
eapply(Descend p(set_var m v s));[apply dec_run;[exact V|now apply bool_decide_spec in Shape]|exact Body].
- destruct(OPT_MMAP _ _)as[vs|];[|discriminate Run].
destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| | ]|],(eval s e0);try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- destruct(eval s e)as[[[w]| | ]|],(eval s e0)as[[[x]| | ]|];try discriminate Run.
destruct(mem_store_32 _ _ _ _ _);discriminate Run.
- destruct(eval s e)as[[[w]| | ]|],(eval s e0)as[[[x]| | ]|];try discriminate Run.
destruct(mem_store_byte _ _ _ _ _);discriminate Run.
- destruct(evaluate(p1,s))as[[r|]u]eqn:First.
+injection Run as ->_;eapply Descend;[apply seq_left_run|exact First].
+eapply Descend;[exact(seq_right_run _ _ _ _ First)|exact Run].
- destruct(eval s e)as[[[w]| | ]|]eqn:Cond;try discriminate Run.
pose proof(branch_run e p1 p2 s w Cond)as Edge.
destruct(negb _);[eapply Descend;[exact Edge|exact Run]|eapply Descend;[exact Edge|exact Run]].
- destruct(eval s e)as[[[w]| | ]|]eqn:Cond;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|discriminate Run].
assert(Nonzero:w<>n2w 0)by(intro Z;subst;discriminate On).
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|apply N.eqb_neq in Clock].
rewrite ?fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body;[destruct r|];try discriminate Run.
+eapply(Descend(While e p)u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
+apply(Descend p(dec_clock s)u).
*exact(while_body_run e p s w Cond Nonzero Clock).
*assert(Result:target=Some(Exception m v))by exact(eq_sym(f_equal fst Run)).
rewrite Result;exact Body.
+eapply(Descend(While e p)u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
- destruct o as[[dst handler]|].
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
all:destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
all:destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
all:rewrite ?fix_clock_evaluate in Run.
all:assert(Entry:entry_call s m l b ls rt)by(exists vs;auto).
all:destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]u]eqn:Body;[destruct r|];try discriminate Run.
all:try solve[destruct(negb _)in Run;[discriminate Run|destruct dst as[[kind key]|];try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run]].
all:try solve[destruct(negb _)in Run;discriminate Run].
+destruct handler as[[catch[key h]]|].
*destruct(bool_decide _)eqn:Tag in Run.
-- apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP(eshapes s)catch)as[shape|]eqn:Sh;[|discriminate Run].
destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[Shape Valid];apply bool_decide_spec in Shape.
eapply Descend;[eapply handler_run;eassumption|exact Run].
-- eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
*eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
+eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock];rewrite ?fix_clock_evaluate in Run.
assert(Entry:entry_call s m0 l b ls rt)by(exists vs;auto).
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]u]eqn:Body;[destruct r|];try discriminate Run.
+destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,set_var m v(set_locals(locals s)u)))as[r last]eqn:Tail.
injection Run as ->_.
eapply Descend;[eapply continuation_run;eassumption|exact Tail].
+eapply Descend;[eapply bound_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run))as R;cbn[fst]in R;rewrite R;exact Body].
- case_evals Run;repeat match type of Run with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- destruct(FLOOKUP _ _)as[shape|];[|discriminate Run].
destruct(eval s e)as[v|]eqn:V;[|discriminate Run].
destruct(_&&_)%bool;[|discriminate Run].
injection Run as -> ->_;exists tag,e,s;repeat split;apply reached_root||exact V.
- case_evals Run;destruct(lookup_kvar _ _ _)as[[[previous]| | ]|];try discriminate Run.
unfold sh_mem_load in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- case_evals Run;unfold sh_mem_store in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
Qed.
End Origin.
End Q0h.
Module QaKC.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QJ QbC Qdj Qfe QaK Qmn QbE QaT Qcl.
Import panSem panProps.
Import QaEz QG Qaf QCb QaN QU.
Local Opaque root_open YP9 after_open_site preparation evaluate Yh.
Import words.
Import finite_map.
Import asm.
Import Qam.
Definition YcCv:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:Ybpi=If YcCv Ybph panLang.Skip.
Proof. reflexivity. Qed.
Lemma YcCw {F} (s t:state 64 F):child_run Ybpi s Ybph t ->s=t/\ Ya s(strlit "perr")(n2w 1).
Proof.
rewrite child_revert_shape;intro Step;inversion Step;subst.
destruct(negb(bool_decide(w=n2w 0)))eqn:On in H4;[|discriminate H4].
split;[reflexivity|].
change((match FLOOKUP(locals t)(strlit "perr")with|Some(Val(Word a))=>Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0))
|_=>None end)=Some(ValWord w))in H5.
destruct(FLOOKUP(locals t)(strlit "perr"))as[[[a]| | ]|]eqn:A;try discriminate H5.
destruct(bool_decide(a=n2w 1))eqn:Same.
- apply bool_decide_spec in Same;subst a;exact A.
- injection H5 as<-;discriminate On.
Qed.
Theorem YcCx {F} (start s:state 64 F):code start=Yh ->reached QG.entry_call start(Ybex child_pair)s ->exists en failed,reached QG.entry_call start YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as(A&B&D&E&_).
destruct(Yko _ _ _ _ _ A C Path eq_refl)as(u1&P1&X1).
destruct(Yko _ _ _ _ _ B C P1 eq_refl)as(u2&P2&X2).
destruct(Yko _ _ _ _ _ D C P2 eq_refl)as(u3&P3&X3).
destruct(Yko _ _ _ _ _ E C P3 eq_refl)as(u4&P4&X4).
destruct(YcCw _ _ X2)as[_ Value].
assert(Local:locals u2=locals u3).
{ unfold Ybpi,Yj6 in X3;inversion X3;subst;reflexivity. }
unfold Ya in Value;rewrite Local in Value.
assert(Decl:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
unfold YJs in X4;inversion X4;subst.
- match goal with Entry:QJ.entry_call u4 _ _ _ _ _|- _=>destruct Entry as(vs&Args&Look&_)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ P4)Decl Look)as Eq;discriminate Eq.
- cbn[set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:QJ.entry_call u4 _ _ _ _ _|- _=>pose proof Entry as(vs&Args&Look&Time)end.
pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ P4)Decl Look)as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End QaKC.
Module QaKD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qaf QJ Qax Qdj QjO Q0h QaKC QbE Qmn QG.
Theorem YcCy {F} (s t:state 64 F) :code s=Yh ->evaluate(YaY,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(YcCu(strlit "EvmErr") (ValWord(n2w 1)) (YaY,s)t Run)as(label&e&u&At& -> &Value).
pose proof(YaU YbQi YbQl closed_preparation_members
YaY s(Raise(strlit "EvmErr")e)u C preparation_revert_source_check At)as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false)in Excluded.
destruct e;try discriminate Excluded.
cbn[eval]in Value;injection Value as ->;discriminate Excluded.
Qed.
Theorem YcCz {F} (start s:state 64 F) :code start=Yh ->~reached QG.entry_call start(Ybex child_pair)s.
Proof.
intros C Path;destruct(YcCx start s C Path)as(en&failed&At&Run).
exact(YcCy en failed(YP _ _ C _ _ At)Run).
Qed.
End QaKD.
Module Qch.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx QaF7 QFN QaF8 Qtu QTO Qam QFA QiD QcB QlV Qa6R QqL QfK Qpn Qa4v.
Import HostMemory.
Import FrameIterationWork.
Import QaF9 QaFA QuD Qa7Q Qia Qyt QaFF QcU QFc QrV Qpu Qa5f QFb QFv QFW QAb Qju QBO QqB QaFR QaFS QFT QAO Qr5 Qa6Q QaFl QaG5 Qa7o QaJI QaDg QII Q0v QF6 QEj QF7 QF8 QaJP QmW Q0q Qaj QFO Qjj Qjd Qat QU Qaa Qjb QzU QBz Qbf QbR Qa4y Qav Qo4 QaJa QaJY QaJU Qjl QY Qa1 QQc QQA QgQ QaJQ QaJe QMZ QaAy Qak Qaw QaJZ.
Import words.
Import QaJs Qbc QaE Qat QaJt QoP QPk Qba Qy6 Qjc QaJu Qby Qeh QP1 QBh QBl QaFg QAO Qbl QbV Q83 Qa8 QqB QaJv.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx QaF7 QFN QaF8 Qtu QTO Qam QFA QiD QcB QlV Qa6R QqL QfK Qpn Qa4v.
Import HostMemory.
Import FrameIterationWork.
Import QaF9 QaFA QuD Qa7Q Qia Qyt QaFF QcU QFc QrV Qpu Qa5f QFb QFv QFW QAb Qju QBO QqB QaFR QaFS QFT QAO Qr5 Qa6Q QaFl QaG5 Qa7o QaJI QaDg QII Q0v QF6 QEj QF7 QF8 QaJP QmW Q0q Qaj QFO Qjj Qjd Qat QU Qaa Qjb QzU QBz Qbf QbR Qa4y Qav Qo4 QaJa QaJY QaJU Qjl QY Qa1 QQc QQA QgQ QaJQ QaJe QMZ QaAy Qak Qaw QaJZ.
Import words.
Import QaJs Qbc QaE Qat QaJt QoP QPk Qba Qy6 Qjc QaJu Qby Qeh QP1 QBh QBl QaFg QAO Qbl QbV Q83 Qa8 QqB QaJv.
Import Parameters.
Import Qyu QnN QaJz QaJw QaJx Qa81 Qa7z Qa82 QaJy Qa7y Qqg Q0q Qnf Qaf QzU QaK0 QaK1 QaK2 Qm6 Qna Qy6 Qxe Qkp Qcw QaKD Qc8 Qai QbE Qmn.
Definition YgJ {F} (start:state 64 F):=forall tag s,tag<>child_pair ->reached QG.entry_call start(Ybex tag)s ->YD QG.entry_call start(clock s+1) ->YC QG.entry_call start(clock s+1) ->YcCp tag s=true.
Lemma YgE {F} (start:state 64 F):panSem.code start=Yh ->YgJ start ->YcCr start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate)At Prior Saved).
- exact(Live Yb5N s ltac:(discriminate)At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate)At Prior Saved).
- exfalso;exact(YcCz start s C At).
Qed.
End Qch.
Module QaKE.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Definition YcD0(q:word 64) (limit:N) :heap_assertion.
Proof.
refine {|cells:=fun a=>a=(q+n2w 8)%w \/a=(q+n2w 16)%w \/a=(q+n2w 32)%w;holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node/\
((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/
(m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit/\
exists slot,m(q+n2w 32)%w=panSem.Word slot/\ w2n slot<16)) |}.
intros m m' Same(node&Value&Shape);exists node.
rewrite(Same _(or_introl eq_refl)),(Same _(or_intror(or_introl eq_refl))),
(Same _(or_intror(or_intror eq_refl)));auto.
Defined.
Local Lemma YcD1 {F}(s:state 64 F)q tag w:Ya s YbL q ->memory s(q+n2w 16)%w=panSem.Word tag ->eval s Yb9V=Some(ValWord w) ->w=(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold Yb9V in G.
set(e:=panLang.Load One(increment YbL(n2w 16)))in G.
cbn[eval]in G;fold e in G.
destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YQN _ _ _ _ _ T Cell R)in G.
cbn[word_cmp ValWord]in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.
Local Lemma YcD2 {F}(s:state 64 F)q node slot a:Ya s YbL q ->Ya s(strlit "fnode")node ->memory s(q+n2w 32)%w=panSem.Word slot ->eval s Yb9O=Some(ValWord a) ->a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold Yb9O in A;cbn[eval extra.OPT_MMAP]in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot)as[v|]eqn:R;[|discriminate].
rewrite(YQN _ _ _ _ _ T Cell R)in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a))in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.
Theorem YcD3 {F}(s:state 64 F)q node res fp limit:Ya s YbL q ->Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->memory s(q+n2w 8)%w=panSem.Word node ->holds(YcD0 q limit)(memory s) ->limit<=w2n fp ->Ybi9 s fp.
Proof.
intros T Nn R Cell(nd&Stored&Cases)Bound;rewrite Cell in Stored;injection Stored as<-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp)as Fit.
destruct Cases as[(Tag&Room)|(Tag&Room&slot&S&Small)];rewrite(YcD1 _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite Yq by lia;lia.
- change(forall a,eval s Yb9O=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(YcD2 _ _ _ _ _ T Nn S A),Yq by lia;lia.
Qed.
End QaKE.
Module Qub.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE Qa5 QGr.
Definition YcD4 {F}(s:state 64 F) (extension:bool)limit:=exists node,Ya s(strlit "node")node/\
if extension then w2n node+56<=limit/\ exists seg len,Ya s(strlit "seg")seg/\ Ya s(strlit "sl")len
else w2n node+176<=limit/\ exists idx,Ya s(strlit "idx")idx/\ w2n idx<16.
Lemma YcD5 {F} ext(s t:state 64 F)q parent limit:Ya s(Y8l ext)q ->Ya s YbL parent ->YcD4 s ext limit ->evaluate(Yb8M(Y8l ext),s)=(None,t) ->holds(YcD0 q limit)(memory t).
Proof.
intros Q T(node&Nn&Inputs)E;exists node.
destruct ext.
- destruct Inputs as(Room&seg&len&S&L).
destruct(Yb8V _ _ _ _ _ _ _ Q T Nn S L E)as(_&_&_&Mem).
split;[|left;split;[|exact Room]];rewrite Mem,YUa;try reflexivity;repeat constructor.
- destruct Inputs as(Room&idx&Iw&Cap).
destruct(Yb8W _ _ _ _ _ _ Q T Nn Iw E)as(_&_&_&Mem).
split;[|right;split;[|split;[exact Room|exists idx;split;[|exact Cap]]]];rewrite Mem,YUa;try reflexivity;repeat constructor.
Qed.
End Qub.
Module QL3.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE Qa5 QGr Qub Qiy.
Definition YcD6 m limit fs:=List.Forall(fun q:word 64=>w2n q+40<=dimword 64/\ holds(YcD0 q limit)m)fs.
Lemma YcD7 m m' limit fs low:deletion_stack m low fs ->YcD6 m limit fs ->
(forall a,low<=w2n a ->m' a=m a) ->YcD6 m' limit fs.
Proof.
revert low;induction fs as[|q fs IH];intros low Chain Layout High;[constructor|].
destruct Chain as(Bound&Nz&Parent&Tail).
inversion Layout as[|? ? [Fit View]Views];subst;constructor.
- split;[exact Fit|].
eapply(Y3k _(fun a=>w2n a<low)m m');[| |exact View].
+intros a Outside;apply High;lia.
+intros a Read;change(a=(q+n2w 8)%w \/a=(q+n2w 16)%w \/a=(q+n2w 32)%w)in Read.
destruct Read as[Eq|[Eq|Eq]];subst a;rewrite Yq by lia;lia.
- apply(IH _ Tail Views);intros;apply High;lia.
Qed.
Lemma YcD8 {F} ext(s t:state 64 F)sp fp fs limit:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbL(YEy fs) ->deletion_stack(memory s)(w2n sp)fs ->YcD6(memory s)limit fs ->YcD4 s ext limit ->evaluate(Ys3 ext,s)=(None,t) ->exists q,Ya t YbL q/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q/\ w2n q+40<=w2n sp/\ deletion_stack(memory t)(w2n q)(q::fs) /\
YcD6(memory t)limit(q::fs).
Proof.
intros C Sp Fp Range Top Stack Layout Inputs E.
assert(Fields:push_locals s ext).
{ destruct Inputs as(node&Nn&All);split;[now exists node|].
destruct ext;[exact(proj2 All)|destruct All as(_&idx&Id&_);now exists idx]. }
destruct(Yb8a ext s t sp fp fs C Sp Fp Range Top Stack Fields E)as(q&T&G&Above&Room&Chain&High).
exists q;split;[exact T|split;[exact G|split;[exact Above|split;[exact Room|split;[exact Chain|]]]]].
constructor;[split;[pose proof(w2n_lt sp);lia|]|exact(YcD7 _ _ _ _ _ Stack Layout High)].
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&Args&L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YzS in L;injection Args as<-.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Ge&Fit& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(ptr:=Yqi(n2w 40)sp)in*.
assert(Q:Ya entry(Y8l ext)ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Y8l ext<>key ->Ya s key w ->Ya entry key w)by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(Par:Ya entry YbL(YEy fs))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Fresh:YcD4 entry ext limit).
{ destruct Inputs as(node&Nn&All);exists node;split;[apply Other;[destruct ext;discriminate|exact Nn]|].
destruct ext;[destruct All as(B&seg&len&S&Ls);split;[exact B|exists seg,len;split]|destruct All as(B&idx&Id&Cap);split;[exact B|exists idx;split;[|exact Cap]]];
(apply Other;[discriminate|assumption]). }
pose proof(YcD5 ext entry u ptr _ limit Q Par Fresh Fill)as View.
assert(New:Ya u YbL ptr).
{ destruct(Yb8Z ext entry u ptr _ Q Par)as(ws& (_&New&_) &_).
- destruct Fresh as(node&Nn&All);split;[now exists node|];destruct ext;[exact(proj2 All)|destruct All as(_&idx&Id&_);now exists idx].
- exact Fill.
- exact New. }
assert(T':Ya(YcQ s u(Y8l ext))YbL ptr)by(apply YcI;[destruct ext;discriminate|exact New]).
unfold Ya in T,T';rewrite T' in T;injection T as<-;exact View.
Qed.
End QL3.
Module QMw.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE QbB.
Lemma YcD9 {F} (s t:state 64 F)f args params body:FLOOKUP(code s)(strlit f)=Some(params,(body,One)) ->evaluate(Yb9R f args,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros D E;unfold Yb9R in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
unfold lookup_code in E;rewrite D in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(bool_decide(shape_of v=One))eqn:S;[|discriminate].
apply bool_decide_spec in S;destruct(Yfh v S)as(w& ->).
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
exists w;unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcDA {F}(s t:state 64 F):code s=Yh ->evaluate(Yb8I,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros C E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yb9V)as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
destruct(negb _).
- eapply YcD9;[|exact E];rewrite C;vm_compute;reflexivity.
- destruct(Ya3 _ _ _ _ E)as(mid&Store&Call).
eapply YcD9;[|exact Call];rewrite(evaluate_code_invariant _ _ _ _ Store),C;vm_compute;reflexivity.
Qed.
End QMw.
Module QaKF.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE QL3 QMw.
Theorem YcDB {F}(s t:state 64 F)q fs hp fp sp low limit res:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n fp<=low ->limit<=w2n fp ->Ya s YbL q ->Ya s(strlit "res")res ->deletion_stack(memory s)low(q::fs) ->YcD6(memory s)limit(q::fs) ->evaluate(Yp8,s)=(None,t) ->exists next rv,YaK t next fp sp/\Ybz next fp sp/\
Ya t YbL(YEy fs) /\Ya t(strlit "res")rv/\
deletion_stack(memory t)(w2n q+40)fs/\YcD6(memory t)limit fs.
Proof.
intros M P O Low Ceiling T R Chain Layout Run.
inversion Layout as[|? ? [Fit(node&Cell&Contents)]Remaining];subst.
rewrite Yb8L in Run;destruct(YdV _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
pose proof(YQN s q 8 node v T Cell Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Env:Ya entry YbL q/\Ya entry(strlit "fnode")node/\Ya entry(strlit "res")res).
{ unfold entry,Ya,YbL in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Env as(Te&Nd&Re).
assert(Slots:Ybi9 entry fp).
{ eapply(YcD3 entry q node res fp limit Te Nd Re Cell);[now exists node|exact Ceiling]. }
destruct(Ya3 _ _ _ _ Body)as(mid&Finish&Pop).
destruct(YbiA entry mid hp fp sp M P O Slots Finish)as(next&Rise&Ptr&Ord&High).
assert(Tm:Ya mid YbL q).
{ unfold Ya;rewrite(Ybi YbL Yb8I eq_refl _ _ _ Finish I);exact Te. }
assert(Links:deletion_stack(memory mid)low(q::fs)).
{ apply(Yb8X(memory s)_ _ _ Chain);intros a H;apply High;lia. }
destruct(Yb8b mid u low q fs Tm Links Pop)as(Next&Tail).
destruct(YcDA entry mid(proj1 M)Finish)as(rv&Result).
destruct(YcY _ _ _ _ Pop)as(x&ReadPop& ->).
exists next,rv;split;[exact Ptr|split;[exact Ord|split;[apply YcI;[discriminate|exact Next]|]]].
split.
- apply YcI;[discriminate|];unfold Ya,YbL;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Result.
- split;[exact Tail|].
destruct Chain as(Bound&Nz&Parent&Rest).
apply(YcD7(memory s) (memory mid)limit fs(w2n q+40)Rest Remaining).
intros a H;apply High;lia.
Qed.
End QaKF.
Module QMb.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE QaKF QL3 QaDf QaE QcT Qat.
Definition YcDC {F}(s:state 64 F)fs limit:=exists hp fp sp low res,YaK s hp fp sp/\Ybz hp fp sp/\
w2n fp<=low/\limit<=w2n fp/\Ya s YbL(YEy fs) /\Ya s(strlit "res")res/\
deletion_stack(memory s)low fs/\YcD6(memory s)limit fs.
Theorem YcDD {F}(s t:state 64 F)fs limit r k:mapped s ->YcDC s fs limit ->evaluate(While YiT Yp8,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While YiT Yp8)s=Some k ->k<=4+(4+Ymm Yp8 YaE0)*YcC0.
Proof.
intros M Start E NT W.
assert(Cap:possible_pops fs<=YcC0).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(YbiG _ _ _ Stack)as Count.
change(possible_pops fs<=1+(heapEnd+39-YcBy)/40).
destruct O as(_&_&B&_).
assert(YcBy<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(heapEnd+39-low)/40<=(heapEnd+39-YcBy)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>mapped st/\exists frames,YcDC st frames limit/\n=possible_pops frames).
set(price:=Ymm Yp8 YaE0).
assert(B:k<=YI(While YiT Yp8)+(YI(While YiT Yp8)+price)*possible_pops fs).
{ eapply(Ynt YI YiT Yp8 inv price);
[|exact(conj M(ex_intro _ fs(conj Start eq_refl)))|exact E|exact NT|exact W].
intros st n v out u(Ms&frames&Ready& ->)G Nz Clock Run Good.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold YiT,Yyf in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- split;[intros h H;exact(Yb0Z(dec_clock st)out u h Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(Yb1F Yp8 eq_refl F _ _ Run)].
pose proof(YbiB(dec_clock st)u Ms Run)as Dom.
change(Ya st YbL q)in Top;change(YML st "top"<heapEnd)in Dom;unfold YML in Dom;fold YbL in Dom;rewrite(Ywj w2n _ _ _ Top)in Dom.
destruct(YcDB(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
exists(possible_pops tail);split;[cbn[possible_pops];apply N.ltb_lt in Dom;rewrite Dom;lia|].
split;[exact(YQ _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YI(While YiT Yp8))with 4 in B;unfold price in B;nia.
Qed.
End QMb.
Module QF2.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qg5 QeY QaL QaE QiP QaDf QaDe Qlt QaDd QaJG QaJE QhI QDv QcT QcS QaJI QaK1 Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 Qa7o QaJH QaDg QII Qab Qa1 QMb QaK2 Qm6 QaK8.
Definition YcDE {F} root(start:state 64 F):=forall s mid,reached root start(Yi guestFn__mpt_delete_node_body)s ->mapped s ->evaluate(While Ye3 Yi8,delete_start s)=(None,mid) ->Yam YiT mid=true ->exists fs,YcDC mid fs scratchStart.
Theorem YcDF {F}root(start:state 64 F):YcDE root start ->Yb2 root start(Yi guestFn__mpt_delete_node_body)YcC2.
Proof.
intros Descent s r t k At M.
assert(B:YbM s(Yi guestFn__mpt_delete_node_body) (2+(2+(2+(1+(Yc9t+(1+(YcC1+2)))))))).
{ do 3(apply YaPc;intros ? [= <-]_).
change(YbM(delete_start s) (Seq(While Ye3 Yi8)
(Seq(While YiT Yp8)(panLang.Return(named "res")))) (1+(Yc9t+(1+(YcC1+2))))).
apply Yzq.
- intros o u h;exact(Yc9s(delete_start s)o u h M).
- intros mid Down.
apply Yzq.
+intros o u h;destruct(Yam YiT mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(YcDD mid u fs scratchStart o h(YQ _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite Ya7 in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
unfold YcC1;apply N.le_add_r.
+intros u _ o z h _ _ W;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Theorem YcDG {F}(s:state 64 F):mapped s ->YcDE QG.entry_call s ->Yb2 QG.entry_call s(Yi guestFn_mpt_set)YcCc.
Proof.
intros M Slots;pose proof(proj1 M)as C;set(root:=QG.entry_call).
pose proof(Y8p root s _ _ _ _ _ _(Yb0W root s)Yb1Y(YcCa s C))as Ins.
pose proof(Y8p root s _ _ _ _ _ _ Ins Yb1Z(YcDF root s Slots))as Both.
pose proof(YoE YPk(fun m=>YiD root s(YaW m)) (YarT root s)Yb0V _ Both)as Env.
exact(Env _ _ _ _ _ Yb1b YcCd).
Qed.
End QF2.
Module QaKG.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E.
Lemma YcDH {F} (s t:state 64 F)killed p size off:code s=Yh ->Ya s(strlit "node")killed ->evaluate(YXX,s)=(None,t) ->w2n killed+32<dimword 64 ->w2n p+size<dimword 64 ->off+8<=size ->
(killed=p \/Ybe8 killed 32 p size) -> (off=0 \/32<=off) ->memory t(p+n2w off)%w=memory s(p+n2w off)%w.
Proof.
intros C Node Run K P O Sep Fld;rewrite(proj2(Ybi5 s t killed C Node Run)).
destruct(decide _)as[Inside|];[|reflexivity]. exfalso;unfold Ybe8 in Sep.
destruct Inside as[Eq|[Eq|[Eq|[]]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;destruct Sep as[->|Apart];lia.
Qed.
Import Qa8E QqC.
End QaKG.
Module QaKH.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m.
Definition YcDI {F} (s:state 64 F) (live:word64->Prop) (node hp st pad:word64):=let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in let ptr:=byte_align value in
sourceBase<=w2n node/\aligned 3 node/\w2n node+176<=w2n hp/\w2n hp<=w2n Yz/\
aligned 3 st/\aligned 3 pad/\after_workspace st pad node/\memory s node=panSem.Word(n2w 3) /\
w2n vlen<=heapEnd/\
((n2w 0<+vlen)%w=true ->memaddrs s ptr/\w2n ptr+8<=w2n hp/\after_workspace st pad ptr/\Ybe8 ptr 8 node 176) /\
(forall i,i<16 ->Ynn(memory s)node i<>n2w 0 ->live(Ynn(memory s)node i)) /\
(forall c,live c ->w2n c+32<=w2n hp/\after_workspace st pad c/\Ybe8 c 32 node 176/\
ordinaryDomain(c+n2w 16)%w/\w2n(theWord(memory s(c+n2w 16)%w))<=heapEnd/\
((n2w 0<+vlen)%w=true ->Ybe8 ptr 8 c 32)) /\
(forall c d,live c ->live d ->c=d \/Ybe8 c 32 d 32).
Theorem YcDJ {F} (s:state 64 F)live node hp st pad:mapped s ->YcDI s live node hp st pad ->YbKD s node hp st pad.
Proof.
intros M(Base&Al&Size&Lim&As&Ap&WS&Tag&VL&Value&Members&Obj&Apart).
apply(Ybe9 s node hp st pad M Base Al Size Lim As Ap WS Tag VL Value).
- intros i I Non;destruct(Obj _(Members i I Non))as(CS&CW&CA&_);auto.
- intros i I Need;pose proof(Members i I(proj1 Need))as Live.
destruct(Obj _ Live)as(_&_&_&Dom&SizeC&ValueC).
split;[exact Dom|split;[exact SizeC|split;[intros j J N;apply Apart;[exact Live|apply Members;assumption]|exact ValueC]]].
Qed.
End QaKH.
Module QaKI.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Definition YcDK:list(word64*field_source):=
[(n2w 0,field_literal(n2w 1));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "vptr"));(n2w 56,field_local(strlit "vlen"))].
Lemma YcDL {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAN guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 1) /\ memory t(base+n2w 48)%w=panSem.Word ptr/\memory t(base+n2w 56)%w=panSem.Word len.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcDK ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKV(strlit "nd")YcDK s t base ret Base V Run)as W.
unfold Ya in*.
split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|split];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcDK YbKT field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Theorem YcDM {F} (s t:state 64 F)hp nib nlen ptr len ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->w2n len<=heapEnd ->
((n2w 0<+len)%w=true ->memaddrs s(byte_align ptr) /\ w2n(byte_align ptr)+8<=w2n hp) ->evaluate(Yi guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YbI9 t(Yab hp(n2w 64))hp.
Proof.
intros Map H Lim Nib Nlen Ptr Len Size Data Run.
assert(Sc:YCu(List.map strlit["nib";"nlen";"vptr";"vlen"])s).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(YaAP s t hp ret(proj1 Map)H Lim Sc Run)as(Ret&End&_);split;[exact Ret|].
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcDL entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
assert(V:forall off f,In(off,f)YcDK ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKW(strlit "nd")YcDK entry u hp ret Nd V Tail)as Valid.
assert(A48:memaddrs entry(hp+n2w 48)%w)by(apply(Valid _(field_local(strlit "vptr")));cbn;tauto).
assert(A56:memaddrs entry(hp+n2w 56)%w)by(apply(Valid _(field_local(strlit "vlen")));cbn;tauto).
pose proof(evaluate_invariants _ _ _ _ Tail)as(EntryDomain&_).
destruct(YbKC u ptr len)as(vf&First).
{ intros Pos;change(memaddrs u=memaddrs s)in Domain;rewrite Domain;exact(proj1(Data Pos)). }
exists ptr,len,vf;cbn[YcQ set_locals];change(memaddrs u=memaddrs s)in Domain;repeat split;try assumption;try(rewrite Domain;assumption).
- change(memaddrs u(hp+n2w 48)%w);now rewrite EntryDomain.
- change(memaddrs u(hp+n2w 56)%w);now rewrite EntryDomain.
- intro Pos;pose proof(proj2(Data Pos));lia.
Qed.
End QaKI.
Module QaKJ.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi QaKI.
Lemma leaf_tail_cache {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAN guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcDK ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKV(strlit "nd")YcDK s t base ret Base V Run)as W.
unfold Ya in*.
match goal with|-memory t ?a=_=>specialize(W a);cbn[YcDK YbKT field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YcDN {F} (s t:state 64 F)hp nib nlen ptr len ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yi guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memaddrs t(hp+n2w 16)%w.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);pose proof(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as Cache.
assert(V:forall off f,In(off,f)YcDK ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKW(strlit "nd")YcDK entry u hp ret Nd V Tail)as Valid.
assert(D16:memaddrs entry(hp+n2w 16)%w)by(apply(Valid _(field_literal(n2w 0)));cbn;tauto).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as D;split;[exact Cache|change(memaddrs u(hp+n2w 16)%w);now rewrite D].
Qed.
End QaKJ.
Module QaKK.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Definition YcDO br key:exp 64:=Op Add[Var Local br;panLang.Const(n2w 32);Panop Mul[LoadByte(Var Local key);panLang.Const(n2w 8)]].
Lemma YcDP {F} (s:state 64 F)br key node(src:word64)i:Ya s br node ->Ya s key src ->eval s(LoadByte(panLang.Const src))=Some(ValWord(n2w i)) ->eval s(YcDO br key)=Some(ValWord(slot_address node i)).
Proof.
intros B K Byte;assert(R:eval s(LoadByte(Var Local key))=Some(ValWord(n2w i)))by(cbn[eval]in Byte|-*;rewrite K;exact Byte).
unfold YcDO;cbn[eval extra.OPT_MMAP]in R|-*;rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YcDQ {F} (s t:state 64 F) (k:word64):memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align k)=memory s(byte_align k) ->eval t(LoadByte(panLang.Const k))=eval s(LoadByte(panLang.Const k)).
Proof. intros D BE W;cbn[eval ValWord];unfold mem_load_byte;rewrite D,BE,W;reflexivity. Qed.
End QaKK.
Module QaKL.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn.
Definition YcDR k l v vl:list(exp 64):=[Op Add[Var Local k;panLang.Const(n2w 1)];Op Sub[Var Local l;panLang.Const(n2w 1)];Var Local v;Var Local vl].
Definition YcDS lf k l v vl:=DecCall lf One(strlit "node_new_leaf")(YcDR k l v vl)
(panLang.Store(YcDO(strlit "br")k)(Var Local lf)).
End QaKL.
Module QaKM.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Definition YcDT key ptr len:prog 64:=Seq(panLang.Store(increment key(n2w 160))(Var Local ptr))(panLang.Store(increment key(n2w 168))(Var Local len)).
End QaKM.
Module QaKN.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs.
Definition Y8M lf k l v vl:=If(Cmp Equal(Var Local l)(panLang.Const(n2w 0)))
(YcDT(strlit "br")v vl)(YcDS lf k l v vl).
Definition fresh_split_pool {F} (s:state 64 F)node hp:=exists live,YcDI s live node hp Yc9 Yc8/\forall c,live c ->w2n node+176<=w2n c.
End QaKN.
Module QaKO.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY QaBC QaBD Qbc QaO QaBE Qac QaBA QaBF.
Import byte alignment.
Import QbJ Qy2 QaEs QWH Qbb QdS QZ Qa0 QzY QdP QaZ Qay QfT Qdr.
Lemma YcDU {F} full d p size dst:nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->2*size<=dimword 64 ->forall x(s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->YyS s dst(2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->exists y,y<=size<y+d/\cursor t(strlit "i")(strlit "n")y size/\Ya t(strlit "out")dst/\YyS t dst(2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YY9 _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done];[|injection E as<-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Y01 p Ordinary _ _ _ B);destruct r;contradiction||discriminate E. }
destruct Cur as(I&Narg).
assert(P:YyS u dst(2*(x+d)))by(apply(YboN d 0 p Shape(dec_clock s)u dst x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(YhO _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhO _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhO _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
exact(IH(size-(x+d))ltac:(lia)(x+d)eq_refl u t Go(conj I' N')D' P E).
Qed.
Theorem YcDV {F} (s t:state 64 F)dst n ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->2*w2n n<=dimword 64 ->evaluate(Yi guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YyS t dst(2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Run& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
destruct(Ydv _ _ _ _ _(fun a b w=>YaGD _ YaGA a b w eq_refl)Run)as(u&Wide&Tail).
destruct(Ydv _ _ _ _ _(fun a b w=>YaGD _ YaGK a b w eq_refl)Tail)as(z&Narrow&Ret).
assert(DS:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(YcDU true 4 YaGA(w2n n)dst(proj1 YboM)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS ltac:(intros j J;lia)Wide)as(x&Bound&C&Du&Data).
destruct(YcDU false 1 YaGK(w2n n)dst(proj2 YboM)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z(proj1 Bound)C Du Data Narrow)as(y&Stop&_&_&Full).
assert(Eq:y=w2n n)by lia;subst y;pose proof(Ypj _ _ _ Ret)as ->;exact Full.
Qed.
Theorem YcDW {F} (s t:state 64 F)dst n ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->evaluate(Yi guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YyS t dst(2*w2n n).
Proof. intros D N Fit Bound Run;exact(YcDV s t dst n ret D N Fit ltac:(lia)Run). Qed.
End QaKO.
Module QaKP.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qdr Qa5m Qa5n Qa12.
Lemma YcDX {F} (s z:state 64 F)base pc ls sh value:code s=Yh ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+176<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YauV z base 22.
Proof.
intros C L A room clear;unfold lookup_code in L;rewrite C,YWO in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
intros j J;refine(Yaug 176 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A room clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcDY {F} (s t:state 64 F)base value:code s=Yh ->FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->aligned 3 base ->evaluate(Yi guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->memory t base=panSem.Word(n2w 3) /\forall j,0<j<22 ->memory t(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C H safe aligned_base E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ptr&u&v&args&L&init&fields& ->).
cbn[extra.OPT_MMAP eval]in args;injection args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ init)as Cu.
apply(YdU _ _(n2w 176)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p&start&reserve&ceiling& -> &mem&glob);change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p))in start;rewrite H in start;injection start as<-.
pose proof(reserve safe)as size_bound;change(w2n(n2w 176:word 64))with 176 in size_bound.
assert(room:w2n base+176<=dimword 64)by(pose proof(w2n_lt Yz);lia).
set(nd:=set_var _ _ _)in fields;destruct(Yqx _ _ _ _ _ _ fields)as(vs&pc&ls&sh&ret&z&args&L&clear&tail).
cbn[extra.OPT_MMAP eval]in args;unfold nd in args;cbn[set_var set_locals locals]in args;rewrite FLOOKUP_UPDATE in args;injection args as<-.
assert(Cn:code nd=Yh)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(YcDX nd z base pc ls sh ret Cn L aligned_base room clear)as Zero.
set(after:=set_locals(locals nd)z)in tail.
assert(W:Ya after(strlit "nd")base)by(unfold Ya,after,nd;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(fs:=[(n2w 0:word64,field_literal(n2w 3))]).
assert(V:forall off f,In(off,f)fs ->exists v,field_value after f=Some(Val v))by(intros off f[Pair|[]];injection Pair as E1 E2;subst off f;eexists;reflexivity).
pose proof(YbKV(strlit "nd")fs after v base value W V tail)as Read.
cbn[fs YbKT field_value]in Read;rewrite(proj1 WORD_ADD_0)in Read.
split.
- specialize(Read base);destruct(decide(base=base));[now injection Read|contradiction].
- intros j J;specialize(Read(base+n2w(8*j))%w);destruct(decide _)as[Eq|Ne].
+apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
+change(memory after(base+n2w(8*j))%w)with(memory z(base+n2w(8*j))%w)in Read;rewrite(Zero j ltac:(lia))in Read;now injection Read.
Qed.
End QaKP.
Module QaKQ.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKP QCG QaKK QaB QaKN QaKL Qan Qdr.
Import Qab Qaa ProtectedGlobal Qa2 QG Qqs Qcd.
Definition split_body:=Yi guestFn__create_branch_from_two_leaves.
End QaKQ.
Module QC6.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs QaKN QzY QaKO QWH QaKQ.
Definition Yx9 {F} (s:state 64 F) (key len:word64)(floor:N):=w2n key+w2n len<=floor/\YyS s key(w2n len).
Lemma YcDZ {F} (s:state 64 F)key len floor off:floor<dimword 64 ->Yx9 s key len floor ->off<=w2n len ->Yx9 s(key+n2w off)%w(n2w(w2n len-off))floor.
Proof.
intros Bound(Fit&Bytes)Off;unfold Yx9;rewrite w2n_n2w,N.mod_small by lia;rewrite Yq by lia.
split;[lia|intros i I;replace((key+n2w off)+n2w i)%w with(key+n2w(off+i))%w;[apply Bytes;lia|rewrite<-word_add_n2w;word_ring]].
Qed.
Theorem YcDa {F} (s t:state 64 F)dst n floor ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(Yi guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->Yx9 t dst(n2w(2*w2n n))floor.
Proof.
intros D N Fit Cap Lim Run;unfold Yx9;rewrite w2n_n2w,N.mod_small by lia.
split;[exact Cap|exact(YcDW s t dst n ret D N Fit ltac:(lia)Run)].
Qed.
End QC6.
Module QaKR.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs QaKN QzY QaKO QWH QaKQ QC6 Qbb Qad.
Definition YcDb src len dest:prog 64:=panLang.Call(Some(None,None))(strlit "key_to_nibbles")[src;len;dest].
Lemma YcDc {F} (s t:state 64 F)src size dest n dst floor:code s=Yh ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(YcDb src size dest,s)=(None,t) ->Yx9 t dst(n2w(2*w2n n))floor/\globals t=globals s/\locals t=locals s.
Proof.
intros C N D Fit Room Limit Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as<-|discriminate].
assert(Decl:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst/\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out&Count);split;[exact(YcDa entry z dst n floor ret Out Count Fit Room Limit Body)|].
exact(conj(proj1(YaGO entry z dst n ret Out Count Fit ltac:(lia)Body))eq_refl).
Qed.
End QaKR.
Module QIs.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs QaKN QzY QaKO QWH QaKQ QC6 Qbb Qad QaB QaKR Qa7r.
Definition YcDd hashed:exp 64:=if hashed:bool then panLang.Const(n2w 32)else Var Local(strlit "klen").
Definition YcDe hashed:exp 64:=if hashed:bool then panLang.Const(n2w 64)else Panop Mul[panLang.Const(n2w 2);Var Local(strlit "klen")].
Definition YcDf hashed key src:prog 64:=DecCall key One(strlit "alloc")[YcDe hashed]
(Seq(YcDb src(YcDd hashed)(Var Local key))
(panLang.Return(panLang.RStruct[Var Local key;YcDe hashed]))).
Definition key_words hashed(n:word64):=if hashed:bool then 32 else w2n n.
Lemma YcDg {F} (s:state 64 F)hashed n:Ya s(strlit "klen")n ->eval s(YcDd hashed)=Some(ValWord(n2w(key_words hashed n))) /\eval s(YcDe hashed)=Some(ValWord(n2w(2*key_words hashed n))).
Proof.
intros L;destruct hashed;[split;reflexivity|]. cbn[key_words YcDd YcDe eval extra.OPT_MMAP];rewrite n2w_w2n,L.
split;[reflexivity|cbn[ValWord andb list.EVERY forallb List.map pan_op option_map option.OPTION_BIND];rewrite L;change(Some(ValWord(n2w 2*n)%w)=Some(ValWord(n2w(2*w2n n))));rewrite<-word_mul_n2w,n2w_w2n;reflexivity].
Qed.
Definition YcDh {F} (s:state 64 F)hp(bytes:N) (ret:panSem.v 64):=let n:=n2w bytes:word64 in let next:=Yab hp n in
ret=panSem.RStruct[ValWord hp;ValWord n] /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord next) /\
w2n next<=w2n Yz/\Yx9 s hp n(w2n next).
Theorem YcDi {F} (s t:state 64 F)hp n hashed key src ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->evaluate(YcDf hashed key src,s)=(Some(panSem.Return ret),t) ->YcDh t hp(2*key_words hashed n)ret.
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in*;set(bytes:=2*count)in*.
destruct(YcDg s hashed n L)as(_&Size);destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u&Args&Look&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as<-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yew in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(YdU _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&Room&Cap& -> &_&G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp/\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&Le);destruct(YcDg entry hashed n Le)as(Count&_).
destruct(YaD(YcDb src(YcDd hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y&Call&End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
destruct(YcDc entry y src _(Var Local key)(n2w count)hp(w2n(Yab hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as(Slice&Gl&Loc).
assert(YK:Ya y key hp)by(unfold Ya;rewrite Loc;exact K).
assert(YL:Ya y(strlit "klen")n)by(unfold Ya;rewrite Loc;exact Le).
destruct(YcDg y hashed n YL)as(_&Bytes).
rewrite evaluate_eqn in End;cbn[evaluate_body eval extra.OPT_MMAP]in End;rewrite YK,Bytes in End.
cbn[option.OPTION_BIND]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
unfold YcDh;fold count bytes;split;[reflexivity|split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w bytes))));rewrite Gl;change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|split;[exact Cap|rewrite W in Slice;exact Slice]]].
Qed.
End QIs.
Module QJt.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs QaKN QzY QaKO QWH QaKQ QC6 Qbb Qad QaB QaKR Qa7r.
Import QIs ProtectedGlobal Qa2 QDV.
Definition YcDj:=match Yi guestFn_mpt_nibble_key with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition YcDk:prog 64:=panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "key");Var Local(strlit "klen");Var Global(strlit "mpt_hash_scratch")].
Definition YcDl:=YcDf true(strlit "nb")(Var Global(strlit "mpt_hash_scratch")).
Definition YcDm:=YcDf false(strlit "nb2")(Var Local(strlit "key")).
Example key_conversion_cases:Yi guestFn_mpt_nibble_key=Seq(If YcDj(Seq YcDk YcDl)panLang.Skip)YcDm.
Proof. reflexivity. Qed.
Lemma YcDn {F} (s t:state 64 F)mode k src:evaluate(YcDf mode k src,s)<>(None,t).
Proof.
intro Run;destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&_&_&Tail&_).
destruct(Ya3 _ _ _ _ Tail)as(y&Call&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval y _)as[w|];[destruct(_<=?_)|];discriminate.
Qed.
Example key_hash_preserves_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)YcDk=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcDo {F} (s t:state 64 F)hp n ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->evaluate(Yi guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->exists hashed,w2n hp+2*key_words hashed n<=w2n(Yab hp(n2w(2*key_words hashed n))) /\
YcDh t hp(2*key_words hashed n)ret/\exists cond,eval s YcDj=Some(ValWord cond) /\hashed=negb(bool_decide(cond=n2w 0)).
Proof.
intros Code Hp Lim N Fit Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YcDj)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq YcDk YcDl,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya3 _ _ _ _ Secure)as(z&Hash&Rest);exfalso;exact(YcDn z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaD YcDk _ s t ret eq_refl Secure)as(z&Hash&Enc).
pose proof(YbI _ _(Ybx _ 16)YcDk key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybi _ YcDk eq_refl s z None Hash Logic.I);exact N).
pose proof(YcDi z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Data.
exists true;split;[destruct Data as(_&_&_&A&_);exact A|split;[exact Data|exists cond;auto]].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YcDi s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Data.
exists false;split;[destruct Data as(_&_&_&A&_);cbn[key_words]in A;rewrite w2n_n2w,(N.mod_small(2*w2n n))in A by lia;exact A|split;[exact Data|exists cond;auto]].
Qed.
End QJt.
Module Qt5.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE Qa5 QGr Qjb Qub QzY QWH.
Definition YcDp:exp 64:=LoadByte(Op Add[Var Local(strlit "key");Var Local(strlit "level")]).
Definition YcDq:=Dec(strlit "idx")One YcDp(Ys3 false).
Fixpoint index_declarations(p:prog 64):list(prog 64):=match p with|Dec k _ _ b=>if bool_decide(k=strlit "idx")then p::index_declarations b else index_declarations b|Seq a b|If _ a b=>index_declarations a++index_declarations b|While _ b|DecCall _ _ _ _ b=>index_declarations b|_=>[]end.
Lemma YcDr {F}(s:state 64 F)key level count node limit v:Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "node")node ->YyS s key count ->w2n level<count ->w2n node+176<=limit ->eval s YcDp=Some v ->YcD4(set_var(strlit "idx")v s)false limit.
Proof.
intros K L Nn Bytes Index Room Read.
destruct(YboE s _(Bytes _ Index))as(i&Small&Scalar).
rewrite(n2w_w2n level)in Scalar.
unfold YcDp in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,L in Read.
change(eval s(LoadByte(panLang.Const(key+(level+n2w 0))%w))=Some v)in Read.
rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as<-.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn|].
split;[exact Room|exists(n2w i);split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite w2n_n2w,N.mod_small;[exact Small|change(i<18446744073709551616);lia].
Qed.
End Qt5.
Module QKM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import asm.
Import Qa6J Qfz Qjb.
Definition YcDs:=Cmp Lower(Var Local(strlit "pl"))(Var Local(strlit "sl")):exp 64.
Definition YcDt:=If YcDs(Assign Local(strlit "res")(Var Local(strlit "node")))(Ys3 true).
Definition YcDu:=DecCall(strlit "pl")One(strlit "common_prefix_length")Yb0t YcDt.
Definition YcDv(p:prog 64):=match p with DecCall k _ f[panLang.Const w] (Seq(panLang.Store _(Var Local src))_)=>bool_decide(k=strlit "fr") &&bool_decide(f=strlit "scratch_alloc") &&bool_decide(w=n2w 40) &&bool_decide(src=strlit "top")|_=>false end.
Example delete_extension_route:unique_route[binding_tail;conditional_no]YcDv YcDu(Ys3 true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcDw {F}(start s:state 64 F)key level len seg sl:code start=Yh ->reached QG.entry_call start(Ys3 true)s ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->w2n level<=w2n len ->w2n level+w2n sl<=w2n len.
Proof.
intros C At K Le L Seg Sl Cap.
destruct(YeG _ _ _ _ _ _ delete_extension_route C At)as(st&Site&Path).
pose proof(YP _ _ C _ _ Site)as Cs.
destruct Path as(q&u& [= <-] &B&q2&fin& [= <-] &Cond&_& <-).
destruct(Yma _ _ _ _ _ _ _ _ _ _ delete_extension_route Cs B)as(pc&ls&rt&val&z&Enter&Exec& ->).
inversion Cond;subst.
match goal with G:eval _ YcDs=Some(ValWord ?b),H:(if negb _ then _ else _)=_|- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
unfold Ya in K,Le,L,Seg,Sl;cbn[set_var set_locals locals]in K,Le,L,Seg,Sl;rewrite FLOOKUP_UPDATE in K,Le,L,Seg,Sl.
destruct(Yb0u st z pc ls rt val seg sl key level len Cs Seg Sl K Le L Enter Exec)as(pl& -> &Wsl&Wlen).
rewrite word_sub_w2n in Wlen by(apply WORD_LS;lia).
change(Ya st(strlit "sl")sl)in Sl.
match goal with G:eval _ YcDs=_|- _=>rename G into Guard end.
unfold YcDs in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite !FLOOKUP_UPDATE in Guard.
change((match FLOOKUP(locals st)(strlit "sl")with Some(panSem.Val(panSem.Word y))=>Some(ValWord(if(pl<+y)%w then n2w 1 else n2w 0))|_=>None end)=Some(ValWord w))in Guard.
rewrite Sl in Guard;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord w))in Guard;rewrite word_lo_w2n in Guard;destruct(N.ltb_spec(w2n pl)(w2n sl));[injection Guard as<-;discriminate Side|lia].
Qed.
End QKM.
Module Qt8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qt5 Qfz Qub QaT Qcl Qqo QzY.
Definition YcDx(p:prog 64):=match p with Dec k _(LoadByte _) (DecCall fr _ f _ _)=>bool_decide(k=strlit "idx") &&bool_decide(fr=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Definition YcDy:=Eval vm_compute in hd panLang.Skip(YeY(Yi4 YcDx)QG.entry_call).
Example delete_terminal_route:unique_route[conditional_no]YcDx YcDy YcDq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcDz {F}(start s:state 64 F)level len:code start=Yh ->reached QG.entry_call start YcDq s ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->w2n level<=w2n len ->w2n level<w2n len.
Proof.
intros C At Lv Kl Cap;destruct(YeG _ _ _ _ _ _ delete_terminal_route C At)as(st&Site&q&u& [= <-] &Edge&_& <-).
inversion Edge;subst.
match goal with H:(if negb(bool_decide(?b=n2w 0))then _ else _)=_|- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
pose proof(Yb12 _ _ _ _ _ Lv Kl)as G.
match goal with H:eval _(Cmp _ _ _)=Some(ValWord _) |- _=>rewrite G in H;destruct(bool_decide(level=len))eqn:Same;[injection H as<-;discriminate Side|]end.
assert(level<>len)by(intro Eq;subst;rewrite bool_decide_eq_true_2 in Same by reflexivity;discriminate).
assert(w2n level<>w2n len)by(intro Eq;apply H;rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity).
lia.
Qed.
End Qt8.
Module QEz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import Qa0 Qfz QGr QaC QaO QbJ QaL QdP QU QKM.
Definition YcE0 {F}(p:prog 64):=forall(s t:state 64 F)level sl,Ya s(strlit "level")level ->Ya s(strlit "sl")sl ->evaluate(p,s)=(None,t) ->Ya t(strlit "level")(level+sl)%w.
Lemma YcE1 {F} p q:framed(strlit "level")p=true ->framed(strlit "sl")p=true ->
@YcE0 F q ->@YcE0 F(Seq p q).
Proof.
intros Fl Fs Next s t level sl L S E;destruct(Ya3 _ _ _ _ E)as(mid&First&Tail).
apply(Next mid t level sl);[unfold Ya;rewrite(Ybi _ _ Fl _ _ _ First I);exact L|unfold Ya;rewrite(Ybi _ _ Fs _ _ _ First I);exact S|exact Tail].
Qed.
Lemma YcE2 {F}:@YcE0 F(Yb8M(Y8l true)).
Proof.
let p:=eval hnf in(Yb8M(Y8l true))in change(@YcE0 F p).
repeat first[apply YcE1;[reflexivity|reflexivity|]].
intros s t level sl L S E;destruct(Ya3 _ _ _ _ E)as(mid&Step&End).
destruct(YcY _ _ _ _ Step)as(v&Read& ->).
cbn[eval OPT_MMAP]in Read;rewrite L,S in Read.
change(Some(ValWord(level+(sl+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
unfold Ya;lazymatch type of End with evaluate(?p,_)=_=>rewrite(Ybi(strlit "level")p eq_refl _ _ _ End I)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcE3 {F}:@YcE0 F(Ys3 true).
Proof.
intros s t level sl L S E;destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&_&_&_&Run& ->).
apply YcI;[discriminate|].
lazymatch type of Run with evaluate(_,?en)=_=>apply(YcE2 en u level sl)end;try exact Run;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YcE4 {F}(s t:state 64 F)level:Ya s(strlit "level")level ->evaluate(Ys3 false,s)=(None,t) ->Ya t(strlit "level")(level+n2w 1)%w.
Proof.
intros L E;pose proof(YhO(strlit "level")(Ys3 false)1 eq_refl s level L)as Step.
now rewrite E in Step.
Qed.
End QEz.
Module QLc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Definition YcE5 {F}(start:state 64 F)keys(p:prog 64):=forall s t key len level,reached QG.entry_call start p s ->Qtl.word_locals keys s ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->evaluate(p,s)=(None,t) ->exists j,Ya t(strlit "level")j/\w2n j<=w2n len.
Lemma YcE6 {F}(start:state 64 F)keys p:framed(strlit "level")p=true ->YcE5 start keys p.
Proof. intros Ok s t key len level At Words K L Lv B E;exists level;split;[unfold Ya;rewrite(Ybi _ _ Ok _ _ _ E I);exact Lv|exact B]. Qed.
Lemma cursor_seq {F}(start:state 64 F)keys a b:forallb(fun k=>framed k a)(strlit "key"::strlit "klen"::keys)=true ->YcE5 start keys a ->YcE5 start keys b ->YcE5 start keys(Seq a b).
Proof.
intros Fr A B s t key len level At W K L Lv Room E;cbn[forallb]in Fr;apply Bool.andb_true_iff in Fr as(Fk&Fr);apply Bool.andb_true_iff in Fr as(Fl&Fw).
destruct(Ya3 _ _ _ _ E)as(u&First&Last).
destruct(A s u key len level(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))W K L Lv Room First)as(j&J&Cap).
eapply(B u t key len j);[eapply reached_child;[exact At|apply seq_right_run;exact First]| | | |exact J|exact Cap|exact Last].
- intros k In;destruct(W k In)as(v&V);exists v;unfold Ya;rewrite(Ybi k a(proj1(List.forallb_forall _ _)Fw k In)_ _ _ First I);exact V.
- unfold Ya;rewrite(Ybi _ _ Fk _ _ _ First I);exact K.
- unfold Ya;rewrite(Ybi _ _ Fl _ _ _ First I);exact L.
Qed.
Lemma YcE7 {F}(start:state 64 F)keys g a b:YcE5 start keys a ->YcE5 start keys b ->YcE5 start keys(If g a b).
Proof.
intros A B s t key len level At W K L Lv Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as Ch;destruct(negb _);
[exact(A _ _ _ _ _ Ch W K L Lv Room E)|exact(B _ _ _ _ _ Ch W K L Lv Room E)].
Qed.
Definition YcE8 k:=k<>strlit "key" /\k<>strlit "klen" /\k<>strlit "level".
Lemma YcE9 {F}(start:state 64 F)keys k e p:YcE8 k ->
(forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YcE5 start(k::keys)p ->YcE5 start keys(Dec k One e p).
Proof.
intros(Dk&Dl&Dj)Scalar Next s t key len level At W K L Lv Cap E.
destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&u&Read&Ch&Run& ->).
destruct(Scalar s v Read)as(w& ->).
destruct(Next _ _ key len level Ch(YbCj keys s k w W)
(Yat _ _ _ _ _ Dk K)(Yat _ _ _ _ _ Dl L)(Yat _ _ _ _ _ Dj Lv)Cap Run)as(j&J&Bound).
exists j;split;[exact(YcI s u k _ _ Dj J)|exact Bound].
Qed.
Lemma YcEA {F}(start:state 64 F)keys k f args p:YcE8 k ->YcE5 start(k::keys)p ->YcE5 start keys(DecCall k One f args p).
Proof.
intros(Dk&Dl&Dj)Next s t key len level At W K L Lv Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Test;[|discriminate E];apply Bool.andb_true_iff in Test as(Sh&Rt);apply bool_decide_spec in Sh,Rt.
destruct(evaluate(p,_))as[o u]eqn:Tail;injection E as -> <-.
assert(Enter:QJ.entry_call s f args pc ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run Sh Rt))as Ch.
destruct(Yfh _ Sh)as(w& ->);set(saved:=set_locals(locals s)z)in*.
destruct(Next _ _ key len level Ch(YbCj keys saved k w W)
(Yat saved _ _ _ _ Dk K)(Yat saved _ _ _ _ Dl L)(Yat saved _ _ _ _ Dj Lv)Cap Tail)as(j&J&Bound).
exists j;split;[exact(YcI s u k _ _ Dj J)|exact Bound].
Qed.
End QLc.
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
Import QFu Qgw QoK QaN QJ QN QU QT Qak QaG Qap Qa5 QaY QZ QaL QaC Ql4.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YcEB {F} (caller:state 64 F):=caller_path Y1r Yap0 caller.
Lemma YcEC {F} fields(caller s:state 64 F)rec(child:word 64):FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->
(forall off key,List.In(off,key)fields ->off<104/\exists w,Ya s key w) ->YcEB caller(fill_resume fields)s ->globals caller=globals s/\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Sep Keys P.
- pose proof(Yb4G Y1r Yap0 caller s eq_refl P)as ->;auto.
- destruct(Yb4F Y1r Yap0 caller s(Store(Yfs(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u&Put&Tail).
destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YbK s u _(Var Local key)_ w(YdC _ _ _ _ Rec)W Put)as(_&_&Other).
destruct(Ybl _ _ _ _ Put)as(L&G).
destruct(IH u ltac:(rewrite G;exact Rec)Sep ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Mem].
split;[exact(eq_trans Global G)|intros a Hi;rewrite Mem by exact Hi;apply Other].
intro Eq;subst a;rewrite Yq in Hi by(pose proof(w2n_lt child);lia);lia.
Qed.
Lemma YcED {F} (caller s:state 64 F)q:YcEB caller(Seq panLang.Skip q)s ->YcEB caller q s.
Proof.
intro P;destruct(Yb4F Y1r Yap0 caller s panLang.Skip q eq_refl P)as(u&E&Rest).
rewrite evaluate_eqn in E;injection E as<-;exact Rest.
Qed.
Lemma YcEE {F} (caller s:state 64 F)k sh f args q:YcEB caller(DecCall k sh f args q)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\
YcEB caller q(set_var k v(set_locals(locals s)mid)).
Proof. intros P;inversion P;subst;try discriminate;eauto 10. Qed.
Lemma return_state {F} (s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)in|- *;[destruct(_<=?_)|];congruence. Qed.
Lemma YcEF {F} (caller s:state 64 F)rec(child:word 64):code s=Yh ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->YiZ s(strlit "csnap"::YfI) ->YcEB caller YmI s ->globals caller=globals s/\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
intros C Rec Sep Keys P.
pose proof(YcED caller s _(YcED caller s _ P))as Snap.
destruct(YcEE caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YI0)Snap)as(pc&ls&rt&v&mid& (vs&Args&Look&Clock) &Run&Sh&Path).
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yh(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as<- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with YcEB _ _ ?st=>set(u:=st)in*end.
refine(YcEC YI0 caller u rec child Rec Sep _ Path).
intros off key In;cbn[YI0 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfI List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qri.
Module QqT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition setter_body:=Yi guestFn_mpt_set.
Definition Y5k:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0)].
Definition YBy:prog 64:=panLang.Call(Some(Some(Local,strlit "root"),None))(strlit "_mpt_delete_node")Y5k.
Definition YcEG f(p:prog 64):=match p with panLang.Call _ n _=>bool_decide(n=f)|_=>false end.
Definition YcEH:=[binding_tail;declaration_tail;seq_first;conditional_yes].
Example delete_arm_origin:unique_route YcEH(YcEG(strlit "_mpt_delete_node"))setter_body YBy.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcEI {F}(s:state 64 F):=exists hp n,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yz/\
Ya s(strlit "klen")n/\2*w2n n+4<dimword 64.
Definition YcEJ {F}(s:state 64 F):=exists key len floor,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) /\Yx9 s key len floor/\floor<=w2n Yz.
Theorem YcEK {F}(start s:state 64 F):code start=Yh ->(forall st,reached QG.entry_call start setter_body st ->YcEI st) ->reached QG.entry_call start YBy s ->YcEJ s.
Proof.
intros C Input At.
destruct(YeG _ _ _ _ _ _ delete_arm_origin C At)as(st&Site&Path).
destruct(Input st Site)as(hp&n&Hp&Lim&K&Fit).
pose proof(YP _ _ C _ _ Site)as Cs.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &Decl&p3&st3& [= <-] &SeqEdge&p4&st4& [= <-] &Cond&_& <-).
destruct(Yma _ _ _ _ _ _ _ _ _ _ delete_arm_origin Cs Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m"))as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcDo entry z hp n val Cs Hp Lim En Fit Exec)as(mode&_&Eq&_).
destruct Eq as(-> &_&Cap&Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:try match goal with H: (if ?b then _ else _)=_|- _=>destruct b in H;[|discriminate H]end.
all:eexists;eexists;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End QqT.
Module QHP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qcl QcP QaT Qax Qao.
Definition invokes_name f(p:prog 64):=match p with panLang.Call _ n _|DecCall _ _ n _ _=>bool_decide(n=f)|_=>false end.
Definition YcEL marker f site:=YzL marker YlH(fun n=>bool_decide(n=f)) /\
excludes_site(YhY marker YlH)(fun _=>true)QG.entry_call=true/\
marker QG.entry_call=false/\YeY(invokes_name f)QG.entry_call=[site].
Lemma YcEM {F} marker f site body(start en:state 64 F):YcEL marker f site ->marker body=true ->code start=Yh ->reached QG.entry_call start body en ->exists caller args ls rt,reached QG.entry_call start site caller/\
YN site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Yf2 _ _ _ D Parents QG.entry_call start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc4 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;destruct Only as[<-|[]];eauto 8.
Qed.
Definition Y5l:=Yi guestFn__mpt_delete_node.
Definition YcEN:=match Y5l with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YcEO:=[binding_tail;declaration_tail;declaration_tail;seq_first].
Definition YcEP:=YNY YcEO(invokes_name(strlit "_mpt_delete_node_body")).
Definition YcEQ(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "top") &&bool_decide(b=strlit "res") &&bool_decide(c=strlit "go")|_=>false end.
Definition YcER:=match Yi guestFn_mpt_set with DecCall _ _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Example wrapper_single_call:YcEL YcEP(strlit "_mpt_delete_node")YcER.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_single_call:YcEL YcEQ(strlit "_mpt_delete_node_body")YcEN.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_call_route:unique_route YcEO(invokes_name(strlit "_mpt_delete_node_body"))Y5l YcEN.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QHP.
Module QlB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qri QqT QHP QaO QQ.
Definition YcES {F}(s:state 64 F):=exists key len floor,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")(n2w 0) /\Yx9 s key len floor/\floor<=w2n Yz.
Definition YNH:=List.map(fun k=>(strlit k,One))["node";"key";"klen";"level"].
Example delete_wrapper_decl:FLOOKUP Yh(strlit "_mpt_delete_node")=Some(YNH,(Y5l,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcET {F}(s:state 64 F)ls rt:code s=Yh ->YcEJ s ->QJ.entry_call s(strlit "_mpt_delete_node")Y5k Y5l ls rt ->YcES(set_locals ls(dec_clock s)).
Proof.
intros C(key&len&floor&Pair&Slice) (vs&Args&Look&Tick).
cbn[Y5k OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root"))as[v|];[|discriminate Args].
change(Some[v;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.
Theorem YcEU {F}(start en:state 64 F):code start=Yh ->
(forall s,reached QG.entry_call start YBy s ->YcEJ s) ->reached QG.entry_call start Y5l en ->YcES en.
Proof.
intros C Enc At;destruct(YcEM _ _ _ Y5l start en wrapper_single_call eq_refl C At)as(s&args&ls&rt&Site& (_&A) &Enter& ->).
change(Y5k=args)in A;subst args.
exact(YcET s ls rt(YP _ _ C _ _ Site)(Enc s Site)Enter).
Qed.
Lemma YcEV {F}(s t:state 64 F):code s=Yh ->YcES s ->follows_route YcEO Y5l s YcEN t ->YcES t.
Proof.
intros C(key&len&floor&K&L&Le&Slice)Path.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &D1&p3&st3& [= <-] &D2&p4&st4& [= <-] &SeqEdge&_& <-).
destruct(Yma _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "scratch_mark")=Some([],(Yi guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:exists key,len,floor;split;[|split;[|split]];try exact Slice;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End QlB.
Module QaW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QbQ QY QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QkR Qau Qhi.
Definition tx_rows:list record_table:=[Build_record_table 8 20 24 32;Build_record_table 16 20 24 32;Build_record_table 24 52 56 32;Build_record_table 32 20 24 8;Build_record_table 40 52 56 8;Build_record_table 48 32 32 8;Build_record_table 56 20 24 8;Build_record_table 64 52 56 8].
Definition YcEW:prog 64:=Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))).
Definition YcEX:=match tx_rows with[]=>YcEW|r::rs=>YbnZ(strlit "ts")r(fold_right(YbnT(strlit "ts"))YcEW rs)end.
Example tx_initializer_shape:YbDJ=Seq(panLang.Store(YQQ(strlit "ts")(n2w 0))(Var Global(strlit "bs")))YcEX.
Proof. reflexivity. Qed.
Lemma YcEY {F}:@YbnU F(strlit "ts")72[]YcEW.
Proof.
intros s t base hp ret M Ts Ptr Al Low Base Limit Run.
destruct(YaD(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
exists hp;split;[change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord hp));rewrite FLOOKUP_UPDATE;exact Ptr|].
split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]].
Qed.
Theorem YcEZ {F}:@YbnU F(strlit "ts")72 tx_rows YcEX.
Proof.
assert(C:plan_fields_ok 72 tx_rows=true)by(vm_compute;reflexivity).
unfold tx_rows,YcEX;cbv iota beta zeta.
apply Ybnb;[now left|vm_compute;reflexivity|exact(YiG 72 tx_rows C)|exact(proj1(proj2(proj2(Ybnc _ _ _ C))))|].
apply Ybnd;[now left|vm_compute;reflexivity|apply YcEY].
Qed.
End QaW.
Module QaKS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG.
Import QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8.
Import QkH Ql1.
Import QmM QmN.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh Qsb QbQ QY QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK Qau Qhi QaW QkR QaL Qay.
Import Parameters.
Theorem YcEa {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->sourceBase<=w2n hp<=w2n Yz ->evaluate(Yi guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\exists stop,Yo t stop/\aligned 3 stop/\w2n hp+72<=w2n stop<=w2n Yz/\
records_in_order t hp(Yab hp(n2w 72))stop tx_rows.
Proof.
intros M Ptr[Low Fit]E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDJ,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD first YbDJ s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(w&Args&Arg& ->).
injection Args as<-.
destruct(YdU(set_locals ls(dec_clock s))z(n2w 72)v(proj1 M)Arg Call)as(base&At&Room&Limit& -> &Mem&Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At.
unfold Yo in Ptr;rewrite Ptr in At;injection At as<-;specialize(Room Fit).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YQ _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Heap:Yo bound(Yab hp(n2w 72))).
{ unfold Yo,bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 72))));rewrite Glob,FLOOKUP_UPDATE;reflexivity. }
assert(A:aligned 3(Yab hp(n2w 72)))by apply aligned_align.
change(w2n(n2w 72:word 64))with 72 in Room.
assert(Binding:FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp)).
{ rewrite(Yar(strlit "ts")YSd(YbnW _(or_introl eq_refl)) (YbDJ,bound)
(proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Finish);exact Ts. }
split;[exact Binding|].
rewrite tx_initializer_shape in Finish.
destruct(YcO _ _ _ _ _ _ Finish)as(mid&Store&Tail).
destruct(Ybl _ _ _ _ Store)as(_&G).
unfold Yo in Heap.
destruct(YcEZ mid t hp(Yab hp(n2w 72))ret(YQ _ _ _ _ Store Mb)ltac:(rewrite G;exact Ts)ltac:(unfold Yo;rewrite G;exact Heap)A ltac:(lia)Room Limit Tail)as(stop&H&Al&End&Rows&_).
exists stop;split;[exact H|split;[exact Al|split;[lia|exact Rows]]].
Qed.
 
End QaKS.
Module QGO.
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
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qab QaKS QaQ QaW Qd4 QcK Qay QqT QHP QcP Qcl Qa7v.
Definition setter_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key")|_=>false end.
Example setter_writers_exclusion:forallb(YaG setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_init_exclusion:forallb(YaG setter_site Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcEb {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->setter_site p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU setter_site Yjn setter_init_exclusion Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:Ygg a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YUe YnL a 0)by(apply(Yb2I YnL a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YnL a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcw YnL a 0 C B Rel setter_site setter_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Example setter_call_origins:YzL(QaX.YNY YcEH(YcEG(strlit "_mpt_delete_node")))YlH(fun f=>bool_decide(f=strlit "mpt_set")).
Proof. vm_compute;split;reflexivity. Qed.
Example setters_are_statements:forallb(YaG(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcEc {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->YcEI st.
Proof.
intros M Base Site;destruct(YcEb start st setter_body M Base eq_refl Site)as(hp&Hp&Low&High&Al).
destruct setter_call_origins as(D&Parents).
destruct(Yf2 _ _ _ D Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&Seen&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->].
- match type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>destruct(YbGM start u kind args setter_body ls rt(proj1 M)Seen Enter)as(n&K&Bound)end.
exists hp,n;split;[exact Hp|split;[exact High|split;[exact K|change(2*w2n n+4<18446744073709551616);lia]]].
- discriminate No.
Qed.
Theorem YcEd {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBy s ->YcEJ s.
Proof. intros M B;apply(YcEK start s(proj1 M));intros;now apply(YcEc start). Qed.
End QGO.
Module QlF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qao QHP QlB QGO QQ.
Import Parameters.
Lemma YcEe {F}(s:state 64 F)args ls rt:YN YcEN(strlit "_mpt_delete_node_body")args ->code s=Yh ->YcES s ->QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yi guestFn__mpt_delete_node_body)ls rt ->YcES(set_locals ls(dec_clock s)).
Proof.
intros(_& <-)C(key&len&floor&K&L&Lv&Slice) (vs&Args&Look&Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
destruct(FLOOKUP(locals s)(strlit "node"))as[node|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_mpt_delete_node_body")=Some(YNH,(Yi guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.
Theorem YcEf {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__mpt_delete_node_body)en ->YcES en.
Proof.
intros M Base At.
destruct(YcEM _ _ _(Yi guestFn__mpt_delete_node_body)start en body_single_call eq_refl(proj1 M)At)as(s&args&ls&rt&Site&Call&Enter& ->).
destruct(YeG _ _ _ _ _ _ body_call_route(proj1 M)Site)as(w&Wrapper&Route).
pose proof(YcEU start w(proj1 M) (fun s=>YcEd start s M Base)Wrapper)as Key.
exact(YcEe _ _ _ _ Call(YP _ _(proj1 M)_ _ Site)
(YcEV _ _(YP _ _(proj1 M)_ _ Wrapper)Key Route)Enter).
Qed.
End QlF.
Module QLM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import Qec Qlb QcX QZ QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Lemma YcEg {F}(start:state 64 F)keys:code start=Yh ->List.In(strlit "seg")keys ->List.In(strlit "sl")keys ->YcE5 start keys(Ys3 true).
Proof.
intros C Is Il s t key len level At W K L Lv Cap E;destruct(W _ Is)as(seg&S);destruct(W _ Il)as(sl&Sl).
pose proof(YcDw start s key level len seg sl C At K Lv L S Sl Cap)as Fits.
exists(level+sl)%w;split;[exact(YcE3 s t level sl Lv Sl E)|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[exact Fits|pose proof(w2n_lt len);lia].
Qed.
Lemma YcEh {F}(start:state 64 F)keys:code start=Yh ->YcE5 start keys YcDq.
Proof.
intros C s t key len level At W K L Lv Cap E.
pose proof(YcDz start s level len C At Lv L Cap)as Fit.
destruct(YdV _ _ _ _ _ _ E)as(v&u&Read&Run& ->).
exists(level+n2w 1)%w;split.
- apply(YcI s u(strlit "idx")(strlit "level")_ ltac:(discriminate));exact(YcE4 _ u level(Yat s(strlit "idx")v(strlit "level")level ltac:(discriminate)Lv)Run).
- rewrite Yq by(pose proof(w2n_lt len);lia);lia.
Qed.
Theorem YcEi {F}(start:state 64 F):code start=Yh ->YcE5 start[]Yi8.
Proof.
intros C;unfold Yi8,outer_step;cbn[first_loop Yi guestFn__mpt_delete_node_body body].
repeat first[apply YcE6;reflexivity|apply YcEg;[exact C|cbn;tauto|cbn;tauto]
|apply YcEh;exact C|apply cursor_seq;[reflexivity| |]
|apply YcE7|apply YcE9;[unfold YcE8;repeat split;discriminate|intros;eapply Yg4;eassumption|]
|apply YcEA;[unfold YcE8;repeat split;discriminate|]].
Qed.
End QLM.
Module QaKT.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Fixpoint allocation_prefix(xs:list(mlstring*N))(tail:prog 64):prog 64:=match xs with[]=>tail|(key,n)::more=>Seq(Yls key n)(allocation_prefix more tail)end.
Fixpoint allocation_result(xs:list(mlstring*N))(hp:word 64)(gs:fmap varname(v 64)):word 64*fmap varname(v 64):=match xs with[]=>(hp,gs) |(key,n)::more=>let next:=Yab hp(n2w n)in allocation_result more next((gs|+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp))end.
Definition YcEj(x:mlstring*N):=negb(bool_decide(fst x=strlit "heap_ptr")) && (snd x<? dimword 64).
Theorem YcEk {F} xs tail(s t:state 64 F)hp ret:List.forallb YcEj xs=true ->code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(allocation_prefix xs tail,s)=(Some(panSem.Return ret),t) ->let '(last,gs):=allocation_result xs hp(globals s)in
exists u,globals u=gs/\Yo u last/\w2n hp<=w2n last<=w2n Yz/\code u=Yh/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction xs as[|[key n]xs IH];intros s hp Valid C H Hi E.
- cbn[allocation_result];exists s;repeat apply conj;assumption||reflexivity.
- cbn[List.forallb]in Valid;apply andb_true_iff in Valid as(A&More).
unfold YcEj in A;apply andb_true_iff in A as(K&Nn);apply Bool.negb_true_iff in K;apply N.ltb_lt in Nn.
assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst key;discriminate K);change(n<dimword 64)in Nn.
destruct(YaD(Yls key n) (allocation_prefix xs tail)s t ret eq_refl E)as(b&Alloc&Rest).
destruct(Ysx s b key n hp C H Hi Nn Alloc)as(Room&High&Al&G).
set(next:=Yab hp(n2w n))in*.
assert(Hb:Yo b next).
{ unfold Yo;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
pose proof(IH b next More(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Hb High Rest)as Suf.
cbn[allocation_result];fold next;rewrite<-G;destruct(allocation_result xs next(globals b))as[last gs].
destruct Suf as(u&Gu&Ptr&Range&Code&End);exists u;repeat apply conj;assumption||lia.
Qed.
End QaKT.
Module QaKU.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Definition YcEl:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32);(strlit "mpt_nib_scratch",64)].
Definition YcEm:=match Yi guestFn_mpt_init with Seq _(Seq _(Seq _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition YcEn:=Yls(strlit "mpt_hash_scratch")40.
Definition YcEo:=Yls(strlit "mpt_key_scratch")16.
Example mpt_init_phrases:Yi guestFn_mpt_init=allocation_prefix YcEl(Seq YcEn(Seq YcEo YcEm)).
Proof. reflexivity. Qed.
Theorem YcEp {F}(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists out last,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\Yo t last/\
w2n hp<=w2n out/\w2n out+40<=w2n last<=w2n Yz.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcEk YcEl _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcEl hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD YcEn _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ysx u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yab out(n2w 40))in*.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEo _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ysx b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEm=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbI k _(Ybx k 6)_ Q z t _ Cz End). }
exists out,(Yab after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yo;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaKU.
Module Qjg.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Definition YCX:=discard "mpt_init" [].
Definition YEQ:=match YEk with Seq _(Seq _ p)=>p|_=>panLang.Skip end.
Definition Ys1(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "mpt_init")).
Definition YcEq(f:funname):=negb(bool_decide(f=strlit "main")).
Definition YcEr(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init")|_=>false end.
Example mpt_scratch_checks:List.forallb(entry_ok(strlit "mpt_hash_scratch")Ys1)(functions guestAst)=true/\
keeps_key(strlit "mpt_hash_scratch")Ys1 YEQ=true/\
List.forallb(YaG YcEr YcEq)(functions guestAst)=true/\
excludes_site YcEr YcEq YEQ=true/\
YjY[]YEQ=true/\Yhm YEQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcEs {F}(s t:state 64 F)hp:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YCX,s)=(None,t) ->exists out,w2n hp<=w2n out/\forall observer,List.forallb(YaG observer writer_family)(functions guestAst)=true ->forall p u,reached YEQ t p u ->observer p=true ->FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\YaJ(w2n out+40)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YcEp(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out&last&Out&Last&Lo&End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_scratch_checks as(Closed&Safe&Ex&Pure&Marks&Writes).
split;[rewrite(proj2(Yal _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(Ynf YEQ _(w2n out+40)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End Qjg.
Module QdD.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QGs.
Definition YcEt(p:prog 64):=transaction_array_mark p||match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_host_input")||bool_decide(f=strlit "nodedb_build")|_=>false end.
Definition YGR(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit["mem_init";"sha256_init";"keccak_init";"ssz_init";"alloc";"trap_with";"mpt_init";"memzero";"memcpy";"keccak256";"keccak_absorb_block";"keccak_f1600"]).
Example witness_observer_checked:List.forallb(YaG YcEt YGR)(functions guestAst)=true/\
List.forallb(YaG YcEt writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcEu {F} a b(s u:state 64 F)p:code s=Yh ->excludes_site YcEt YGR a=true ->YcEt p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 witness_observer_checked)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Definition YcC {F}(start:state 64 F):=List.fold_left(fun s p=>snd(evaluate(p,s)))[Yf3;Ymr;YmX;mpt_ssz_start;YCX]
(set_locals FEMPTY(dec_clock start)).
Theorem YcEv {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcEt p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcEu Yf3 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcEu Ymr _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcEu YmX _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcEu mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcEu YCX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcEs d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcEt(proj2 witness_observer_checked)p u T5 Mark)as(Val&Span).
exists out;split;[|auto].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QdD.
Module QL4.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD QGO Qan Qcd.
Example setter_scratch_checks:List.forallb(YaG setter_site YGR)(functions guestAst)=true/\
List.forallb(YaG setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcEw {F} a b(s u:state 64 F)p:code s=Yh ->excludes_site setter_site YGR a=true ->setter_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 setter_scratch_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcEx {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached QG.entry_call start p u ->Yb5 u Yc9 Yc8 YG/\exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcEw Yf3 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcEw Ymr _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcEw YmX _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcEw mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcEw YCX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcEs d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable setter_site(proj2 setter_scratch_checks)p u T5 Mark)as(Val&Span).
split;[exact(Y7u entry a b c M0 Base Mem Sha Sponge p u T3)|exists out;split;[|auto]].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QL4.
Module QMc.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs QaKN QzY QaKO QWH QaKQ QC6 Qbb Qad QaB Qa7r QIs QaKR Qri.
Lemma YcEy {F} (s t:state 64 F)src size dest n dst floor:code s=Yh ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(YcDb src size dest,s)=(None,t) ->YdH s t(w2n dst)(2*w2n n).
Proof.
intros C N D Fit Room Limit Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as<-|discriminate].
assert(Decl:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst/\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out&Count);exact(proj2(YaGO entry z dst n ret Out Count Fit ltac:(lia)Body)).
Qed.
Theorem YcEz {F} (s t:state 64 F)hp n hashed key src ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->evaluate(YcDf hashed key src,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n hp)(2*key_words hashed n).
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in*;set(bytes:=2*count)in*.
destruct(YcDg s hashed n L)as(_&Size);destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u&Args&Look&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as<-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yew in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(YdU _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&Room&Cap& -> &AllocMem&G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp/\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&Le);destruct(YcDg entry hashed n Le)as(Count&_).
destruct(YaD(YcDb src(YcDd hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y&Call&End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
pose proof(YcEy entry y src _(Var Local key)(n2w count)hp(w2n(Yab hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as DiffMem.
apply return_state in End;subst u;intros a Outside;change(memory y a=memory s a);rewrite DiffMem.
- change(memory z a=memory s a);rewrite AllocMem;reflexivity.
- rewrite W;exact Outside.
Qed.
End QMc.
Module QMd.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Import alignment.
Import Qa9C Qa9E QaP QeA Qa8n.
Import HostMemory.
Import SourceSemantics.
Import Qa8Z QaS Qf4 QaDQ QaDR QaDZ QaDa QaDW QaDX QaDb Qa8q QaDc Qa8a QaDY QoC.
Import QaCu Qw0 Qa8v Qa8u Qa8n Qa8m.
Import QDV.
Import list.
Import QIr QaCu QaDQ Qa9E QaKG Qw0 Qa8m QaKH QaKJ.
Import QaKK QRn QaKL QaKM Qan Qqs QaKN QzY QaKO QWH QaKQ QC6 Qbb Qad QaB QaKR Qa7r.
Import QIs ProtectedGlobal Qa2 QDV.
Import QJt QMc QaP Q4g QfH Qcd QeA.
Theorem YcF0 {F}(s t:state 64 F)hp n ret st pad frontier out frame:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->Yb5 s st pad frontier ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+32<=dimword 64 ->(forall a,cells frame a ->w2n a+8<=w2n hp) ->Yx3 frame st pad out ->holds frame(memory s) ->evaluate(Yi guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Code Hp Lim N Fit(St&Pad&As&Ap&Rst&Rpad)Output Room Protect HashOK Own Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YcDj)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq YcDk YcDl,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya3 _ _ _ _ Secure)as(z&Hash&Rest);exfalso;exact(YcDn z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaD YcDk _ s t ret eq_refl Secure)as(z&Hash&Enc).
pose proof(YbI _ _(Ybx _ 16)YcDk key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybi _ YcDk eq_refl s z None Hash Logic.I);exact N).
assert(OwnZ:holds frame(memory z)).
{ apply(Ybmo s z(Var Local(strlit "key"))(Var Local(strlit "klen"))(Var Global(strlit "mpt_hash_scratch"))st pad out n Code St Pad Output N As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)Room Hash);assumption. }
pose proof(YcEz z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Diff.
apply(YbIJ z t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact OwnZ].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YcEz s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Diff.
apply(YbIJ s t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact Own].
Qed.
End QMd.
Module Q3M.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Definition YK5(key:word 64)(count:N):footprint:=fun a=>exists i,i<count/\a=byte_align(key+n2w i)%w.
Definition YcF1(domain:word 64->Prop)(endian:bool)(key:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=YK5 key count;holds:=fun m=>forall i,i<count ->exists w,mem_load_byte m domain endian(key+n2w i)%w=Some w/\w2n w<16|}.
intros m m' Same Bytes i In;destruct(Bytes i In)as(w&Word&Small).
exists w;split;[unfold mem_load_byte;rewrite(Same _(ex_intro _ i(conj In eq_refl)));exact Word|exact Small].
Defined.
Theorem YcF2 {F}(s t:state 64 F)p out key len floor writes:evaluate(p,s)=(out,t) ->Yx9 s key len floor ->YvQ writes(memory s)(memory t) ->Yin(YK5 key(w2n len))writes ->Yx9 t key len floor.
Proof.
intros E(Fit&Bytes)Stores Sep;split;[exact Fit|].
pose proof(Y3k(YcF1(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Stores Sep Bytes)as Framed.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
intros i In;destruct(Framed i In)as(w&Word&Small);exists w;split;[unfold Yhv;rewrite Dom,Be;exact Word|exact Small].
Qed.
Lemma YcF3(key len:word 64)floor a:w2n key+w2n len<=floor ->floor<dimword 64 ->YK5 key(w2n len)a ->w2n a<floor.
Proof.
intros Fit Cap(i&B& ->);unfold byte_align;rewrite w2n_align;change(w2n(key+n2w i)%w/8*8<floor).
rewrite Yq by lia;pose proof(N.mul_div_le(w2n key+i)8 ltac:(lia));nia.
Qed.
End Q3M.
Module QLy.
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
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV.
Import Parameters.
Import Qnw Qg5 QeY QaL QaDg QaK1 QaDe QaP Qjy.
Import extra.
Import QaKE Qa5 QGr Qub Qiy Q3M QC6.
Theorem YcF4 {F} ext(s t:state 64 F)fp sp parent:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->push_locals s ext ->evaluate(Ys3 ext,s)=(None,t) ->YvQ(fun a=>w2n fp<=w2n a)(memory s)(memory t).
Proof.
intros C Sp Fp Range Top Fields E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YzS in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yqi(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(Y8l ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Y8l ext<>key ->Ya s key w ->Ya entry key w)by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(Par:Ya entry YbL parent)by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]Fs];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct Fs as(seg&len&S&L);exists seg,len;split|destruct Fs as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(Yb8Z ext entry u q parent Q Par Inputs Fill)as(ws& (_&_&_&Effect) &Off).
intros a Below;change(memory u a=memory s a);rewrite Effect.
assert(Old:memory entry a=memory s a)by(change(memory z a=memory s a);rewrite Mem;reflexivity).
clear Effect;rewrite Old;generalize(memory s a);induction Off as[|[i w]rest Bound Others IH];intros old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|];[|reflexivity].
subst a;cbn[fst]in Bound;rewrite Yq in Below by(pose proof(w2n_lt sp);lia);lia.
Qed.
Theorem YcF5 {F} ext(s t:state 64 F)fp sp parent key len floor:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->push_locals s ext ->evaluate(Ys3 ext,s)=(None,t) ->floor<=w2n fp ->Yx9 s key len floor ->Yx9 t key len floor.
Proof.
intros C Sp Fp Order Top Inputs E Ceiling Slice.
eapply(YcF2 s t _ _ key len floor _ E Slice(YcF4 ext s t fp sp parent C Sp Fp Order Top Inputs E)).
intros a Read;pose proof(YcF3 key len floor a(proj1 Slice)ltac:(pose proof(w2n_lt fp);lia)Read);lia.
Qed.
End QLy.
Module QaKV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO.
Definition YcF6:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]).
Lemma YcF7 {F}(s:state 64 F)node idx v:Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->eval s YcF6=Some v ->v=ValWord(Ynn(memory s)node(w2n idx)).
Proof.
intros Nn Ix;set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qw0.slot_address node(w2n idx)))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nn,Ix.
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(Qw0.slot_address node(w2n idx)))).
rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(Ynn(memory s)node(w2n idx)));cbn[eval];rewrite A;unfold Ynn.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YcF8 {F}(s t:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(Yb8M(strlit "fr2"),s)=(None,t) ->Ya t(strlit "node")(Ynn(memory t)node(w2n idx)).
Proof.
intros Q Par Nn Ix Run.
destruct(Yb8N s q _ _ s t(Yb8R s q parent node idx Q Par Nn Ix)eq_refl Run)as(u&Loc&_&_&Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya3 _ _ _ _ Tail)as(m&Top&More);destruct(Ya3 _ _ _ _ More)as(z&AssignNode&Rest).
destruct(YcY _ _ _ _ Top)as(top&ReadTop& ->).
destruct(YcY _ _ _ _ AssignNode)as(v&Read& ->).
assert(N':Ya(set_var YbL top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
assert(I':Ya(set_var YbL top u)(strlit "idx")idx)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "idx")=Some(ValWord idx));rewrite Loc;exact Ix).
pose proof(YcF7 _ _ _ _ N' I' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(Yb8S p eq_refl st t Rest)as Obs;unfold Ya;rewrite(Ybi(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcF9 {F}(s t:state 64 F)node idx parent sp fp:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->w2n node+176<=w2n fp ->evaluate(Ys3 false,s)=(None,t) ->Ya t(strlit "node")(Ynn(memory s)node(w2n idx)).
Proof.
intros C Sp Fp Order Top Nn Ix I16 Room E.
assert(Fields:Qfz.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YcF4 false s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(Qw0.slot_address node(w2n idx))<w2n fp).
{ unfold Qw0.slot_address;rewrite Yq by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:Ynn(memory t)node(w2n idx)=Ynn(memory s)node(w2n idx))by(unfold Ynn;rewrite Frame by lia;reflexivity).
rewrite<-Cell.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YzS in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Space& -> &Mem&Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply YcI;[discriminate|].
eapply(YcF8 entry u(Yqi(n2w 40)p)parent node idx);[| | | |exact Fill];unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Ix].
Qed.
End QaKV.
Module Q1r.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi.
Definition YcFA:list(word64*field_source):=
[(n2w 0,field_literal(n2w 2));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "child"))].
Lemma YcFB {F} (s t:state 64 F)base nib nlen child ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(YaAN guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 2) /\ memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)YcFA ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKV(strlit "nd")YcFA s t base ret Base V Run)as W.
unfold Ya in*.
split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcFA YbKT field_value]in W;rewrite Nib,Nlen,Ch in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Import QaDQ Qa9E Qa8n.
Import SourceSemantics.
End Q1r.
Module QVf.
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
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qab QaKS QaQ QaW Qd4 QcK Qay QqT QHP QcP Qcl Qa7v.
Definition YcFC(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")|_=>false end.
Example node_alloc_writers_exclusion:forallb(YaG YcFC writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example node_alloc_init_exclusion:forallb(YaG YcFC Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YTY {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YcFC p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU YcFC Yjn node_alloc_init_exclusion Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:Ygg a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YUe YnL a 0)by(apply(Yb2I YnL a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YnL a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcw YnL a 0 C B Rel YcFC node_alloc_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Import Qdr QaKP Q1r.
End QVf.
Module QpC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Definition YgI(live:word 64->Prop)(x:word 64):=x=n2w 0 \/live x.
Definition YcFD(limit:N)(m:word 64->word_lab 64)(live:word 64->Prop):=forall node,live node ->let tag:=theWord(m node)in w2n node+32<=limit/\
(tag=n2w 2 ->w2n node+56<=limit/\YgI live(theWord(m(node+n2w 48)%w))) /\
(tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->w2n node+176<=limit/\
forall i,i<16 ->YgI live(Ynn m node i)).
Definition YcFE:=YcFD scratchStart.
Lemma YcFF m live lo hi:lo<=hi ->YcFD lo m live ->YcFD hi m live.
Proof.
intros Le Old node In;destruct(Old _ In)as(Header&Ext&Branch);split;[lia|split].
- intro Tag;destruct(Ext Tag)as(R&Ch);split;[lia|exact Ch].
- intros A B C;destruct(Branch A B C)as(R&Ch);split;[lia|exact Ch].
Qed.
Definition YcFG(m m':word 64->word_lab 64):=forall a,w2n a<scratchStart ->m' a=m a \/m' a=panSem.Word(n2w 0).
Lemma YcFH(m m':word 64->word_lab 64)live a:YcFG m m' ->w2n a<scratchStart ->YgI live(theWord(m a)) ->YgI live(theWord(m' a)).
Proof. intros Changes Low Valid;destruct(Changes a Low)as[->| ->];[exact Valid|left;reflexivity]. Qed.
Lemma YcFI m m' live:YcFG m m' ->YcFE m live ->YcFE m' live.
Proof.
intros Ch Old node In;destruct(Old node In)as(Room&Ext&Branch);split;[exact Room|].
destruct(Ch node ltac:(lia))as[Tag|Zero].
- rewrite Tag;split.
+intro E;destruct(Ext E)as(B&Child);split;[exact B|].
apply(YcFH m m' _ _ Ch);[assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia|exact Child].
+intros N0 N1 N2;destruct(Branch N0 N1 N2)as(B&Kids);split;[exact B|intros i I16].
unfold Ynn;apply(YcFH m m' _ _ Ch);[|exact(Kids i I16)].
unfold Qw0.slot_address;assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite Zero;cbn[theWord];split;[discriminate|intro Bad;contradiction].
Qed.
Theorem YcFJ {F}(s t:state 64 F)live node idx parent sp fp:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->YcFE(memory s)live ->live node ->let tag:=theWord(memory s node)in tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->evaluate(Ys3 false,s)=(None,t) ->YcFE(memory t)live/\
exists child,Ya t(strlit "node")child/\YgI live child.
Proof.
intros C Sp Fp(Base&Order)Top Nn Ix I16 Closed Live tag N0 N1 N2 Run.
destruct(Closed node Live)as(_&_&Branch);destruct(Branch N0 N1 N2)as(Room&Children).
assert(Fields:Qfz.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YcF4 false s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply YcFI;[|exact Closed]|exists(Ynn(memory s)node(w2n idx));split].
- intros a Low;left;apply Frame;lia.
- exact(YcF9 s t node idx parent sp fp C Sp Fp Order Top Nn Ix I16 ltac:(lia)Run).
- exact(Children _ I16).
Qed.
End QpC.
Module Q1G.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Import Qab QpC Qdr QaKP Qaw Q1r.
Lemma YcFK live(fresh x:word 64):YgI live x ->YgI(fun a=>live a \/a=fresh)x.
Proof. unfold YgI;tauto. Qed.
End Q1G.
Module Qrr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Import QpC Qdr QaKP Q1r Qab Q1G Qaw Qah QeM QrQ QaP.
Definition YcFL:list(word64*field_source):=[(n2w 0,field_local(strlit "root_node"));(n2w 8,field_local(strlit "secured"))].
Definition Y80(base root secured:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=base \/a=(base+n2w 8)%w;holds:=fun m=>m base=panSem.Word root/\m(base+n2w 8)%w=panSem.Word secured|}.
intros m m' Same(R&S);rewrite(Same _(or_introl eq_refl)),(Same _(or_intror eq_refl));auto.
Defined.
Lemma YcFM {F}(s t:state 64 F)base root sec ret:Ya s(strlit "m")base ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->evaluate(YaAN guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->holds(Y80 base root sec)(memory t).
Proof.
intros M R S Run.
assert(V:forall off f,List.In(off,f)YcFL ->exists v,field_value s f=Some(Val v)).
{ intros off f[H|[H|[]]];injection H as<- <-;cbn[field_value];eexists;eassumption. }
pose proof(YbKV(strlit "m")YcFL s t base ret M V Run)as W.
unfold Ya in R,S;split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcFL YbKT field_value]in W;rewrite R,S in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YcFN {F}(s t:state 64 F)base root sec ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->evaluate(Yi guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->Y1s s t base 16 ret/\holds(Y80 base root sec)(memory t).
Proof.
intros C Hp Lim Root Sec Run;split.
- apply(YaAM(strlit "m")[strlit "root_node";strlit "secured"]16(YaAN guestFn_mpt_new));
[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity|exact C|exact Hp|exact Lim|intros k[<-|[<-|[]]];eexists;eassumption|exact Run].
- destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 16)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 16:word64)))(strlit "n")=Some(ValWord(n2w 16:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(ptr&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
apply(YcFM entry u base root sec ret);[| | |exact Tail];unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qrr.
Module Quy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Import QpC Qdr QaKP Q1r Qab Q1G Qaw Qah QeM QrQ QaP Qrr.
Definition YcFO(base:word 64)(live:word 64->Prop)(a:word 64):=w2n a+8<=w2n base/\exists node,live node/\(a=node \/a=(node+n2w 48)%w \/exists i,i<16/\a=Qw0.slot_address node i).
Definition YcFP(base:word 64)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YcFO base live;holds:=fun m=>YcFD(w2n base)m live|}.
intros m m' Same Closed node In;destruct(Closed node In)as(Room&Ext&Branch).
assert(Tag:m' node=m node)by(apply Same;split;[lia|exists node;tauto]).
rewrite Tag;split;[exact Room|split].
- intro Kind;destruct(Ext Kind)as(Fit&Child);split;[exact Fit|].
assert(S:m'(node+n2w 48)%w=m(node+n2w 48)%w).
{ apply Same;split;[rewrite Yq by(pose proof(w2n_lt base);lia);lia|exists node;tauto]. } now rewrite S.
- intros N0 N1 N2;destruct(Branch N0 N1 N2)as(Fit&Children);split;[exact Fit|intros i I16].
unfold Ynn;rewrite Same;[exact(Children i I16)|split].
+unfold Qw0.slot_address;rewrite Yq by(pose proof(w2n_lt base);lia);lia.
+exists node;split;[exact In|right;right;exists i;auto].
Defined.
End Quy.
Module QFB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy.
Definition Y2n:=match setter_body with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcFQ:=match Y2n with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Lemma YcFR {F}(s:state 64 F)v:eval s YcFQ=Some v ->exists handle root,Ya s(strlit "m")handle/\memory s handle=Word root/\v=ValWord root.
Proof.
cbn[YcFQ Y2n setter_body Yi guestFn_mpt_set body eval OPT_MMAP].
destruct(FLOOKUP(locals s)(strlit "m"))as[[[m]| |]|]eqn:M;try discriminate.
change((if classical_dec(memaddrs s(m+(n2w 0+n2w 0))%w)then Some(Val(memory s(m+(n2w 0+n2w 0))%w))else None)=Some v ->exists handle root,Ya s(strlit "m")handle/\memory s handle=Word root/\v=ValWord root).
rewrite !(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate;destruct(memory s m)as[root]eqn:R.
intros[= <-];exists m,root;unfold Ya;auto.
Qed.
Lemma YcFS {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start YBy s ->exists before handle root,reached QG.entry_call start Y2n before/\
Ya before(strlit "m")handle/\memory before handle=Word root/\memory s=memory before/\Ya s(strlit "root")root.
Proof.
intros C At;assert(Route:unique_route[declaration_tail;seq_first;conditional_yes](YcEG(strlit "_mpt_delete_node"))Y2n YBy)by(exact(proj2 delete_arm_origin)).
destruct(YeG _ _ _ _ _ _ Route C At)as(st&Seen&p&st1& [= <-] &Decl&p2&st2& [= <-] &SeqEdge&p3&st3& [= <-] &Cond&_& <-).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:match goal with Read:eval ?before(panLang.Load _ _)=Some ?v|- _=>destruct(YcFR before v Read)as(handle&root&Handle&Rd& ->)end.
all:eexists;exists handle,root;split;[exact Seen|split;[exact Handle|split;[exact Rd|split;[reflexivity|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QFB.
Module QCh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Definition Ygy(out:word 64):=N.max(w2n YG)(w2n out+40).
Lemma YcFT frame out:
(forall a,cells frame a ->Ygy out<=w2n a) ->Yx3 frame Yc9 Yc8 out.
Proof.
intros Above;unfold Yx3,Yin,YnF;repeat split;intros a Read[Touch _];specialize(Above a Read);unfold Ygy in Above;change(w2n YG)with 2701132496 in Above;change(w2n Yc9)with 2701132160 in*;change(w2n Yc8)with 2701132360 in*;lia.
Qed.
Lemma YcFU handle root sec hp out:w2n handle+16<=w2n hp ->Ygy out<=w2n handle ->owned_below(Y80 handle root sec)hp/\Yx3(Y80 handle root sec)Yc9 Yc8 out.
Proof.
intros Fit Low;pose proof(w2n_lt hp)as Cap;split.
- intros a[->| ->];[lia|rewrite Yq by lia;lia].
- apply YcFT;intros a[->| ->];[lia|rewrite Yq by lia;lia].
Qed.
Lemma YcFV {F}(s:state 64 F)hp live out:w2n hp<=w2n Yz ->YcFD(w2n hp)(memory s)live ->
(forall n,live n ->Ygy out<=w2n n) ->owned_below(YcFP hp live)hp/\Yx3(YcFP hp live)Yc9 Yc8 out.
Proof.
intros Lim Closed Above;split;[intros a[B _];exact B|apply YcFT].
intros a(End&node&In& [->|[->|(i&I& ->)]]);specialize(Above node In);try exact Above;destruct(Closed node In)as(Header&_);assert(Cap:w2n Yz+176<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- unfold Qw0.slot_address;rewrite Yq by lia;lia.
Qed.
End QCh.
Module QaKW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QFB.
Lemma YcFW {F}(s:state 64 F)ls rt root:code s=Yh ->YcEJ s ->Ya s(strlit "root")root ->QJ.entry_call s(strlit "_mpt_delete_node")Y5k Y5l ls rt ->Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros C(key&len&floor&Pair&Slice)Root(vs&Args&Look&Tick).
cbn[Y5k OPT_MMAP eval]in Args;rewrite Pair in Args.
rewrite Root in Args.
change(Some[ValWord root;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YcFX {F}(s t:state 64 F)root:code s=Yh ->Ya s(strlit "node")root ->follows_route YcEO Y5l s YcEN t ->memory t=memory s/\Ya t(strlit "node")root.
Proof.
intros C Root Path.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &D1&p3&st3& [= <-] &D2&p4&st4& [= <-] &SeqEdge&_& <-).
destruct(Yma _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "scratch_mark")=Some([],(Yi guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Root].
Qed.
Lemma YcFY {F}(s:state 64 F)args ls rt root:YN YcEN(strlit "_mpt_delete_node_body")args ->code s=Yh ->YcES s ->Ya s(strlit "node")root ->QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yi guestFn__mpt_delete_node_body)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros(_& <-)C(key&len&floor&K&L&Lv&Slice)Root(vs&Args&Look&Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
rewrite Root in Args.
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "_mpt_delete_node_body")=Some(YNH,(Yi guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[YNH set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YcFZ {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn__mpt_delete_node_body)en ->exists before handle root,reached QG.entry_call start Y2n before/\
Ya before(strlit "m")handle/\memory before handle=Word root/\memory en=memory before/\Ya en(strlit "node")root.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YcEM _ _ _(Yi guestFn__mpt_delete_node_body)start en body_single_call eq_refl C At)as(s&args&ls&rt&Site&Call&Enter& ->).
destruct(YeG _ _ _ _ _ _ body_call_route C Site)as(w&Wrapper&Route).
pose proof(YP _ _ C _ _ Wrapper)as Cw.
pose proof(YcEU start w C(fun st=>YcEd start st M Base)Wrapper)as Key.
destruct(YcEM _ _ _ Y5l start w wrapper_single_call eq_refl C Wrapper)as(st&ar&ls0&rt0&Del& (_&A) &Pass& ->).
change(Y5k=ar)in A;subst ar.
destruct(YcFS start st C Del)as(before&handle&root&Seen&H&Cell&Mem&R).
pose proof(YcFW st ls0 rt0 root(YP _ _ C _ _ Del)(YcEd start st M Base Del)R Pass)as W.
destruct(YcFX _ _ root Cw W Route)as(Ms&Nn).
exists before,handle,root;split;[exact Seen|split;[exact H|split;[exact Cell|split]]].
- change(memory s=memory before);rewrite Ms;exact Mem.
- exact(YcFY _ _ _ _ root Call(YP _ _ C _ _ Site)(YcEV _ _ Cw Key Route)Nn Enter).
Qed.
End QaKW.
Module QrF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QCh QaKW.
Definition YcFa {F}(s:state 64 F):=exists hp handle root sec live out,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\Ya s(strlit "m")handle/\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp/\Ygy out<=w2n handle/\
(forall n,live n ->Ygy out<=w2n n) /\holds(Y80 handle root sec)(memory s) /\
YcFD(w2n hp)(memory s)live/\YgI live root.
Definition YcFb:=YNY[declaration_tail;seq_first;conditional_yes](YcEG(strlit "_mpt_delete_node")).
Example setter_binding_path:unique_route[binding_tail]YcFb setter_body Y2n.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcFc {F}(start before:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YcFa st) ->reached QG.entry_call start Y2n before ->exists handle root live,Ya before(strlit "m")handle/\memory before handle=Word root/\
YcFE(memory before)live/\YgI live root.
Proof.
intros M B Input At;destruct(YeG _ _ _ _ _ _ setter_binding_path(proj1 M)At)as(st&Site&p&u& [= <-] &Edge&_& <-).
destruct(Input st Site)as(hp&handle&root&sec&live&out&Hp&Hm&Out&Room&Low&Nodes&Handle&Closed&Valid).
destruct(YcEc start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcEx start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yh(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yi guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcF0 entry z hp n val Yc9 Yc8 YG out)as Transfer.
destruct(YcFU handle root sec hp out Room Low)as(Fh&Ph).
destruct(YcFV st hp live out Lim Closed Nodes)as(Ft&Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Closed Exec)as TreeZ.
exists handle,root,live;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
split;[exact(proj1 HandZ)|split;[apply(YcFF _ _(w2n hp)scratchStart Lim TreeZ)|exact Valid]].
Qed.
Theorem YcFd {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YcFa st) ->reached QG.entry_call start(Yi guestFn__mpt_delete_node_body)en ->exists root live,Ya en(strlit "node")root/\YcFE(memory en)live/\YgI live root.
Proof.
intros M B Input At;destruct(YcFZ start en M B At)as(st&h&root&Site&H&Cell&Mem&Node).
destruct(YcFc start st M B Input Site)as(handle&r&live&H0&Cell0&Closed&Valid).
unfold Ya in H0;rewrite H in H0;injection H0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
exists root,live;rewrite Mem;auto.
Qed.
End QrF.
Module QaKX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO.
Definition YcFe:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]).
Lemma YcFf {F}(s:state 64 F)node v:Ya s(strlit "node")node ->eval s YcFe=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w)).
Proof.
intro Nn;unfold YcFe;cbn[eval extra.OPT_MMAP];rewrite Nn.
change((if classical_dec(memaddrs s(node+(n2w 48+n2w 0))%w)then Some(Val(memory s(node+(n2w 48+n2w 0))%w))else None)=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w))).
rewrite(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YcFg {F}(s t:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Yb8M(strlit "fr"),s)=(None,t) ->Ya t(strlit "node")(theWord(memory t(node+n2w 48)%w)).
Proof.
intros Q Par Nn Seg Len Run.
destruct(Yb8N s q _ _ s t(Yb8Q s q parent node seg len Q Par Nn Seg Len)eq_refl Run)as(u&Loc&_&_&Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya3 _ _ _ _ Tail)as(m&Top&More);destruct(Ya3 _ _ _ _ More)as(z&AssignNode&Rest).
destruct(YcY _ _ _ _ Top)as(top&ReadTop& ->).
destruct(YcY _ _ _ _ AssignNode)as(v&Read& ->).
assert(N':Ya(set_var YbL top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
pose proof(YcFf _ _ _ N' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(Yb8S p eq_refl st t Rest)as Obs;unfold Ya;rewrite(Ybi(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcFh {F}(s t:state 64 F)node seg len parent sp fp:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->w2n node+56<=w2n fp ->evaluate(Ys3 true,s)=(None,t) ->Ya t(strlit "node")(theWord(memory s(node+n2w 48)%w)).
Proof.
intros C Sp Fp Order Top Nn Seg Len Room E.
assert(Fields:Qfz.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YcF4 true s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(node+n2w 48)%w<w2n fp).
{ rewrite Yq by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:theWord(memory t(node+n2w 48)%w)=theWord(memory s(node+n2w 48)%w))by(rewrite Frame by lia;reflexivity).
rewrite<-Cell.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YzS in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Space& -> &Mem&Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply YcI;[discriminate|].
eapply(YcFg entry u(Yqi(n2w 40)p)parent node seg len);[| | | | |exact Fill];unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Seg|exact Len].
Qed.
End QaKX.
Module QaKY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ.
Import byte.
Import QIr QDV.
Lemma YcFi(addr:word 64)big:get_byte addr(n2w 0)big=n2w 0.
Proof.
unfold get_byte,byte_index;change(dimindex 64/8)with 8.
assert(B:w2n addr mod 8<8)by(apply N.mod_lt;lia).
remember(w2n addr mod 8)as j;assert(E:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
destruct E as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];destruct big;reflexivity.
Qed.
Theorem YcFj {F}(s t:state 64 F)p out key len floor:evaluate(p,s)=(out,t) ->(forall a,memory t a=memory s a \/memory t a=Word(n2w 0)) ->Yx9 s key len floor ->Yx9 t key len floor.
Proof.
intros E Change(Fit&Bytes);split;[exact Fit|];intros i In.
destruct(Bytes i In)as(w&Read&Small).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&End&_).
unfold YboC,Yhv,mem_load_byte in*;rewrite Dom,End.
set(addr:=(key+n2w i)%w)in*;destruct(Change(byte_align addr))as[->| ->].
- exists w;auto.
- destruct(memory s(byte_align addr));destruct(classical_dec _)eqn:Check;try discriminate Read.
rewrite YcFi;exists(n2w 0);split;[reflexivity|vm_compute;reflexivity].
Qed.
Theorem YcFk {F}(s t:state 64 F)node key len floor:code s=Yh ->Ya s(strlit "node")node ->evaluate(YXX,s)=(None,t) ->Yx9 s key len floor ->Yx9 t key len floor.
Proof.
intros C Nn E Slice;destruct(Ybi5 _ _ _ C Nn E)as(_&Effect).
apply(YcFj s t _ _ key len floor E);[intro a;rewrite Effect;destruct(decide _);auto|exact Slice].
Qed.
End QaKY.
Module QMx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Import QpC QaKX QaKY.
Theorem YcFl {F}(s t:state 64 F)live node:code s=Yh ->Ya s(strlit "node")node ->evaluate(YXX,s)=(None,t) ->YcFE(memory s)live ->YcFE(memory t)live.
Proof.
intros C Nn Run Closed;eapply YcFI;[|exact Closed].
destruct(Ybi5 _ _ _ C Nn Run)as(_&Changes);intros a Low;rewrite Changes;destruct(decide _);auto.
Qed.
Theorem YcFm {F}(s t:state 64 F)live node seg len parent sp fp:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->Ya s YbL parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->YcFE(memory s)live ->live node ->theWord(memory s node)=n2w 2 ->evaluate(Ys3 true,s)=(None,t) ->YcFE(memory t)live/\
exists child,Ya t(strlit "node")child/\YgI live child.
Proof.
intros C Sp Fp(Base&Order)Top Nn Seg Len Closed Live Tag Run.
destruct(Closed node Live)as(_&Ext&_);destruct(Ext Tag)as(Room&Child).
assert(Fields:Qfz.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YcF4 true s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply YcFI;[|exact Closed]|exists(theWord(memory s(node+n2w 48)%w));split].
- intros a Low;left;apply Frame;lia.
- exact(YcFh s t node seg len parent sp fp C Sp Fp Order Top Nn Seg Len ltac:(lia)Run).
- exact Child.
Qed.
End QMx.
Module Qt9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM QHP Qjb Qao QlB.
Definition YLR:=While Ye3 Yi8.
Definition YcFn:=match Yi guestFn__mpt_delete_node_body with Dec _ _ _(Dec _ _ _(Dec _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcFo(p:prog 64):=match p with Seq(Assign Local k _) (If _(Assign Local r _) (Dec name _ _ _))=>bool_decide(k=strlit "go") &&bool_decide(r=strlit "res") &&bool_decide(name=strlit "k")|_=>false end.
Definition YcFp(p:prog 64):=match p with While _ b=>YcFo b|_=>false end.
Definition YcFq(p:prog 64):=match p with Seq a _=>YcFp a|_=>false end.
Example erase_loop_origins:YzL YcFp(Yi4 YcFp)YlH/\
YeY(Yi4 YcFp)QG.entry_call=[YcFn;YLR] /\
unique_route[declaration_tail;declaration_tail;declaration_tail]YcFq(Yi guestFn__mpt_delete_node_body)YcFn.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcFr {F}(s:state 64 F):=exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<=w2n len.
Theorem YcFs {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YLR s ->YcFr s.
Proof.
intros M Base Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Yf2 _ _ _ D P QG.entry_call start s YLR(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct(YcEf start en M Base Entry)as(key&len&floor&K&L&Lv&_).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists key,len,(n2w 0);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact K|split;[exact L|split;[exact Lv|apply N.le_0_l]]].
- inversion Edge;subst.
assert(Run:evaluate(Yi8,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yi8 eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as Time.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(key&len&level&K&L&Lv&Bound).
assert(Row:reached QG.entry_call start Yi8(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
destruct(YcEi start(proj1 M) (dec_clock before)s key len level Row ltac:(intros j H;contradiction)K L Lv Bound Run)as(j&J&Cap).
exists key,len,j;split;[unfold Ya;rewrite(Ybi(strlit "key")Yi8 eq_refl _ _ _ Run I);exact K|].
split;[unfold Ya;rewrite(Ybi(strlit "klen")Yi8 eq_refl _ _ _ Run I);exact L|exact(conj J Cap)].
Qed.
End Qt9.
Module QMz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau Qfz QfT QaC QaO QLy Qub QbH QvU.
Import ProtectedGlobal Qa2 QaY Qiy.
Import alignment.
Definition YcFt {F}(s:state 64 F)fs:=exists hp fp sp res,YaK s hp fp sp/\Ybz hp fp sp/\Ya s YbL(YEy fs) /\Ya s(strlit "res")res/\
deletion_stack(memory s)(w2n sp)fs/\YcD6(memory s)scratchStart fs.
Lemma YcFu {F}(s:state 64 F)fs:YcFt s fs ->YcDC s fs scratchStart.
Proof.
intros(hp&fp&sp&res&P&O&T&R&Chain&Layout);exists hp,fp,sp,(w2n sp),res.
split;[exact P|split;[exact O|]];destruct O as(_&_&Lo&Ord&_);auto 8.
Qed.
Lemma YcFv {F}(s:state 64 F):Y8 s ->YcFt(delete_start s)[].
Proof.
intros(hp&fp&sp&P&O);exists hp,fp,sp,(n2w 0);split;[exact P|split;[exact O|]].
split;[reflexivity|split;[reflexivity|split;[exact Logic.I|constructor]]].
Qed.
Lemma YcFw {F} ext(s t:state 64 F)sp q:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) ->evaluate(Ys3 ext,s)=(None,t) ->aligned 3 q.
Proof.
intros C Sp Final Run;destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YzS in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyZ(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&Fr&Above&Room& -> &Mem&G).
lazymatch type of Fill with evaluate(?b,?entry)=_=>pose proof(YbI _ _(Ybx(strlit "scratch_ptr")0)b ltac:(destruct ext;reflexivity)entry u None(eq_trans Cz C)Fill)as Same end.
change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite Same in Final;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite G,FLOOKUP_UPDATE in Final;injection Final as<-.
unfold Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
Qed.
Lemma YcFx {F} ext(s t:state 64 F)fs:mapped s ->YcFt s fs ->YcD4 s ext scratchStart ->evaluate(Ys3 ext,s)=(None,t) ->exists q,YcFt t(q::fs).
Proof.
intros M(hp&fp&sp&res&P&O&Top&Res&Chain&Layout)Input Run.
assert(A:Y8 s)by(exists hp,fp,sp;auto).
destruct P as(Hp&Fp&Sp);pose proof O as(_&_&Lower&Order&_).
assert(Positive:0<w2n fp)by(change(2952790016<=w2n fp)in Lower;lia).
destruct(YcD8 ext s t sp fp fs scratchStart(proj1 M)Sp Fp ltac:(lia)Top Chain Layout Input Run)as(q&T&G&B&Room&Ch&La).
assert(Al:aligned 3 q)by(eapply(YcFw ext s t sp q(proj1 M)Sp);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Run]).
assert(NewOrder:Ybz hp fp q).
{ destruct O as(Lo&Hi&Floor&Le&Cap&Ah&Af&As);unfold Ybz;repeat split;try assumption;lia. }
exists q,hp,fp,q,res;split;[unfold YaK;rewrite G,!FLOOKUP_UPDATE;auto|split;[exact NewOrder|split;[exact T|split;[|exact(conj Ch La)]]]].
unfold Ya;rewrite(Ybi(strlit "res")(Ys3 ext)ltac:(destruct ext;reflexivity)_ _ _ Run I);exact Res.
Qed.
End QMz.
Module QaKZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QaL QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Lemma YcFy {F}(s t:state 64 F)fs:YcFt s fs ->globals t=globals s ->FLOOKUP(locals t)YbL=FLOOKUP(locals s)YbL ->FLOOKUP(locals t)(strlit "res")=FLOOKUP(locals s)(strlit "res") ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YcFt t fs.
Proof.
intros(hp&fp&sp&res&P&O&Top&Res&Ch&La)Gl T R High.
pose proof O as(_&_&Floor&Ord&_);exists hp,fp,sp,res;split;[unfold YaK;rewrite Gl;exact P|split;[exact O|]].
unfold Ya;rewrite T,R;split;[exact Top|split;[exact Res|split]].
- apply(Yb8X _ _ _ _ Ch);intros;apply High;lia.
- apply(YcD7 _ _ _ _ _ Ch La);intros;apply High;lia.
Qed.
Lemma YcFz {F}(s t:state 64 F)fs node:code s=Yh ->Ya s(strlit "node")node ->w2n node+32<=scratchStart ->YcFt s fs ->evaluate(YXX,s)=(None,t) ->YcFt t fs.
Proof.
intros C Nn Room Stack Run;destruct(Ybi3 s t node C Nn Run)as(Loc&_).
destruct(Ybi5 s t node C Nn Run)as(Gl&Effect).
apply(YcFy s t fs Stack Gl);try now rewrite Loc.
intros a High;rewrite Effect;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];subst a;rewrite Yq in High by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Lemma YcG0 {F}(s t:state 64 F)fs addr rhs a w:YcFt s fs ->eval s addr=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n a<scratchStart ->evaluate(panLang.Store addr rhs,s)=(None,t) ->YcFt t fs.
Proof.
intros Stack A V Low Run;destruct(YbK s t addr rhs a w A V Run)as(_&_&Other).
destruct(Ybl _ _ _ _ Run)as(L&G).
apply(YcFy s t fs Stack G);[rewrite L;reflexivity|rewrite L;reflexivity|intros x High;apply Other;intro Eq;subst;lia].
Qed.
Theorem YcG1 {F}(s t:state 64 F)fs:mapped s ->YcFt s fs ->evaluate(YbiC,s)=(None,t) ->YcFt t fs.
Proof.
intros M(hp&fp&sp&res&P&O&T&R&Ch&La)E.
assert(D:FLOOKUP Yh(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yi guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Result:exists w,Ya t(strlit "res")w)by(eapply YcD9;[rewrite(proj1 M);exact D|exact E]).
destruct Result as(w&W).
destruct(Yrh _ _ _ _ _ E)as(args&pc&ls&sh&v&z&Args&Look&Run& ->).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YbhU entry z hp fp sp v M P O Run)as(next&Rise&P' &O' &High).
exists next,fp,sp,w;split;[exact P'|split;[exact O'|split;[|split;[exact W|split]]]].
- unfold Ya;cbn[set_var set_kvar set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- change(deletion_stack(memory z)(w2n sp)fs);apply(Yb8X _ _ _ _ Ch);intros;apply High;destruct O as(_&_&_&Ord&_);lia.
- change(YcD6(memory z)scratchStart fs);apply(YcD7 _ _ _ _ _ Ch La);intros;apply High;destruct O as(_&_&_&Ord&_);lia.
Qed.
End QaKZ.
Module QaKa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qql QKL Qah QiP Qtl QJ Qa0 Qa1 Qlb Qec QcX Qak Qds QLc.
Definition YcG2 {F} root(start:state 64 F)keys p:=forall s t fs,reached root start p s ->mapped s ->word_locals keys s ->YcFt s fs ->evaluate(p,s)=(None,t) ->exists gs,YcFt t gs.
Lemma YcG3 {F}(s:state 64 F)fs k v:k<>YbL ->k<>strlit "res" ->YcFt s fs ->YcFt(set_var k v s)fs.
Proof.
intros A B Stack;apply(YcFy s _ fs Stack);try reflexivity;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YcG4 {F}(s t:state 64 F)fs k:k<>YbL ->k<>strlit "res" ->YcFt t fs ->YcFt(YcQ s t k)fs.
Proof.
intros A B Stack;apply(YcFy t _ fs Stack);try reflexivity;unfold YcQ;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma YcG5 {F} root(start:state 64 F)keys a b:forallb(fun k=>QaO.framed k a)keys=true ->YcG2 root start keys a ->YcG2 root start keys b ->YcG2 root start keys(Seq a b).
Proof.
intros Fr A B s t fs At M W Stack Run;destruct(Ya3 _ _ _ _ Run)as(u&First&Next).
destruct(A s u fs(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))M W Stack First)as(gs&St).
eapply(B u t gs);[eapply reached_child;[exact At|apply seq_right_run,First]|exact(YQ _ _ _ _ First M)| |exact St|exact Next].
intros k In;destruct(W k In)as(w&H);exists w;unfold Ya;rewrite(Ybi _ _(proj1(List.forallb_forall _ _)Fr k In)_ _ _ First I);exact H.
Qed.
Lemma YcG6 {F} root(start:state 64 F)keys g a b:YcG2 root start keys a ->YcG2 root start keys b ->YcG2 root start keys(If g a b).
Proof.
intros A B s t fs At M W St E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as R;destruct(negb _);[exact(A _ _ _ R M W St E)|exact(B _ _ _ R M W St E)].
Qed.
Lemma layout_decl {F} root(start:state 64 F)keys k sh e q:k<>YbL ->k<>strlit "res" ->
(forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YcG2 root start(k::keys)q ->YcG2 root start keys(Dec k sh e q).
Proof.
intros Ne Nr Word Tail s t fs At M Keys St E;destruct(Yyq _ _ _ _ _ _ _ _ At E)as(v&z&Read&R&Run& ->).
destruct(Word s v Read)as(w& ->);destruct(Tail _ _ fs R M(YbCj _ _ _ _ Keys)(YcG3 _ fs _ _ Ne Nr St)Run)as(gs&Next).
exists gs;now apply YcG4.
Qed.
Lemma YcG7 {F} root(start:state 64 F)keys k f args q:k<>YbL ->k<>strlit "res" ->YaEx f=true ->YcG2 root start(k::keys)q ->YcG2 root start keys(DecCall k One f args q).
Proof.
intros Ne Nr Allowed Tail s t fs At M W Stack E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:Run;[destruct res|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
assert(Enter:entry_call s f args pc ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run S T))as Cont.
destruct(Yfh _ S)as[w ->].
rewrite(proj1 M)in L;pose proof(YPF f Allowed vs pc ls rt L(set_locals ls(dec_clock s))z _(proj1 M)Run)as Obs.
set(saved:=set_locals(locals s)z).
assert(Chain:YcFt saved fs)by(apply(YcFy s saved fs Stack);[exact(f_equal snd Obs)|reflexivity|reflexivity|intros;exact(f_equal(fun m=>fst m a)Obs)]).
destruct(Tail _ _ fs Cont(YQ _ _ _ _ Run M) (YbCj _ _ _ _ W) (YcG3 saved fs _ _ Ne Nr Chain)Body)as(gs&Next).
exists gs;now apply YcG4.
Qed.
End QaKa.
Module QMW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QHW Qfv QaKZ Qql Qah QiP Qtl QJ Qa0 Qa1 Qlb Qec QcX Qak Qds QLc QbJ QaKa Qjb Qlt QKL QF2 QaG QaL.
Definition YcG8 {F} root(start:state 64 F):=
(forall ext s,reached root start(Ys3 ext)s ->YcD4 s ext scratchStart) /\
(forall s node,reached root start YXX s ->Ya s(strlit "node")node ->w2n node+32<=scratchStart) /\
(forall off s node,List.In off[160;168] ->reached root start(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)))s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart).
Lemma YcG9 {F} root(start:state 64 F)keys p:YlJ YaEx p=true ->QaO.framed YbL p=true ->QaO.framed(strlit "res")p=true ->YcG2 root start keys p.
Proof.
intros Check T R s t fs At M W St E;pose proof(Yf7 _(@YPF F)_ Check _ _ _(proj1 M)E)as Obs.
exists fs;apply(YcFy s t fs St);[exact(f_equal snd Obs)|exact(Ybi _ _ T _ _ _ E I)|exact(Ybi _ _ R _ _ _ E I)|intros a _;exact(f_equal(fun m=>fst m a)Obs)].
Qed.
Lemma YcGA {F} root(start:state 64 F)keys e:
(forall(s:state 64 F)v,word_locals keys s ->eval s e=Some v ->exists w,v=ValWord w) ->YcG2 root start keys(Assign Local(strlit "res")e).
Proof.
intros Word s t fs At M W(hp&fp&sp&res&P&O&Top&R&Ch&La)E.
destruct(YcY _ _ _ _ E)as(v&Read& ->);destruct(Word s v W Read)as(w& ->).
exists fs,hp,fp,sp,w;split;[exact P|split;[exact O|split;[|split;[|exact(conj Ch La)]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Top|reflexivity].
Qed.
Lemma YcGB {F} root(start:state 64 F)keys off:List.In off[160;168] ->List.In(strlit "node")keys ->YcG8 root start ->YcG2 root start keys(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0))).
Proof.
intros Field Key(_&_&Bounds)s t fs At M W St E;destruct(W _ Key)as(node&Nn).
pose proof(Bounds off s node Field At Nn)as Room;exists fs.
apply(YcG0 s t fs _(Const(n2w 0)) (node+n2w off)%w(n2w 0)St(Ybe _ _ _ _ Nn)eq_refl);[|exact E].
destruct Field as[<-|[<-|[]]];rewrite Yq by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Theorem YcGC {F}root(start:state 64 F):YcG8 root start ->YcG2 root start[strlit "node"]Yi8.
Proof.
intros Bound;unfold Yi8,outer_step;cbn[first_loop Yi guestFn__mpt_delete_node_body body].
repeat first[lazymatch goal with|-YcG2 _ _ _(DecCall _ _(strlit "scratch_alloc")_ _)=>intros s t fs At M W St E;first[destruct(YcFx true s t fs M St(proj1 Bound true s At)E)as(q&New)|destruct(YcFx false s t fs M St(proj1 Bound false s At)E)as(q&New)];exists(q::fs);exact New end|lazymatch goal with|-YcG2 _ _ _(panLang.Call _(strlit "node_invalidate")_)=>intros s t fs At M W St E;destruct(W(strlit "node")ltac:(cbn;tauto))as(node&Nn);exists fs;apply(YcFz s t fs node(proj1 M)Nn(proj1(proj2 Bound)s node At Nn)St E)end|lazymatch goal with|-YcG2 _ _ _(panLang.Call _(strlit "_collapse_branch")_)=>intros s t fs At M W St E;exists fs;exact(YcG1 s t fs M St E)end|apply(YcGB _ _ _ 160);[cbn;tauto|cbn;tauto|exact Bound]
|apply(YcGB _ _ _ 168);[cbn;tauto|cbn;tauto|exact Bound]
|apply YcG9;[vm_compute;reflexivity|reflexivity|reflexivity]
|apply YcGA;intros s v W Read;first[injection Read as<-;eexists;reflexivity|destruct(W(strlit "node")ltac:(cbn;tauto))as(w&Word);change(FLOOKUP(locals s)(strlit "node")=Some v)in Read;rewrite Word in Read;injection Read as<-;eexists;reflexivity]
|apply YcG5;[reflexivity| |]
|apply YcG6|apply layout_decl;[discriminate|discriminate|intros;first[eapply Yg4;eassumption|eapply YbiD;eassumption]|]
|apply YcG7;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
End QMW.
Module QaKb.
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
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw QHP Qc8 Qch.
Example delete_body_excludes_writers:forallb(YaG YcEQ Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_body_excludes_initializers:forallb(YaG YcEQ Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcGD {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YD QG.entry_call s lower ->YC QG.entry_call s lower ->YcEQ p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
apply(YkO YcEQ s u p lower delete_body_excludes_writers delete_body_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YcGE {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start(Yi guestFn__mpt_delete_node_body)s ->Y8 s.
Proof.
intros M B Sites At;destruct(YgD _ M B(YgE _(proj1 M)Sites))as(Standalone&Pairs).
eapply(YcGD start s(Yi guestFn__mpt_delete_node_body)0 M B Standalone Pairs eq_refl At);apply N.le_0_l.
Qed.
End QaKb.
Module QGt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QpC QMx Qt9 Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qql QKL Qah QiP Qtl QJ Qa0 Qa1 Qlb Qec QcX Qak Qds QLc QMW QF2 Qjb QMb QbB Qlt Qir QaKb Qch.
Theorem YcGF {F}root(start:state 64 F)g s t:YcG8 root start ->reached root start(While g Yi8)s ->mapped s ->
(exists fs,YcFt s fs) ->evaluate(While g Yi8,s)=(None,t) ->exists fs,YcFt t fs.
Proof.
intros Bound;revert t;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At M Chain E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On;[|injection E as<-;exact Chain].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start Yi8(dec_clock s))by(exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))).
destruct(evaluate(Yi8,dec_clock s))as[[v|]u]eqn:Run.
- pose proof(YfT Yi8 eq_refl _ _ _ Run)as Ord;destruct v;try contradiction;discriminate E.
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
destruct(YbiE _ _ Run)as(node&Nn);destruct Chain as(fs&Stack).
assert(Next:exists gs,YcFt u gs).
{ eapply(YcGC root start Bound _ _ fs Visit M);[intros k[<-|[]];exists node;exact Nn|exact Stack|exact Run]. }
exact(IH(clock u)L u eq_refl t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl))) (YQ _ _ _ _ Run M)Next E).
Qed.
Definition YcGG {F}(start:state 64 F):=forall s,reached QG.entry_call start(Yi guestFn__mpt_delete_node_body)s ->YcG8(While Ye3 Yi8)(delete_start s).
Theorem YcGH {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->YcGG start ->YcDE QG.entry_call start.
Proof.
intros M B P Sites s mid At Ms Run Active.
pose proof(YcGE start s M B P At)as A.
destruct(YcGF _ _ Ye3(delete_start s)mid(Sites _ At)(reached_root _ _)Ms(ex_intro _[] (YcFv s A))Run)as(fs&St).
exists fs;apply YcFu,St.
Qed.
End QGt.
Module QNp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv Qjb QaX Qqo Qpc QbJ QKL.
Import asm.
Definition kind_guard:=Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 0)):exp 64.
Definition YcGI:=If kind_guard(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip.
Lemma YcGJ {F}(s t:state 64 F)tag:code s=Yh ->Ya s(strlit "k")tag ->evaluate(YcGI,s)=(None,t) ->tag<>n2w 0/\t=s.
Proof.
intros C K Run;assert(Q:eval s kind_guard=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(unfold kind_guard;cbn[eval];rewrite K;reflexivity).
unfold YcGI in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Q in Run.
destruct(bool_decide(tag=n2w 0))eqn:B;cbn[bool_decide negb]in Run.
- exfalso;exact(Y5W _ _ _ _ C Run I).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;split;[intro E;subst;discriminate B|reflexivity].
Qed.
Definition Ybob:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second].
Definition Y5O:=match Yi8 with Seq _(If _ _(Dec _ _ _(Seq _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition YcGK(p:prog 64):=match p with If(Cmp asm.Equal(Var Local k)(panLang.Const _))(Seq(Assign Local r(Var Local n))_) (If _ _ _) =>bool_decide(k=strlit "k") &&bool_decide(r=strlit "res") &&bool_decide(n=strlit "node")|_=>false end.
Example Ybod:unique_route Ybob YcGK Yi8 Y5O.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcGL {F}a b(s t:state 64 F):a<>b ->child_run(Seq a b)s b t ->evaluate(a,s)=(None,t).
Proof. intros Ne Edge;inversion Edge;subst;congruence||assumption. Qed.
Lemma YcGM {F}g a b(s t:state 64 F):a<>b ->child_run(If g a b)s b t ->t=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros Ne Edge;inversion Edge;subst;split;[reflexivity|].
match goal with E:(if negb(bool_decide(?w=n2w 0))then _ else _)=_|- _=>destruct(bool_decide(w=n2w 0))eqn:B in E;[apply bool_decide_spec in B;subst;assumption|cbn in E;contradiction]end.
Qed.
Definition YcGN {F}(s:state 64 F)tag:=set_var(strlit "k")(ValWord tag)(set_var(strlit "go")(ValWord(n2w 0))s).
Theorem YcGO {F}(s t:state 64 F)node:code s=Yh ->Ya s(strlit "node")node ->follows_route Ybob Yi8 s Y5O t ->let tag:=theWord(memory s node)in node<>n2w 0/\tag<>n2w 0/\evaluate(YXX,YcGN s tag)=(None,t).
Proof.
intros C Nn Path tag;destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &E4&p5&u5& [= <-] &E5&_& <-).
apply YcGL in E1;[|discriminate];destruct(YcY _ _ _ _ E1)as(v& [= <-] & ->).
apply YcGM in E2;[|discriminate];destruct E2 as(-> &Non).
assert(Ne:node<>n2w 0).
{ intro Z;subst node;cbn[eval]in Non.
change(FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 0))s))(strlit "node")=Some(ValWord(n2w 0)))in Nn;rewrite Nn in Non;discriminate. }
apply YcGL in E4;[|discriminate];apply YcGL in E5;[|discriminate].
inversion E3;subst.
set(before:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(N0:Ya before(strlit "node")node)by exact Nn.
assert(Cell:memory before(node+n2w 0)%w=Word tag).
{ rewrite(proj1 WORD_ADD_0);change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity. }
pose proof(Yzj before node 0 tag val N0 Cell H5)as ->.
change(evaluate(YcGI,YcGN s tag)=(None,u4))in E4.
destruct(YcGJ(YcGN s tag)u4 tag C ltac:(reflexivity)E4)as(Nonzero& ->);auto.
Qed.
End QNp.
Module QNK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNp QaKY QMx.
Lemma YcGP {F}(s:state 64 F)tag k w:k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya(YcGN s tag)k w.
Proof. intros A B W;unfold YcGN,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact W. Qed.
Theorem YcGQ {F}(s t:state 64 F)live node key len floor:code s=Yh ->Ya s(strlit "node")node ->YgI live node ->YcFE(memory s)live ->Yx9 s key len floor ->follows_route Ybob Yi8 s Y5O t ->let tag:=theWord(memory s node)in live node/\tag<>n2w 0/\Ya t(strlit "node")node/\Ya t(strlit "k")tag/\
theWord(memory t node)=tag/\YcFE(memory t)live/\Yx9 t key len floor/\globals t=globals s/\
(forall k w,k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya t k w).
Proof.
intros C Nn Live Closed Slice Path tag;destruct(YcGO _ _ _ C Nn Path)as(Non&Good&Run).
set(pre:=YcGN s tag)in*.
assert(Node:Ya pre(strlit "node")node)by exact Nn.
destruct(Ybi3 pre t node C Node Run)as(Loc&_).
destruct(Ybi5 pre t node C Node Run)as(Gl&Changes).
assert(Same:memory t node=memory pre node).
{ rewrite Changes;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];rewrite<-(proj1 WORD_ADD_0 node)in Eq at 2;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
destruct Live as[Z|Live];[contradiction|];split;[exact Live|split;[exact Good|split;[unfold Ya;rewrite Loc;exact Node|split;[unfold Ya;rewrite Loc;reflexivity|]]]].
split;[rewrite Same;reflexivity|split;[exact(YcFl pre t live node C Node Run Closed)|split;[exact(YcFk pre t node key len floor C Node Run Slice)|split;[exact Gl|]]]].
intros k w A B W;unfold Ya;rewrite Loc;exact(YcGP s tag k w A B W).
Qed.
End QNK.
Module QNA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM QHP Qjb Qao QlB Qt9.
Fixpoint branch_framed(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&branch_framed key rest b|declaration_tail::rest,Dec k _ _ b=>negb(bool_decide(key=k)) &&branch_framed key rest b|conditional_no::rest,If _ _ b=>branch_framed key rest b|_,_=>false end.
Lemma YcGR {F} ds p goal key(s t:state 64 F):branch_framed key ds p=true ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Safe Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
destruct d,p;try discriminate Safe;injection Child as<-;try(apply andb_true_iff in Safe as(Keep&Safe));rewrite(IH _ _ Safe Steps);inversion Edge;subst;try reflexivity.
+eapply(Ybi _ _ Keep);[eassumption|exact Logic.I].
+cbn[set_var set_locals locals];apply Y2o;exact Keep.
Qed.
Definition YcGS:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second;conditional_no;conditional_no;conditional_no].
Example reached_branch_path:YpW YcFo YLR/\unique_route YcGS YcDx Yi8 YcDq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcGT {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcDq s ->exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<w2n len.
Proof.
intros M B Site;destruct reached_branch_path as(Parent&Route).
destruct(YeG _ _ _ _ _ _ Route(proj1 M)Site)as(row&Seen&Path).
destruct(Yko _ _ _ _ _ Parent(proj1 M)Seen eq_refl)as(head&Loop&Edge).
destruct(YcFs start head M B Loop)as(key&len&lev&K&L&Lv&Cap).
assert(Same:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(K':Ya s(strlit "key")key)by(unfold Ya;rewrite(YcGR YcGS Yi8 YcDq(strlit "key")_ _ eq_refl Path),Same;exact K).
assert(L':Ya s(strlit "klen")len)by(unfold Ya;rewrite(YcGR YcGS Yi8 YcDq(strlit "klen")_ _ eq_refl Path),Same;exact L).
assert(V':Ya s(strlit "level")lev)by(unfold Ya;rewrite(YcGR YcGS Yi8 YcDq(strlit "level")_ _ eq_refl Path),Same;exact Lv).
exists key,len,lev;repeat split;try assumption;exact(YcDz start s lev len(proj1 M)Site V' L' Cap).
Qed.
End QNA.
Module QNM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qt9 Qub QaX QzY Qjb.
Definition YcGU {F}(s:state 64 F):=exists live node key len floor,Ya s(strlit "node")node/\YgI live node/\YcFE(memory s)live/\
Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Yx9 s key len floor/\floor<=scratchStart.
Lemma YcGV {F}(s t:state 64 F)rest target:follows_route(Ybob++rest)Yi8 s target t ->exists u,follows_route Ybob Yi8 s Y5O u/\follows_route rest Y5O u target t.
Proof.
intros(p&u& [= <-] &A&p2&u2& [= <-] &B&p3&u3& [= <-] &C&p4&u4& [= <-] &D&p5&u5& [= <-] &E&Tail).
exists u5;split;[|exact Tail];do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
Lemma YcGW {F}(s t:state 64 F)a b tag i:Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s b t ->a<>b ->tag<>n2w i/\t=s.
Proof.
intros K Edge Diff;destruct(YcGM _ _ _ _ _ Diff Edge)as(-> &Test);split;[|reflexivity].
intro Eq;subst tag;cbn[eval]in Test;rewrite K in Test;cbn[ValWord asm.word_cmp]in Test;rewrite bool_decide_eq_true_2 in Test by reflexivity;discriminate.
Qed.
Example branch_push_from_index:unique_route[declaration_tail]
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end)YcDq(Ys3 false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcGX {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached QG.entry_call start Yi8 s ->YcGU s) ->reached QG.entry_call start(Ys3 false)st ->YcD4 st false scratchStart.
Proof.
intros M Start Inputs At;destruct(YeG _ _ _ _ _ _ branch_push_from_index(proj1 M)At)as(idx&Site&p&en& [= <-] &Decl&_& <-).
destruct(YeG _ _ _ _ _ _(proj2 reached_branch_path) (proj1 M)Site)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling).
destruct(YcGV row idx[conditional_no;conditional_no;conditional_no]YcDq Path)as(d&Prefix&Tail).
destruct(YcGQ row d live node key len floor(YP _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
destruct(YcGW _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcGW _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcGM in E3;[|discriminate];destruct E3 as(-> &_).
destruct(Tree node Member)as(_&_&Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room&_).
destruct(YcGT start d M Start Site)as(k&n&lv&Ks&Ls&Level&Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as<-;rewrite Len in Ls;injection Ls as<-.
inversion Decl;subst;eapply(YcDr _ key lv(w2n len)node scratchStart);[exact Key|exact Level|exact Nd|exact(proj2 KeySlice)|exact Strict|exact Room|eassumption].
Qed.
End QNM.
Module QN0.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9.
Definition YcGY(p:prog 64):=match p with panLang.Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "node_invalidate") &&bool_decide(k=strlit "node")|_=>false end.
Definition YcGZ(p:prog 64):=match p with Seq a b=>YcGY a&&YcGK b|_=>false end.
Definition YcGa(p:prog 64):=Yi4 YcGY p&&negb(YcGZ p).
Definition YcGb(f:funname):=List.existsb(fun n=>bool_decide(f=n))(List.map strlit["_collapse_branch";"alloc";"common_prefix_length";"memcpy";"memeq";"min";"mpt_fail";"nibbles_concat";"node_invalidate";"node_new_ext";"node_new_leaf";"scratch_alloc";"trap_with"]).
Example descent_callee_exclusion:forallb(YaG YcGa YcGb)(functions guestAst)=true/\
excludes_site YcGa YcGb YLR=true.
Proof. vm_compute;split;reflexivity. Qed.
Example invalidate_origins:YzL YcGY(Yi4 YcGY)YlH/\
YeY YcGZ QG.entry_call=[Seq YXX Y5O].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcGc:=[seq_second;conditional_no;declaration_tail;seq_second].
Example invalidate_parent_route:unique_route YcGc YcGZ Yi8(Seq YXX Y5O).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcGd {F}(start head st:state 64 F)node:code start=Yh ->reached QG.entry_call start YLR head ->
(forall row,reached QG.entry_call start Yi8 row ->YcGU row) ->reached YLR head YXX st ->Ya st(strlit "node")node ->w2n node+32<=scratchStart.
Proof.
intros C Loop Inputs Site Nn;pose proof(YP _ _ C _ _ Loop)as Ch.
destruct invalidate_origins as((D&P) &Only).
destruct(Yf2 _ _ _ D P YLR head st YXX Ch eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(YaU _ _(proj1 descent_callee_exclusion)YLR head p before Ch(proj2 descent_callee_exclusion)At)as No.
unfold YcGa in No;rewrite Marked in No;destruct(YcGZ p)eqn:Which;[|discriminate No].
assert(Global:reached QG.entry_call start p before)by(eapply Yn;[exact Loop|exact At]).
pose proof(Yc4 _ _ _ _ _ C Global Which)as I;rewrite Only in I;destruct I as[<-|[]].
assert(Same:st=before)by(inversion Edge;subst;reflexivity);subst st.
destruct(YeG _ _ _ _ _ _ invalidate_parent_route C Global)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&n&key&len&floor&N&Cut&Tree&_).
unfold Ya in Nn;rewrite(YcGR YcGc Yi8 _(strlit "node")_ _ eq_refl Path),N in Nn;injection Nn as<-.
destruct Cut as[->|In];[vm_compute;discriminate|exact(proj1(Tree n In))].
Qed.
End QN0.
Module QNQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qt9 Qub QaX QzY Qjb QNM QKM Qa6J.
Definition YcGe:=[conditional_no;conditional_yes;declaration_tail;declaration_tail;binding_tail;conditional_no].
Example ext_row_route:unique_route(Ybob++YcGe)YcDv Yi8(Ys3 true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcGf {F}(s t:state 64 F)a b tag i:Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s a t ->a<>b ->tag=n2w i/\t=s.
Proof.
intros K Edge Ne;assert(Q:eval s(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))=Some(ValWord(if bool_decide(tag=n2w i)then n2w 1 else n2w 0)))by(cbn[eval];rewrite K;reflexivity).
inversion Edge;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |- _=>first[rewrite Q in H;injection H as<-|fail 1]end.
destruct(bool_decide(tag=n2w i))eqn:D;[apply bool_decide_spec in D;exact D|congruence|| (cbn in*;congruence)].
Qed.
Theorem YcGg {F}(start st:state 64 F):mapped start ->
(forall s,reached QG.entry_call start Yi8 s ->YcGU s) ->reached QG.entry_call start(Ys3 true)st ->YcD4 st true scratchStart.
Proof.
intros M Inputs At;destruct(YeG _ _ _ _ _ _ ext_row_route(proj1 M)At)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling).
destruct(YcGV row st YcGe _ Path)as(d&Prefix&Tail).
destruct(YcGQ row d live node key len floor(YP _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &D1&p4&u4& [= <-] &D2&p5&u5& [= <-] &Bind&p6&u6& [= <-] &Cond&_& <-).
destruct(YcGW _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_& ->).
destruct(YcGf _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt& ->).
destruct(Tree node Member)as(_&Ext&_);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room&_).
assert(DispatchCode:code d=Yh).
{ unfold Ybob in Prefix;destruct Prefix as(b&v1&_&P1&b2&v2&_&P2&b3&v3&_&P3&b4&v4&_&P4&b5&v5&_&P5&_& <-).
exact(Yfi _ _ _ _(Yfi _ _ _ _(Yfi _ _ _ _(Yfi _ _ _ _(Yfi _ _ _ _(YP _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yh)by(exact(Yfi _ _ _ _(Yfi _ _ _ _ DispatchCode D1)D2)).
destruct(Yma _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)as(b&ls&rt&val&z&_&_& ->).
apply YcGM in Cond;[|discriminate];destruct Cond as(-> &_).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in
destruct(Yfh v(eq_sym Sh))as(w& ->);clear Sh end.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd|split;[exact Room|]].
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QNQ.
Module QN1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qt9 Qub QaX QzY Qjb QNM QaL.
Definition clear_cell off:=panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)).
Definition clear_tail:=Seq(clear_cell 160)(Seq(clear_cell 168)YbiC).
Definition clear_mark(off:N)(p:prog 64):=match p with panLang.Store(Op asm.Add[Var Local k;Const n])(Const z)=>bool_decide(k=strlit "node") &&bool_decide(n=n2w off) &&bool_decide(z=n2w 0)|_=>false end.
Definition YcGh(p:prog 64):=match p with Seq a(Seq b _) =>clear_mark 160 a&&clear_mark 168 b|_=>false end.
Definition YcGi:=[conditional_no;conditional_no;conditional_yes;conditional_no].
Example clear_pair_route:unique_route(Ybob++YcGi)YcGh Yi8 clear_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example clear_sites:unique_route[seq_first](clear_mark 160)clear_tail(clear_cell 160) /\
unique_route[seq_second;seq_first](clear_mark 168)clear_tail(clear_cell 168).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcGj {F}g a b(s t:state 64 F)p:child_run(If g a b)s p t ->s=t.
Proof. inversion 1;reflexivity. Qed.
Lemma YcGk {F}(start s:state 64 F):code start=Yh ->
(forall row,reached QG.entry_call start Yi8 row ->YcGU row) ->reached QG.entry_call start clear_tail s ->exists node,Ya s(strlit "node")node/\w2n node+176<=scratchStart.
Proof.
intros C Inputs Site;destruct(YeG _ _ _ _ _ _ clear_pair_route C Site)as(row&Seen&Path).
destruct(YcGV row s YcGi _ Path)as(d&Prefix&Tail).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Cap).
destruct(YcGQ row d live node key len floor(YP _ _ C _ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&_).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &E4&_& <-).
destruct(YcGW _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcGW _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcGj in E3,E4;subst u3 u4.
destruct(Tree node Member)as(_&_&Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room&_);exists node;auto.
Qed.
Theorem YcGl {F}(start s:state 64 F)off node:code start=Yh ->
(forall row,reached QG.entry_call start Yi8 row ->YcGU row) ->List.In off[160;168] ->reached QG.entry_call start(clear_cell off)s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart.
Proof.
intros C Inputs[<-|[<-|[]]]Site Nn.
- destruct(YeG _ _ _ _ _ _(proj1 clear_sites)C Site)as(pre&At&p&u& [= <-] &Edge&_& <-).
destruct(YcGk start pre C Inputs At)as(n&N&Room);inversion Edge;subst;unfold Ya in Nn;rewrite N in Nn;now injection Nn as<-.
- destruct(YeG _ _ _ _ _ _(proj2 clear_sites)C Site)as(pre&At&p&u& [= <-] &E1&p2&u2& [= <-] &E2&_& <-).
apply YcGL in E1;[|discriminate];destruct(Ybl _ _ _ _ E1)as(Loc&_).
destruct(YcGk start pre C Inputs At)as(n&N&Room);inversion E2;subst;unfold Ya in Nn;rewrite Loc,N in Nn;now injection Nn as<-.
Qed.
End QN1.
Module QM9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QaKZ QaL Qql QKL Qah QiP Qtl QJ Qa0 Qlb Qec QcX Qak Qds QLc QMW QaKW QbJ Qjb Qlt Qir Qa1 QF2 QGt QaKb Qch.
Lemma YcGm {F}(s t:state 64 F):Ya s(strlit "node")(n2w 0) ->evaluate(Yi8,s)=(None,t) ->t=set_var(strlit "res")(ValWord(n2w 0))(set_var(strlit "go")(ValWord(n2w 0))s).
Proof.
intros Null Run;rewrite erase_reset_site in Run;destruct(Ya3 _ _ _ _ Run)as(mid&Reset&Tail).
destruct(YcY _ _ _ _ Reset)as(v& [= <-] & ->).
unfold YaI2 in Tail;cbn[Yi8 outer_step first_loop Yi guestFn__mpt_delete_node_body body]in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail.
change(Ya(set_var(strlit "go")(ValWord(n2w 0))s)(strlit "node")(n2w 0))in Null.
rewrite Null in Tail.
change(evaluate(Assign Local(strlit "res")(Const(n2w 0)),set_var(strlit "go")(ValWord(n2w 0))s)=(None,t))in Tail.
destruct(YcY _ _ _ _ Tail)as(v& [= <-] & ->);reflexivity.
Qed.
End QM9.
Module QN2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM QHP Qjb Qao QlB QqT QNA QNM QrF Qt9 QGO.
Definition YcGn {F}(s:state 64 F):=exists w,eval s Ye3=Some(ValWord w) /\w<>n2w 0.
Definition YcGo {F}(start:state 64 F):=forall s t,reached QG.entry_call start Yi8 s ->YcGU s ->evaluate(Yi8,s)=(None,t) ->YcGn t ->YcGU t.
Theorem YcGp {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YcFa st) ->YcGo start ->reached QG.entry_call start YLR s ->YcGn s ->YcGU s.
Proof.
intros M Base Trees Step Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->Active.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Yf2 _ _ _ D P QG.entry_call start s YLR(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct(YcFd start en M Base Trees Entry)as(node&live&Nd&Closed&Valid).
destruct(YcEf start en M Base Entry)as(key&len&floor&K&L&Lv&Slice&Cap).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists live,node,key,len,floor;split;[exact Nd|split;[exact Valid|split;[exact Closed|split;[exact K|split;[exact L|exact(conj Slice Cap)]]]]].
- inversion Edge;subst.
assert(Run:evaluate(Yi8,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yi8 eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as Time.
assert(Old:YcGn before)by(exists w;auto).
pose proof(IH(clock start-clock before)ltac:(lia)before At eq_refl Old)as Ready.
assert(Row:reached QG.entry_call start Yi8(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
exact(Step _ _ Row Ready Run Active).
Qed.
Theorem YcGq {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached QG.entry_call start setter_body st ->YcFa st) ->YcGo start ->reached QG.entry_call start Yi8 s ->YcGU s.
Proof.
intros M B Trees Step At;destruct(Yko _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head&Site&Edge).
inversion Edge;subst;apply(YcGp start head M B Trees Step Site);exists w;auto.
Qed.
End QN2.
Module QaKc.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT.
Theorem YcGr {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached QG.entry_call start Yi8 s ->YcGU s) ->YcGG start.
Proof.
intros M B Rows body At;destruct(YbiF _ _ body At)as(Visit&_).
split;[intros ext s Push;assert(G:reached QG.entry_call start(Ys3 ext)s)by(eapply Yn;[exact Visit|exact Push]);destruct ext;[exact(YcGg start s M Rows G)|exact(YcGX start s M B Rows G)]|split].
- intros s n Inv Node;exact(YcGd start(delete_start body)s n(proj1 M)Visit Rows Inv Node).
- intros off s n Member Seen Node;apply(YcGl start s off n(proj1 M)Rows Member);[eapply Yn;[exact Visit|exact Seen]|exact Node].
Qed.
End QaKc.
Module QaKd.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT.
Definition YcGs {F}(ext:bool)(s:state 64 F)(node:word 64):Prop:=let tag:=theWord(memory s node)in if ext then(exists seg sl,Ya s(strlit "seg")seg/\Ya s(strlit "sl")sl) /\tag=n2w 2
else(exists idx,Ya s(strlit "idx")idx/\w2n idx<16) /\tag<>n2w 0/\tag<>n2w 1/\tag<>n2w 2.
Theorem YcGt {F} ext(s t:state 64 F)live node key len floor parent:code s=Yh ->Y8 s ->Ya s YbL parent ->Ya s(strlit "node")node ->live node ->YcFE(memory s)live ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Yx9 s key len floor ->floor<=scratchStart ->YcGs ext s node ->evaluate(Ys3 ext,s)=(None,t) ->YcGU t.
Proof.
intros C(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Order&_)Top Nd Member Closed K L Slice Cap Select Run.
assert(Fields:Qfz.push_locals s ext).
{ split;[now exists node|destruct ext;cbn in Select|-*;[exact(proj1 Select)|destruct Select as((i&Ix&_) &_);now exists i]]. }
pose proof(YcF5 ext s t fp sp parent key len floor C Sp Fp Order Top Fields Run ltac:(lia)Slice)as KeyFrame.
assert(Post:YcFE(memory t)live/\ exists child,Ya t(strlit "node")child/\YgI live child).
{ destruct ext.
- destruct Select as((seg&sl&Seg&Sl) &Tag).
exact(YcFm s t live node seg sl parent sp fp C Sp Fp(conj Low Order)Top Nd Seg Sl Closed Member Tag Run).
- destruct Select as((idx&Ix&Strict) &N0&N1&N2).
exact(YcFJ s t live node idx parent sp fp C Sp Fp(conj Low Order)Top Nd Ix Strict Closed Member N0 N1 N2 Run). }
destruct Post as(Tree&child&Child&Valid);exists live,child,key,len,floor;repeat first[exact Child|exact Valid|exact Tree|exact KeyFrame|exact Cap|split].
- unfold Ya;rewrite(Ybi(strlit "key")(Ys3 ext)ltac:(destruct ext;reflexivity)s t None Run I);exact K.
- unfold Ya;rewrite(Ybi(strlit "klen")(Ys3 ext)ltac:(destruct ext;reflexivity)s t None Run I);exact L.
Qed.
End QaKd.
Module QaKe.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT Qpx QNQ.
Theorem YcGu {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YLR s ->YI7 s YbL=Some One.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Yf2 _ _ _ D P QG.entry_call start s YLR(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeG _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
unfold YI7;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some(shape_of val)=Some One);f_equal;symmetry;assumption.
- inversion Edge;subst.
assert(Run:evaluate(Yi8,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YEu Yi8 eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(YaE _ _ _ _ At)as Time.
rewrite(YbFR YbL Yi8 eq_refl _ _ None Run I).
exact(IH(clock start-clock before)ltac:(lia)before At eq_refl).
Qed.
Theorem YcGv {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Yi8 s ->exists w,Ya s YbL w.
Proof.
intros M At;destruct(Yko _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head&Site&Edge).
pose proof(YcGu start head M Site)as S;inversion Edge;subst;unfold YI7 in S.
destruct(FLOOKUP(locals head)YbL)as[v|]eqn:L;[|discriminate];injection S as Sh.
destruct(Yfh v Sh)as[parent ->];exists parent;exact L.
Qed.
End QaKe.
Module QaKf.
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
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC QaX QaO Qbw.
Fixpoint conditional_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&conditional_slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&conditional_slot_route key rest b|conditional_yes::rest,If _ a _=>conditional_slot_route key rest a|conditional_no::rest,If _ _ b=>conditional_slot_route key rest b|_,_=>false end.
Theorem YcGw {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->conditional_slot_route key ds p=true ->code s=Yh ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yh)by(exact(Yfi _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;first[apply andb_true_iff in Frame as(Safe&Next)|rename Frame into Next];rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(Ybi _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y2o;exact Safe.
+destruct(Yma _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y2o;exact Safe.
Qed.
End QaKf.
Module QaKg.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT Qpx QNQ QaKe QaKf QKM.
Definition YcGx ext:=if ext:bool then Ybob++YcGe else YcGS++[declaration_tail].
Definition YcGy ext:=if ext:bool then YcDv else(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end).
Lemma YcGz ext:unique_route(YcGx ext)(YcGy ext)Yi8(Ys3 ext).
Proof. destruct ext;vm_compute;repeat split;reflexivity. Qed.
Theorem YcH0 {F}(start s:state 64 F)ext:mapped start ->reached QG.entry_call start(Ys3 ext)s ->exists parent,Ya s YbL parent.
Proof.
intros M At;destruct(YeG _ _ _ _ _ _(YcGz ext) (proj1 M)At)as(row&Seen&Path).
destruct(YcGv start row M Seen)as(parent&Word);exists parent;unfold Ya.
rewrite(YcGw _ _ _ _ YbL _ _(YcGz ext)ltac:(destruct ext;reflexivity)
(YP _ _(proj1 M)_ _ Seen)Path);exact Word.
Qed.
End QaKg.
Module QaKh.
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
Import Qpk ProtectedGlobal Qmx Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw QHP Qc8 Qch Qfz.
Definition YcH1(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "fr") ||bool_decide(k=strlit "fr2")) &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example delete_push_excludes_writers:forallb(YaG YcH1 Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_push_excludes_initializers:forallb(YaG YcH1 Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcH2 {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YD QG.entry_call s lower ->YC QG.entry_call s lower ->YcH1 p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y8 u.
Proof.
apply(YkO YcH1 s u p lower delete_push_excludes_writers delete_push_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YcH3 {F}(start s:state 64 F)ext:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start(Ys3 ext)s ->Y8 s.
Proof.
intros M B Sites At;destruct(YgD _ M B(YgE _(proj1 M)Sites))as(Standalone&Pairs).
apply(YcH2 start s(Ys3 ext)0 M B Standalone Pairs);[destruct ext;reflexivity|exact At|apply N.le_0_l].
Qed.
End QaKh.
Module QaKi.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT Qpx QNQ QaKe QaKf QKM QaKg.
Fixpoint lexical_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then[[]]else[]) ++match p with|Seq a b=>List.map(cons seq_first)(lexical_paths mark a)++List.map(cons seq_second)(lexical_paths mark b)
|If _ a b=>List.map(cons conditional_yes)(lexical_paths mark a)++List.map(cons conditional_no)(lexical_paths mark b)
|Dec _ _ _ b=>List.map(cons declaration_tail)(lexical_paths mark b)
|DecCall _ _ _ _ b=>List.map(cons binding_tail)(lexical_paths mark b)
|_=>[]end.
Lemma YcH4 {F} ds mark p(s:state 64 F)q t:mark q=true ->follows_route ds p s q t ->List.In ds(lexical_paths mark p).
Proof.
revert p s;induction ds as[|d ds IH];intros p s Mark Path.
- destruct Path as[->_];destruct q;cbn[lexical_paths];rewrite Mark;left;reflexivity.
- destruct Path as(b&u&Child&_&Next);specialize(IH b u Mark Next).
destruct d,p;try discriminate Child;injection Child as<-;cbn[lexical_paths];apply List.in_or_app;right;first[apply List.in_map;exact IH|apply List.in_or_app;first[left;apply List.in_map;exact IH|right;apply List.in_map;exact IH]].
Qed.
Theorem YcH5 {F} ds ext(row st:state 64 F):follows_route ds Yi8 row(Ys3 ext)st ->ds=YcGx ext.
Proof.
intro Path;pose proof(YcH4 ds(YcGy ext)Yi8 row(Ys3 ext)st ltac:(destruct ext;reflexivity)Path)as In.
assert(Only:lexical_paths(YcGy ext)Yi8=[YcGx ext])by(destruct ext;vm_compute;reflexivity).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
End QaKi.
Module QaKj.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 Qaa QrF QqT Qec Qlb QlR QN2 QaKa.
Definition YcH6 {F} p(s:state 64 F):=forall ds ext st u,follows_route ds p s(Ys3 ext)st ->evaluate(Ys3 ext,st)=(None,u) ->YcGU u.
Definition YcH7 {F}(t:state 64 F):=inactive(strlit "go")t \/YcGU t.
Definition YcH8 {F} p:=forall(s t:state 64 F),inactive(strlit "go")s ->YcH6 p s ->evaluate(p,s)=(None,t) ->YcH7 t.
Lemma YcH9 {F} d p(s:state 64 F)b u:descend d p=Some b ->child_run p s b u ->YcH6 p s ->YcH6 b u.
Proof. intros H E P ds ext st last Path Run;apply(P(d::ds)ext st last);[exists b,u;auto|exact Run]. Qed.
Lemma YcHA {F} p:QaO.framed(strlit "go")p=true ->@YcH8 F p.
Proof. intros H s t Z _ E;left;unfold inactive,Ya;rewrite(Ybi _ _ H _ _ _ E I);exact Z. Qed.
Lemma YcHB {F} ext:@YcH8 F(Ys3 ext).
Proof. intros s t _ Post E;right;apply(Post[]ext s t);[split;reflexivity|exact E]. Qed.
Lemma exit_seq {F} a b:QaO.framed(strlit "go")a=true ->@YcH8 F b ->@YcH8 F(Seq a b).
Proof.
intros H Next s t Z Post E;destruct(Ya3 _ _ _ _ E)as(u&A&B).
apply(Next u t);[unfold inactive,Ya;rewrite(Ybi _ _ H _ _ _ A I);exact Z|eapply(YcH9 seq_second(Seq a b)s b u);[reflexivity|apply seq_right_run,A|exact Post]|exact B].
Qed.
Lemma YcHC {F} g a b:@YcH8 F a ->@YcH8 F b ->@YcH8 F(If g a b).
Proof.
intros A B s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(branch_run g a b s w G)as Edge;destruct(negb _).
- exact(A s t Z(YcH9 conditional_yes(If g a b)s a s eq_refl Edge Post)E).
- exact(B s t Z(YcH9 conditional_no(If g a b)s b s eq_refl Edge Post)E).
Qed.
Definition YcHD(k:mlstring):=k<>strlit "go" /\k<>strlit "node" /\k<>strlit "key" /\k<>strlit "klen".
Lemma YcHE {F} (s t:state 64 F)k:YcHD k ->YcH7 t ->YcH7(YcQ s t k).
Proof.
intros(G&Nn&K&L)[Z|(live&n&key&len&floor&N&Live&Tree&Key&Len&Slice&Cap)].
- left;apply YcI;assumption.
- right;exists live,n,key,len,floor;split;[now apply YcI|split;[exact Live|split;[exact Tree|split;[now apply YcI|split;[now apply YcI|exact(conj Slice Cap)]]]]].
Qed.
Lemma YcHF {F} k sh e q:YcHD k ->@YcH8 F q ->@YcH8 F(Dec k sh e q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate];destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-.
apply YcHE;[exact Bind|eapply Next;[| |exact R]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcH9 declaration_tail(Dec k sh e q)s q _);[reflexivity|apply dec_run;eassumption|exact Post].
Qed.
Lemma YcHG {F} k sh f args q:YcHD k ->@YcH8 F q ->@YcH8 F(DecCall k sh f args q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
apply YcHE;[exact Bind|eapply Next;[| |exact Body]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcH9 binding_tail(DecCall k sh f args q)s q _);[reflexivity|eapply continuation_run;eassumption|exact Post].
Qed.
Theorem YcHH {F}:@YcH8 F YaI2.
Proof.
unfold YaI2,Yi8,outer_step;cbn[first_loop Yi guestFn__mpt_delete_node_body body].
repeat first[apply YcHA;reflexivity|exact(YcHB true)|exact(YcHB false)|apply exit_seq;[reflexivity|]|apply YcHC|apply YcHF;[repeat split;discriminate|]|apply YcHG;[repeat split;discriminate|]].
Qed.
Theorem YcHI {F}(s t:state 64 F):YcH6 Yi8 s ->evaluate(Yi8,s)=(None,t) ->YcGn t ->YcGU t.
Proof.
intros Post E Active;rewrite erase_reset_site in E,Post;destruct(Ya3 _ _ _ _ E)as(u&Reset&Tail).
assert(Sub:YcH6 YaI2 u)by(eapply(YcH9 seq_second(Seq(Assign Local(strlit "go") (Const(n2w 0)))YaI2)s YaI2 u);[reflexivity|apply seq_right_run,Reset|exact Post]).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate].
assert(Z:inactive(strlit "go")(set_var(strlit "go")(ValWord(n2w 0))s))by(unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcHH _ t Z Sub Tail)as[Stop|Done];[|exact Done].
destruct Active as(w&Test&NZ);unfold inactive,Ya in Stop;cbn[Ye3 Yyf eval]in Test;rewrite Stop in Test;injection Test as<-;exfalso;apply NZ;reflexivity.
Qed.
End QaKj.
Module QaKk.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QaKd QaKg QaKh.
Lemma YcHJ {F} ds p(s:state 64 F)q t root start:reached root start p s ->follows_route ds p s q t ->reached root start q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R Path;[destruct Path as[<- <-];exact R|].
destruct Path as(b&u&_&Edge&Tail);eapply IH;[eapply reached_child;[exact R|exact Edge]|exact Tail].
Qed.
Theorem YcHK {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start Yi8 row ->YcGU row ->follows_route(YcGx false)Yi8 row(Ys3 false)st ->evaluate(Ys3 false,st)=(None,t) ->YcGU t.
Proof.
intros M B Pairs Seen(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling)Path Run.
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcH0 start st false M At)as(parent&Top).
pose proof(YcH3 start st false M B Pairs At)as Arenas.
destruct(YcGV row st[conditional_no;conditional_no;conditional_no;declaration_tail]_ Path)as(d&Prefix&Tail).
destruct(YcGQ row d live node key len floor(YP _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &Decl&_& <-).
destruct(YcGW _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcGW _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcGM in E3 as Same;[|discriminate];destruct Same as(-> &_).
assert(Site:reached QG.entry_call start YcDq d).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply YcHJ;[exact Seen|exact Prefix]|exact E1]|exact E2]|exact E3]. }
destruct(YcGT start d M B Site)as(k&n&lv&Ks&Ls&Level&Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as<-;rewrite Len in Ls;injection Ls as<-.
destruct(Tree node Member)as(_&_&Br);rewrite TagMem in Br;destruct(Br Nonzero NotLeaf NotExt)as(Room&_).
inversion Decl;subst.
match goal with H:eval _ _=Some ?v|- _=>destruct(YcDr _ key lv(w2n len)node scratchStart v Key Level Nd(proj2 KeySlice)Strict Room H)as(_&_&_&idx&Ix&Small)end.
eapply(YcGt false _ t live node key len floor parent);[exact(YP _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member|exact Tree| | |exact KeySlice|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- split;[exists idx;exact(conj Ix Small)|change(theWord(memory d node)<>n2w 0/\theWord(memory d node)<>n2w 1/\theWord(memory d node)<>n2w 2);rewrite TagMem;auto].
Qed.
End QaKk.
Module QaKl.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QaKd QaKg QaKh QaKk Q3M Qa6J QKM.
Theorem YcHL {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start Yi8 row ->YcGU row ->follows_route(YcGx true)Yi8 row(Ys3 true)st ->evaluate(Ys3 true,st)=(None,t) ->YcGU t.
Proof.
intros M B Pairs Seen(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling)Path Run.
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcH0 start st true M At)as(parent&Top).
pose proof(YcH3 start st true M B Pairs At)as Arenas.
destruct(YcGV row st YcGe _ Path)as(d&Prefix&Tail).
destruct(YcGQ row d live node key len floor(YP _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &D1&p4&u4& [= <-] &D2&p5&u5& [= <-] &Bind&p6&u6& [= <-] &Cond&_& <-).
destruct(YcGW _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_& ->).
destruct(YcGf _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt& ->).
destruct(Tree node Member)as(_&Ext&_);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room&_).
assert(DispatchCode:code d=Yh).
{ unfold Ybob in Prefix;destruct Prefix as(b&v1&_&P1&b2&v2&_&P2&b3&v3&_&P3&b4&v4&_&P4&b5&v5&_&P5&_& <-).
exact(Yfi _ _ _ _(Yfi _ _ _ _(Yfi _ _ _ _(Yfi _ _ _ _(Yfi _ _ _ _(YP _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yh)by(exact(Yfi _ _ _ _(Yfi _ _ _ _ DispatchCode D1)D2)).
destruct(Yma _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)as(b&ls&rt&val&z& (vs&Args&Look&Ticks) &Call& ->).
rewrite Cu in Look.
pose proof(YPF(strlit "common_prefix_length")eq_refl vs b ls rt Look(set_locals ls(dec_clock u4))z _ Cu Call)as Obs.
assert(Memory:memory z=memory u4)by(exact(f_equal fst Obs)).
assert(Slice4:Yx9 u4 key len floor)by(inversion D1;subst;inversion D2;subst;exact KeySlice).
pose proof(YcF2(set_locals ls(dec_clock u4))z b _ key len floor(fun _=>False)Call Slice4
ltac:(intros a _;rewrite Memory;reflexivity)ltac:(intros a _ Bad;exact Bad))as SliceZ.
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key.
pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
apply YcGM in Cond;[|discriminate];destruct Cond as(-> &_).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in
destruct(Yfh v(eq_sym Sh))as(w& ->);clear Sh end.
eapply(YcGt true _ t live node key len floor parent);[exact(YP _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member| | | |exact SliceZ|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd.
- change(YcFE(memory z)live);rewrite Memory;exact Tree.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Len.
- split;[do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity|change(theWord(memory z node)=n2w 2);rewrite Memory;exact(eq_trans TagMem IsExt)].
Qed.
End QaKl.
Module QaKm.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 Qaa QrF QqT QaKd QaKg QaKh QN2 QaKi QaKj QaKl QaKk.
Theorem YcHM {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->YcGo start.
Proof.
intros M Base Pairs row t Seen Inputs Run On;eapply(YcHI row t);[|exact Run|exact On].
intros ds ext st u Path Push;pose proof(YcH5 ds ext row st Path)as ->.
destruct ext;[exact(YcHL start row st u M Base Pairs Seen Inputs Path Push)|exact(YcHK start row st u M Base Pairs Seen Inputs Path Push)].
Qed.
Theorem YcHN {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->(forall s,reached QG.entry_call start setter_body s ->YcFa s) ->forall row,reached QG.entry_call start Yi8 row ->YcGU row.
Proof.
intros M B Pairs Trees row At;exact(YcGq start row M B Trees(YcHM start M B Pairs)At).
Qed.
End QaKm.
Module QOC.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD QGO Qan Qcd QfE QCh Qld Qqp.
Definition YcHO(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")|_=>false end.
Example trie_allocation_checks:List.forallb(YaG YcHO YGR)(functions guestAst)=true/\
List.forallb(YaG YcHO writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcHP {F} a b(s u:state 64 F)p:code s=Yh ->excludes_site YcHO YGR a=true ->YcHO p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 trie_allocation_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcHQ {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcHO p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(Ygy out)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHP Yf3 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcHP Ymr _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcHP YmX _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcHP mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcHP YCX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcEs d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcHO(proj2 trie_allocation_checks)p u T5 Mark)as(Val&Span).
assert(Floor:YaJ(w2n YG)(globals u)).
{ destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Ynf YEk c(w2n YG) (proj1 Mc)_ YcHO(proj2 trie_allocation_checks)Marks Pure(Ybwo entry a b c M0 Base Mem Sha Sponge)p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
exists out;split;[|split;[exact Val|]];cycle 1.
- destruct Span as(h&H&Low&HighBound);destruct Floor as(h2&H2&Low2&_);rewrite H in H2;injection H2 as<-.
exists h;split;[exact H|unfold Ygy;lia].
-
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QOC.
Module QM0.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD.
Definition YcHR {F}(s:state 64 F)(handle:word 64):=exists hp root sec live out,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp/\Ygy out<=w2n handle/\(forall n,live n ->Ygy out<=w2n n) /\
holds(Y80 handle root sec)(memory s) /\YcFD(w2n hp)(memory s)live/\YgI live root.
Lemma YcHS {F}(s:state 64 F)handle:Ya s(strlit "m")handle ->YcHR s handle ->YcFa s.
Proof. intros H(hp&root&sec&live&out&Ptr&Hash&Rest);exists hp,handle,root,sec,live,out;auto. Qed.
End QM0.
Module QaKn.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ QaKU.
Theorem YcHT {F}(s t:state 64 F)hp ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists dst last,FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\Yo t last/\
w2n hp<=w2n dst/\w2n dst+16<=w2n last<=w2n Yz.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcEk YcEl _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcEl hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaD YcEn _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ysx u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yab out(n2w 40))in*.
assert(Hb:Yo b after_hash)by(unfold Yo;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaD YcEo _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ysx b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcEm=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbI k _(Ybx k 6)_ Q z t _ Cz End). }
exists after_hash,(Yab after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yo;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaKn.
Module QaKo.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import Qjg QaKn.
Example mpt_index_checks:List.forallb(entry_ok(strlit "mpt_key_scratch")Ys1)(functions guestAst)=true/\
keeps_key(strlit "mpt_key_scratch")Ys1 YEQ=true/\
List.forallb(YaG YcEr YcEq)(functions guestAst)=true/\
excludes_site YcEr YcEq YEQ=true/\
YjY[]YEQ=true/\Yhm YEQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcHU {F}(s t:state 64 F)hp:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YCX,s)=(None,t) ->exists out,w2n hp<=w2n out/\forall observer,List.forallb(YaG observer writer_family)(functions guestAst)=true ->forall p u,reached YEQ t p u ->observer p=true ->FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\YaJ(w2n out+16)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YcHT(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out&last&Out&Last&Lo&End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_index_checks as(Closed&Safe&Ex&Pure&Marks&Writes).
split;[rewrite(proj2(Yal _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(Ynf YEQ _(w2n out+16)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End QaKo.
Module QaKp.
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
Import alignment.
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD QGO Qan Qcd QfE QCh Qld Qqp QaKo.
Definition YcHV(p:prog 64):=match p with DecCall k _ f _ _=>
((bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")) ||(bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word"))|_=>false end.
Example index_workspace_checks:List.forallb(YaG YcHV YGR)(functions guestAst)=true/\
List.forallb(YaG YcHV writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcHW {F} a b(s u:state 64 F)p:code s=Yh ->excludes_site YcHV YGR a=true ->YcHV p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcHX {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcHV p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHW Yf3 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcHW Ymr _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcHW YmX _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YcHW mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YcHW YCX _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHU d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcHV(proj2 index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QaKp.
Module QaKq.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QaKp QM0 Qfu QF1 Qbb.
Definition YcHY {F}(s:state 64 F)h:=exists hp out dst,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygy out<=w2n h/\w2n dst+16<=w2n h/\holds(Y80 h(n2w 0)(n2w 0))(memory s).
Theorem YcHZ {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_mpt_new)s ->Ya s(strlit "root_node")(n2w 0) ->Ya s(strlit "secured")(n2w 0) ->evaluate(Yi guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->exists h,ret=ValWord h/\YcHY t h.
Proof.
intros M B Site R S Run.
destruct(YcHQ start s(Yi guestFn_mpt_new)M B eq_refl Site)as(out&_&Hash&hp&Ptr&Low&Hi).
destruct(YcHX start s(Yi guestFn_mpt_new)M B eq_refl Site)as(dst&_&Key&hp2&Ptr2&IndexLow&_).
rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(YcFN s t hp _ _ ret(YP _ _(proj1 M)_ _ Site)Ptr Hi R S Run)as((Ret&Room&_&G&_) &Handle).
exists hp;split;[exact Ret|exists(Yab hp(n2w 16)),out,dst;rewrite G,!FLOOKUP_UPDATE].
exact(conj eq_refl(conj Hash(conj Key(conj Room(conj Low(conj IndexLow Handle)))))).
Qed.
End QaKq.
Module QaKr.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0.
Definition YcHa:=match Yi guestFn_build_mpt_indexed with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcHb:=match YcHa with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcHc(p:prog 64):=match p with Dec i _ _(Seq(While _(DecCall k _ f _ _))_)=>bool_decide(i=strlit "i") &&bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Example installed_index_init:unique_route[binding_tail]YcHc YcHa YcHb.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaKq.
Theorem YcHd {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcHb st ->exists handle,Ya st(strlit "m")handle/\YcHY st handle.
Proof.
intros M B At;destruct(YeG _ _ _ _ _ _ installed_index_init(proj1 M)At)as(s&Site&p&u& [= <-] &Edge&_& <-).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(Yma _ _ _ _ _ _ _ _ _ _ installed_index_init C Edge)as(pc&ls&rt&v&z&Enter&Run& ->).
destruct Enter as(vs&Args&Look&Pos);cbn[OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
assert(Look0:=Look);unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Entry:reached QG.entry_call start(Yi guestFn_mpt_new)entry).
{ eapply reached_child;[exact Site|apply bound_run with(rt:=One);eexists;split;[reflexivity|exact(conj Look0 Pos)]]. }
assert(Root:Ya entry(strlit "root_node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sec:Ya entry(strlit "secured")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcHZ start entry z _ M B Entry Root Sec Run)as(handle& -> &Owned).
exists handle;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Owned].
Qed.
End QaKr.
Module QaKs.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 Qa6R QaKk.
Lemma YcHe {F}(s:state 64 F)h k a b c d ls rt:code s=Yh ->Ya s k h ->YcHR s h ->QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->YcFa(set_locals ls(dec_clock s)).
Proof.
intros C H Own(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb1b in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
apply(YcHS _ h);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Own].
Qed.
End QaKs.
Module QaKt.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1.
Definition indexed_set_call:=match Yiu with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark Yiu indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yu4:=match YcHb with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Import QaKs QaKk.
Definition YcHf:=match indexed_set_call with panLang.Call _ _ args=>args|_=>[]end.
End QaKt.
Module QO3.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QaKp QM0 Qfu QF1 Qbb QaKq.
Definition YcHg {F}(s:state 64 F)h:=exists hp out dst root sec live,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygy out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
holds(Y80 h root sec)(memory s) /\YcFD(w2n hp)(memory s)live/\YgI live root.
Lemma YcHh {F}(s:state 64 F)h:YcHg s h ->YcHR s h.
Proof.
intros(hp&out&dst&root&sec&live&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Tree&Valid).
exists hp,root,sec,live,out;split;[exact Ptr|split;[exact Hash|split;[exact Room|split;[exact Low|split;[intros n In;pose proof(NodeLow n In);lia|exact(conj Handle(conj Tree Valid))]]]]].
Qed.
Theorem YcHi {F}(s t:state 64 F)h dst w ret:code s=Yh ->YcHg s h ->YaJ(w2n dst+16)(globals s) ->FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y2C,s)=(Some(panSem.Return ret),t) ->YcHg t h.
Proof.
intros C(hp&out&d&root&sec&live&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Tree&Valid)
(hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbDn s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
exists hp,out,dst,root,sec,live;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(Y80 h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[|exact Valid]].
eapply(holds_local(YcFP hp live));[|exact Tree].
intros a(_&n&In& [->|[->|(i&Idx& ->)]]);apply Outside;right;pose proof(NodeLow n In)as Above;destruct(Tree n In)as(Header&_);assert(Cap:w2n Yz+176<dimword 64)by(vm_compute;reflexivity);
[lia|rewrite Yq by lia;lia|unfold Qw0.slot_address;rewrite Yq by lia;lia].
Qed.
End QO3.
Module QaKu.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk.
Lemma YcHj {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yiu row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->YcHg row h ->follows_route[binding_tail;seq_first]Yiu row indexed_set_call st ->Ya st(strlit "m")h/\YcHg st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YP _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcHX start row Yiu M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcHi entry z h dst i val C Own Floor Key D W Run)].
Qed.
Theorem YcHk {F}(start head row st:state 64 F)h ls rt:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yu4 head ->Ya head(strlit "m")h ->YcHg head h ->child_run Yu4 head Yiu row ->follows_route[binding_tail;seq_first]Yiu row indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt ->YcFa(set_locals ls(dec_clock st)).
Proof.
intros M B Seen H Forest Edge Path Enter.
pose proof(reached_child _ _ _ _ _ _ Seen Edge)as Row;pose proof(YcHJ _ _ _ _ _ _ _ Row Path)as Site.
assert(W:exists i,Ya row(strlit "i")i).
{ inversion Edge;subst.
match goal with G:eval head _=Some(ValWord _) |- _=>cbn[eval]in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[i]| |]|]eqn:Ix;try discriminate G;exists i;exact Ix end. }
assert(L:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(Fo:YcHg row h)by(inversion Edge;subst;exact Forest).
destruct W as(i&Ix);destruct(YcHj start row st h i M B Row ltac:(unfold Ya;rewrite L;exact H)Ix Fo Path)as(Hm&Ready).
eapply(YcHe st h(strlit "m"));[exact(YP _ _(proj1 M)_ _ Site)|exact Hm|exact(YcHh _ _ Ready)|exact Enter].
Qed.
End QaKu.
Module QaKv.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ.
Lemma YcHl {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcQ s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End QaKv.
Module QaKw.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QaKv.
Definition YcHm(p:prog 64):=match p with DecCall k _ f _(Seq a _)=>bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word") &&indexed_set_mark a|_=>false end.
Definition YcHn(p:prog 64):=match p with While _ row=>YcHm row|_=>false end.
Definition YcHo:=match YcHb with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YcHp(p:prog 64):=match p with Seq w _=>YcHn w|_=>false end.
Example indexed_loop_sites:YzL YcHn(Yi4 YcHn)YlH/\
YeY(Yi4 YcHn)QG.entry_call=[YcHo;Yu4] /\
unique_route[declaration_tail]YcHp YcHb YcHo.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example index_loop_parents:YpW YcHm Yu4.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaKw.
Module QXs.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKk QaKu QbJ QaKw QaKv QGO QaKs.
Definition YcHq(p:prog 64):=match p with panLang.Call _ _[Var Local k;_;_;_;_]=>bool_decide(k=strlit "state_mpt") ||bool_decide(k=strlit "mpt")|_=>false end.
Example all_setter_call_classes:forallb(fun p=>indexed_set_mark p||YcHq p)(YeY(YcEG(strlit "mpt_set"))QG.entry_call)=true/\
YeY indexed_set_mark QG.entry_call=[indexed_set_call].
Proof. vm_compute;split;reflexivity. Qed.
Definition YcHr {F}(start:state 64 F):=forall kind k a b c d s,k=strlit "state_mpt" \/k=strlit "mpt" ->reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->exists h,Ya s k h/\YcHR s h.
End QXs.
Module QU1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QjP QaB QqT.
Definition YcHs:=match Y2n with Dec _ _ _(Seq _ tail)=>tail|_=>Skip end.
Lemma YcHt {F}(s t:state 64 F)handle newroot ret:Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->evaluate(YcHs,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ret=ValWord(n2w 0) /\forall a,memory t a=if decide(a=handle)then Word newroot else memory s a.
Proof.
intros Hm Root E.
change(evaluate(Seq(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))_ s t ret eq_refl E)as(mid&Write&End).
destruct(header_store s mid(strlit "m")handle 0(Var Local(strlit "root"))newroot Hm Root Write)as(_&Globals&Cells).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[exact Globals|split;[reflexivity|intro a;change(memory mid a=if decide(a=handle)then Word newroot else memory s a);rewrite Cells,(proj1 WORD_ADD_0);reflexivity]].
Qed.
End QU1.
Module Q1d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Import QpC Qdr QaKP Q1r Qab Q1G Qaw Qah QeM QaKI.
Lemma YcHu {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yi guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1).
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcDL entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
exact Kind.
Qed.
End Q1d.
Module Q1T.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaP QzY QWH QjY.
Import lemmas.
Import asm.
Import alignment.
Import QZ QfT Qiy QaC QnP QU Qa7Q Q3M QLy Qfz QGr Qw0 Qoi QEz Qak QbJ QaL Qa0 QaY QaO QaKV QVf QIr QDV QQ.
Import Parameters.
Import QpC Qdr QaKP Q1r Qab Q1G Qaw Qah QeM.
Lemma YcHv {F}(s t:state 64 F)hp nib nlen child ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yi guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 2) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C Hp Nib Nlen Ch Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdU _ _(n2w 56)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&ChE);destruct(YcFB entry u hp nib nlen child ret Nd Ni Nl ChE Tail)as(Kind&Field).
exact(conj Kind Field).
Qed.
End Q1T.
Module QaKx.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF.
Example key_preserves_workspaces:call_global_check(strlit "mpt_key_scratch")(preserves_key(strlit "mpt_key_scratch")16)(Yi guestFn_mpt_nibble_key)=true/\
call_global_check(strlit "mpt_hash_scratch")(preserves_key(strlit "mpt_hash_scratch")16)(Yi guestFn_mpt_nibble_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaKx.
Module Q0C.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QaKp QaKs QaKk QaKu.
Import QO3 QaKv QaAC QaY QaB QaN QU1 Qa6R Qay Qam QaKx.
Definition YHP:=match Y2n with Dec _ _ _(Seq arm _)=>arm|_=>panLang.Skip end.
Lemma YcHw {F} k sh f args q(s t:state 64 F)ret:evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(Some(panSem.Return ret),last) /\t=YcQ s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Q0C.
Module QaKy.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QPV Qfv QaFm Qa6G Qa6H QfT Qlf Qlb Qec QlR QbJ Qah QcD Q0C.
Definition Yx4:=match YHP with If _ _ p=>p|_=>panLang.Skip end.
End QaKy.
Module Qzl.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QO3 QU1 Qoi.
Inductive trie_block_kind:=hashed_block|leaf_block|extension_block|branch_block.
Definition Ydr kind:N:=match kind with hashed_block=>32|leaf_block=>64|extension_block=>56|branch_block=>176 end.
Definition Yn5 kind:word 64:=n2w(match kind with hashed_block=>0|leaf_block=>1|extension_block=>2|branch_block=>3 end).
Definition Yke(limit:N)(live:word 64->Prop)(kind:word 64->trie_block_kind):=
(forall n,live n ->w2n n+Ydr(kind n)<=limit) /\
(forall a b,live a ->live b ->a<>b ->w2n a+Ydr(kind a)<=w2n b \/w2n b+Ydr(kind b)<=w2n a).
Definition YhB(kinds:word 64->trie_block_kind)base newkind n:=if decide(n=base)then newkind else kinds n.
Lemma YcHx live kinds base hi k:Yke(w2n base)live kinds ->w2n base+Ydr k<=hi ->Yke hi(fun x=>live x \/x=base)(YhB kinds base k).
Proof.
intros(Fit&Sep)Room;assert(Old:forall n,live n ->YhB kinds base k n=kinds n).
{ intros n In;unfold YhB;destruct(decide _)as[->|];[|reflexivity].
specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia. }
assert(New:YhB kinds base k base=k)by(unfold YhB;destruct(decide _);congruence).
split.
- intros n[In| ->];[rewrite Old by exact In;specialize(Fit _ In);lia|now rewrite New].
- intros a b[A| ->] [B| ->]Ne;[rewrite !Old by assumption;exact(Sep a b A B Ne)|rewrite Old,New by assumption;left;exact(Fit a A)|rewrite New,Old by assumption;right;exact(Fit b B)|contradiction].
Qed.
Definition YcHy kinds live a:=exists n:word 64,live n/\(a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=Qw0.slot_address n i|_=>False end).
Definition YHS(live:word 64->Prop) (kind:trie_block_kind) (m:YyE)n:=match kind with|extension_block=>YgI live(theWord(m(n+n2w 48)%w))
|branch_block=>forall i,i<16 ->YgI live(Ynn m n i)|_=>True end.
Definition YlK(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YcHy kinds live;holds:=fun m=>forall n,live n ->theWord(m n)=Yn5(kinds n) /\YHS live(kinds n)m n|}.
intros m m' Same Graph n In;destruct(Graph n In)as(Tag&Edges);split;[rewrite Same;[exact Tag|exists n;tauto]|].
destruct(kinds n)eqn:Kind;cbn[YHS]in*;try exact I.
- rewrite Same;[exact Edges|exists n;split;[exact In|right;rewrite Kind;reflexivity]].
- intros i Lt;unfold Ynn;rewrite Same;[exact(Edges i Lt)|exists n;split;[exact In|right;rewrite Kind;exists i;auto]].
Defined.
Lemma YcHz limit kinds live m:Yke limit live kinds ->holds(YlK kinds live)m ->YcFD limit m live.
Proof.
intros(Fit&_)Graph n In;destruct(Graph n In)as(Tag&Edges);specialize(Fit n In);rewrite Tag.
destruct(kinds n);cbn[Ydr YHS]in*;split;[lia| |lia| |lia| |lia|];split;first[discriminate|intros;split;assumption|intros _ Bad;exfalso;apply Bad;reflexivity|intros Bad;exfalso;apply Bad;reflexivity|intros _ _ Bad;exfalso;apply Bad;reflexivity].
Qed.
End Qzl.
Module QaKz.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QO3 QU1 Qoi Qzl QjP QaY Qfu QaB.
Lemma YcI0 k n(a:word 64):w2n n+Ydr k<=dimword 64 ->
(a=n \/match k with extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=Qw0.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n n+Ydr k.
Proof.
intros Fit[->|Edge];[destruct k;cbn;lia|];destruct k;cbn[Ydr]in*;try contradiction.
- subst a;rewrite Yq by lia;lia.
- destruct Edge as(i&Lt& ->);unfold Qw0.slot_address;rewrite Yq by lia;lia.
Qed.
Lemma YcI1 limit kinds live n:limit<=dimword 64 ->Yke limit live kinds ->live n ->kinds n=leaf_block ->Yin(cells(YlK kinds live))(fun a=>a=(n+n2w 48)%w \/a=(n+n2w 56)%w).
Proof.
intros Lim(Fit&Sep)In K a(b&Is&Edge)W.
pose proof(Fit n In)as Ncap;rewrite K in Ncap;cbn[Ydr]in Ncap.
destruct(decide(b=n))as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|[]];destruct W as[Eq|Eq];apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
- pose proof(YcI0(kinds b)b a ltac:(specialize(Fit b Is);lia)Edge)as Range.
destruct(Sep b n Is In Ne)as[Before|After];try rewrite K in After;cbn[Ydr]in*;destruct W as[->| ->];rewrite Yq in Range by lia;lia.
Qed.
Definition YcI2:=Seq(panLang.Store(increment(strlit "node")(n2w 48))(Var Local(strlit "vptr")))
(Seq(panLang.Store(increment(strlit "node")(n2w 56))(Var Local(strlit "vlen")))(panLang.Return(Var Local(strlit "node")))).
Theorem YcI3 {F}(s t:state 64 F)limit kinds live n ptr len ret:limit<=dimword 64 ->Yke limit live kinds ->live n ->kinds n=leaf_block ->holds(YlK kinds live)(memory s) ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcI2,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\globals t=globals s/\holds(YlK kinds live)(memory t).
Proof.
intros Lim Blocks In K Own N P L E;unfold YcI2 in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(Yl7 v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
eapply(Y3k(YlK kinds live)_(memory s)(memory v));[|exact(YcI1 limit kinds live n Lim Blocks In K)|exact Own].
intros a No;rewrite S2,S1;repeat destruct(decide _);intuition congruence.
Qed.
End QaKz.
Module QZo.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QaKp QM0 Qfu QF1 Qbb QaKq QO3 Qzl QaKz.
Definition YcI4 {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\
Ygy out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\
holds(Y80 h root sec)(memory s) /\Yke(w2n hp)live kinds/\holds(YlK kinds live)(memory s) /\YgI live root.
Lemma YcI5 {F}(s:state 64 F)h:YcI4 s h ->YcHg s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Handle&Blocks&Graph&Child).
exists hp,out,dst,root,sec,live;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj Handle(conj(YcHz _ _ _ _ Blocks Graph)Child))))))))).
Qed.
End QZo.
Module QaL0.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QqT QOC Quy Qrr QCh QeM QaS QdD QM0 QO3 QU1 Q1d Q1T Q1G QVf Q1r Qaw Qa2 QrF QZo QaKx Qzl QaKz.
Lemma YcI6 hp kinds live out:Yke(w2n hp)live kinds ->
(forall n,live n ->Ygy out<=w2n n) ->owned_below(YlK kinds live)hp/\Yx3(YlK kinds live)Yc9 Yc8 out.
Proof.
intros(Fit&_)Above.
assert(Range:forall a,cells(YlK kinds live)a ->Ygy out<=w2n a/\w2n a+8<=w2n hp).
{ intros a(n&In&Edge);specialize(Fit n In);specialize(Above n In).
destruct(YcI0(kinds n)n a ltac:(pose proof(w2n_lt hp);lia)Edge);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YcFT;intros a R;exact(proj1(Range a R))].
Qed.
End QaL0.
