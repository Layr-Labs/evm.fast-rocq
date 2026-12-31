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
Module QaJz.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qgb.
Import Parameters.
Definition YcCQ:=sourceBase-8.
Definition YcCR(address:N):=1+(heapEnd+39-N.max YcCQ address)/40.
Definition YcCS:=Eval vm_compute in YcCR 0.
End QaJz.
Module QaK0.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qgb QmP Qdd.
Import Parameters.
Import Qnj QbZ QaJz QaJF.
Definition YcCT:=4+(4+Yne YqZ YaE0)*YcCS.
Definition YcCU:=Eval vm_compute in(2+(2+(2+(1+(YcAK+(1+(YcCT+2))))))).
Local Opaque Yne.
End QaK0.
Module QaK1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QmT QU QJ.
Open Scope N_scope.
Import QgB Qa6F QaO.
Import asm.
Local Opaque evaluate.
Import QaB Q1e QaFn Qab QaR.
Import FunctionalExtensionality.
Definition YcCV {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->exists n,Ya s(strlit "node")n.
Lemma YcCW {F}:@YcCV F Yrb.
Proof.
intros s t E;let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma YcCX {F} k sh e p:k<>strlit "node" ->@YcCV F p ->@YcCV F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(YdW _ _ _ _ _ _ E)as(val&z&_&B&_).
destruct(P _ _ B)as(n&N);exists n;unfold Ya in*;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma YcCY {F}:@YcCV F Ydy.
Proof.
repeat(apply YcCX;[discriminate|]).
intros s t E;destruct(Yqq _ _ _ _ E)as(u&Reset&Rest).
destruct(Yqq _ _ _ _ Rest)as(v&Choice&Tail).
destruct(YcCW u v Choice)as(n&N);exists n;unfold Ya in*.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(Ybf(strlit "node")p eq_refl s u None Reset I)in N end;exact N.
Qed.
End QaK1.
Module QaK2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6E QmT QaM QJ QU.
Open Scope N_scope.
Import QbB.
Definition YcCZ {F}(s:state 64 F):=Ya s(strlit "go")(n2w 0) \/Ya s(strlit "go")(n2w 1).
Definition YcCa(p:prog 64):bool:=match p with|Assign Local key(panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post YcCa[strlit "go"]Ydy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcCb {F}(s t:state 64 F):YcCZ s ->evaluate(Ydy,s)=(None,t) ->YcCZ t.
Proof.
intros Old Run;refine(Yb1A Ydy s[strlit "go"]YcCZ _ YcCa _ Ydy insert_flag_writes s t(reached_root _ _)Run Old).
- intros a b S;unfold YcCZ,Ya;rewrite(S _(or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold YcCa in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];destruct(YcZ _ _ _ _ E)as(v& [= <-] & ->);unfold YcCZ,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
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
Import QT QmT QU QQ QJ.
Open Scope N_scope.
Import QgB Qa6F QgE.
Import asm.
Local Opaque evaluate.
Import QaFf QaB QnL Q1e QaFk QaFn QaFl Qab QaR.
Import FunctionalExtensionality.
Import QhE.
Import Parameters.
Lemma YcCc {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Yrb,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in Yrb in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(Ym8 _ _ _ _ Guard)in E;destruct(YdW _ _ _ _ _ _ E)as(val&fin&Read&_).
destruct(Ya7K false(increment(strlit "node")(n2w 0))s val(proj2 Map)Read)as(addr&A&R).
rewrite(Ybg _ _ _ _ N),(proj1 WORD_ADD_0)in A;injection A as<-;lia.
Qed.
Lemma YcCd {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Ydy,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4(destruct(YdW _ _ _ _ _ _ Run)as(?x& ?u& ?Read&Tail&_);clear Run;rename Tail into Run).
destruct(Yqq _ _ _ _ Run)as(v&Reset&Rest).
destruct(Yqq _ _ _ _ Rest)as(z&Choose&Last).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(YcCc st z node);[exact Map| |exact Choose]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition YcCe:=heapEnd+24.
Lemma YcCf {F}(s t:state 64 F)a:mapped s ->Ybuc s ->evaluate(Ydy,s)=(None,t) ->~inactive(strlit "go")t ->memory t a<>memory s a ->w2n a<YcCe.
Proof.
intros Map Cur Run On Changed;destruct(Ybun s t(proj1 Map)Cur Run)as[Off|(_&node&slot&N&S&Foot)];[contradiction|].
pose proof(YcCd s t node Map N Run)as Bound.
rewrite Foot in Changed;destruct(bool_decide(Ybud slot node a))eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]]_];unfold YcCe,word_add;rewrite w2n_n2w;change(heapEnd)with 33806089704 in*;change(dimword 64)with 18446744073709551616;change(w2n(n2w 8:word 64))with 8||change(w2n(n2w 16:word 64))with 16||change(w2n(n2w 24:word 64))with 24;rewrite N.mod_small by lia;lia.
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
Import Ast.
Import QT QnQ QcW QU QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Q1e QaFk QaFn QaFo Qab QaR.
Import FunctionalExtensionality.
Definition YcCg(slot node:word 64):N:=if bool_decide(slot=n2w 0)then w2n node else if bool_decide(node=n2w 0)then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma YcCh slot node:YcCg slot node<3*dimword 64.
Proof. unfold YcCg;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma YcCi m slot node slot' node': (slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) -> (slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->YcCg slot node=YcCg slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold YcCg;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0))eqn:S0;destruct(bool_decide(slot'=n2w 0))eqn:S1;destruct(bool_decide(node=n2w 0))eqn:N0;destruct(bool_decide(node'=n2w 0))eqn:N1;repeat match goal with H:bool_decide ?P=true|- _=>apply bool_decide_spec in H|H:bool_decide ?P=false|- _=>let N:=fresh in assert(N:~P)by(intro K;pose proof(proj2(bool_decide_spec P)K);congruence);clear H end;intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot')by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node)by auto;assert(B:m slot=panSem.Word node')by auto;congruence.
Qed.
Definition YcCj {F}(s:state 64 F)k:word 64:=n2w(YNL s k).
Lemma YKM {F}(s:state 64 F)k w:Ya s(strlit k)w ->YcCj s k=w.
Proof. intro H;unfold YcCj,YNL;rewrite(Yxd w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition YcCk {F}(s:state 64 F):=YcCg(YcCj s "slot")(YcCj s "node").
Definition YcCl:=map strlit["level";"result"].
Definition YcCm:=3*dimword 64.
Definition YcCn {F}(s:state 64 F):=YcCk s+YcCm*encode_slots YcCl s.
Definition YcCo:=YcCm*Ybv0 YcCl.
Lemma YcCp {F}(s:state 64 F):YcCn s<YcCo.
Proof.
unfold YcCn,YcCo,YcCm,YcCk;pose proof(YcCh(YcCj s "slot")(YcCj s "node")).
pose proof(Ybv1 YcCl s);change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YcCq {F}(s:state 64 F):Ybuc s ->let p:=YcCj s "slot" in let n:=YcCj s "node" in p<>n2w 0 ->n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros[(p&n&P&N&H)|N];cbv zeta;rewrite(YKM _ _ _ N).
- rewrite(YKM _ _ _ P);auto.
- contradiction.
Qed.
Lemma YcCr {F}(s u:state 64 F):Ybuc s ->Ybuc u ->memory s=memory u ->YcCn s=YcCn u ->encode_slots(map strlit["node";"slot";"level";"result"])s=encode_slots(map strlit["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold YcCn in Eq.
pose proof(YcCh(YcCj s "slot")(YcCj s "node"))as L.
pose proof(YcCh(YcCj u "slot")(YcCj u "node"))as R.
fold(YcCk s)in L;fold(YcCk u)in R;unfold YcCm in Eq.
change(dimword 64)with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots YcCl s=encode_slots YcCl u)by lia.
assert(Label:YcCk s=YcCk u)by lia.
pose proof(YcCq s S)as Cs;pose proof(YcCq u U)as Cu;rewrite<-Mem in Cu.
destruct(YcCi _ _ _ _ _ Cs Cu Label)as[Slot Node].
unfold YcCj in Slot,Node;apply(f_equal w2n)in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall(st:state 64 F)key,YNL st key<dimword 64).
{ intros st key;unfold YNL,Yva;destruct(FLOOKUP(locals st)(strlit key))as[[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(YNL s "node"+dimword 64*(YNL s "slot"+dimword 64*encode_slots YcCl s)=YNL u "node"+dimword 64*(YNL u "slot"+dimword 64*encode_slots YcCl u)).
rewrite Slot,Node,Reg;reflexivity.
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
Import QT QmT QiN QcW QU Qb4 QQ QJ Qap.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QnL Q1e QaFk QaFn QaFm QaFp QaFo QaFr QaFu Qab Qdd QmP Qaz QaR.
Import FunctionalExtensionality.
Import QaFv QaK2 QaK3 QaK4.
Definition YcCs:=map strlit["node";"slot";"level";"result"].
Lemma YcCt {F}(s:state 64 F)xs ys:encode_slots(xs++ys)s=encode_slots xs s+Ybv0 xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn[List.app encode_slots];rewrite IH.
unfold Ybv0;cbn[List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition Y2B {F}(entry s:state 64 F):=Ybve entry s/\Ya s(strlit "go")(n2w 1).
Lemma YcCu {F}(entry s u:state 64 F):Y2B entry s ->Y2B entry u ->encode_slots YcCs s=encode_slots YcCs u ->Ybvf s=Ybvf u ->set_clock(clock s)u=s.
Proof.
intros[S Go] [U Go']Index Env;apply(Ybvg entry s u S U);[|exact Env].
change(encode_slots(YcCs++[strlit "go"])s=encode_slots(YcCs++[strlit "go"])u).
rewrite !YcCt,Index;cbn[encode_slots];rewrite(Yxd w2n _ _ _ Go),(Yxd w2n _ _ _ Go');reflexivity.
Qed.
Definition YcCv:=1+(1+YcCe)*YcCo.
Definition YcCw:=4+(4+Yne Ydy YaDy)*YcCv.
Local Opaque YcCe occupied_prefix Ybuu Ybv0 encode_slots Ydy Yne.
Theorem YcCx {F} (s:state 64 F):mapped s ->Ybuc s ->Ybuz Ybuy s ->Ya s(strlit "go")(n2w 1) ->Qb4.Ybr s(While YeD Ydy)YcCw.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:Y2B s s)by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(Ybvd YE YeD Ydy(Y2B s) (fun st=>occupied_prefix(N.to_nat YcCe)(memory st))YcCn Ybvf YcCo(Yne Ydy YaDy)Yb11(fun st H=>proj1(proj1 H)) (fun st _=>YcCp st) (fun a b Sa Sb Lab Env=>YcCu s a b Sa Sb(YcCr a b(proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env)Lab)Env))as Bound.
assert(Step:forall st res u,Y2B s st ->0<clock st ->evaluate(Ydy,dec_clock st)=(res,u) ->Yku res=true -> (Y2B s u/\occupied_prefix(N.to_nat YcCe)(memory u)<=occupied_prefix(N.to_nat YcCe)(memory st) /\ (occupied_prefix(N.to_nat YcCe)(memory u)=occupied_prefix(N.to_nat YcCe)(memory st) ->Ybvf u=Ybvf st)) \/Yan YeD u=false).
{ intros st res u[(Map&Link&Slots&Frame)Flag]_ E Repeats.
destruct res as[o|];[destruct o;try discriminate Repeats;exfalso;exact(Ybvj _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u))as[Off|Live].
- right;unfold Yan;cbn[YeD YvE eval];unfold inactive,Ya in Off;rewrite Off;reflexivity.
- left;destruct(Ybux st u(proj1 Map)Link E Live)as[Next Clear].
split.
+split;[|destruct(YcCb(dec_clock st)u(or_intror Flag)E)as[Z|One];[contradiction|exact One]].
split;[exact(YI _ _ _ _ E Map)|split;[exact Next|split;[exact(Ybv3 Ybuy(dec_clock st)u Slots E)|]]].
intros key Out;rewrite(Ybv8 _ _ E key Out);exact(Frame key Out).
+split;[exact(Ybus _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a))as[Eq|Diff];[exact Eq|].
pose proof(YcCf(dec_clock st)u a Map Link E Live Diff)as Inside.
pose proof(Ybut(N.to_nat YcCe) (memory st) (memory u)Clear(N.to_nat(w2n a)) (Ybuv _ _ Inside)ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(YbvX(dec_clock st)u(proj1 Map)E)as[Stop|Unchanged];[contradiction|].
unfold Ybvf;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold YcCw,YcCv.
change(YE(While YeD Ydy))with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap(N.to_nat YcCe)(memory s))as Cap;rewrite N2Nat.id in Cap;exact Cap.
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
Import QN QT QmT QiN QU Qb4 Qa0Y QO8 QQ QJ Qap.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Q1e QaFk QaFn QaFo Qab Qdd QmP Qaz QaR.
Import FunctionalExtensionality.
Import QaFv Qa6R QaK1 QaK5 Qa7m QG.
Definition YcCy:=declaration_work Yb29(1+YcCw+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque YcCw.
Theorem YcCz {F} (s:state 64 F)node level:mapped s ->Ya s(strlit "node")node ->Ya s(strlit "level")level ->Qb4.Ybr s(Yh guestFn__mpt_insert_node)YcCy.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply YTY.
cbn[Yb29 Yb28 Yb27 after_declarations];intros x[= <-]y[= <-]z[= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:Ybuz Ybuy entry).
{ intros key K;cbn[Ybuy List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:Ybuc entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(YaIW(While YeD Ydy)_ entry t r k _ _ E NT W).
apply(YcCx entry M Link Scalars);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qbt.
Lemma YcD0 {F} (s:state 64 F)iterations:1<=iterations ->mapped s ->(~exists n,Ya s(strlit "node")n) ->Qb4.Ybr s(While YeD Ydy) (4+(4+Yne Ydy YaDy)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=Yne Ydy YaDy).
assert(B:k<=YE(While YeD Ydy)+(YE(While YeD Ydy)+price)*1).
{ eapply(Yn7 YE YeD Ydy(fun st j=>st=s/\j=1)price); [|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos B Ok;split;[intros h H;exact(Yb11(dec_clock s)_ _ _ M B Ok H)|].
destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Ybvj _ _ B)|exact(Bad(YcCY(dec_clock s)u B))]. }
change(YE(While YeD Ydy))with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent YcCw.
Lemma YcD1 {F} (s:state 64 F)level:mapped s ->Ya s(strlit "level")level ->Qb4.Ybr s(Yh guestFn__mpt_insert_node)YcCy.
Proof.
intros M L;destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[n N]|Bad].
- exact(YcCz s n level M N L).
- rewrite insertion_prologue_checked;apply YTY.
cbn[Yb29 Yb28 Yb27 after_declarations];intros x[= <-]y[= <-]z[= <-].
intros r t k E NT W;eapply YaIW;[|exact E|exact NT|exact W].
apply(YcD0 _ YcCv);[unfold YcCv;lia|exact M|];intros(n&N);apply Bad;exists n.
unfold Ya in*;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem YcD2 {F} (start:state 64 F):code start=Yi ->YbY QG.entry_call start(Yh guestFn__mpt_insert_node)YcCy.
Proof.
intros C s r t k Site M;destruct(YbH0 start s C Site)as(n&K&Zero&Bound).
exact(YcD1 s(n2w 0)M Zero r t k).
Qed.
End QaK6.
Module QjR.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qgb QmT.
Import Parameters.
Import Qnj QbZ QbQ QoB QaK0 QaK6.
Definition YcD3:=fold_left YRi Yb0z(Yb0u|+ (strlit "_mpt_insert_node",YcCy) |+ (strlit "_mpt_delete_node_body",YcCU)).
Definition YcD4:=Eval vm_compute in match YaN YcD3(strlit "mpt_set")with Some n=>n|None=>0 end.
Lemma YcD5:YaN YcD3(strlit "mpt_set")=Some YcD4.
Proof. vm_compute;reflexivity. Qed.
End QjR.
Module QjU.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 QjK QyM.
Import HostMemory.
Import FrameIterationWork.
Import Ql4 Qk8 Qyw Qva QaFJ QaFK QyR Qqm QxZ QaJN QjL QgV QCD QaR.
Import words.
Import Qa4 QBW Qex Qa3.
Import Parameters.
Import QCD QjR.
Definition YcD6:=YbsJ YcD4 YcAX Yasp.
Definition YcD7:=Eval vm_compute in match YcD6 with Some n=>n|None=>0 end.
Lemma YcD8:YcD6=Some YcD7.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybqv Ybt7 YcAv Ybt8 YbsJ Y9g Ybqy Ybt5.
End QjU.
Module QaK7.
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
Import QbI.
Import asm.
Import Qtb QPa QG QBV QmR.
Definition YcD9 a f args names:=if bool_decide(f=Yb34 a)then(match a with ScratchMark=>YbM0 args|FrameMark=>false end) ||match args with[e]=>Yb37 a e names|_=>false end else true.
Fixpoint record_sources a names(p:prog 64):bool:=match p with|Seq l r=>record_sources a names l&&record_sources a(Yb3C l names)r|If _ l r=>record_sources a names l&&record_sources a names r|While _ b=>record_sources a(Yb3C b names)b|Dec k _ e b=>record_sources a(Yb39 a k e names)b|DecCall k _ f args b=>YcD9 a f args names&&record_sources a(erase_mark k names)b|panLang.Call(Some(_,Some(_, (k,b))))f args=>YcD9 a f args names&&record_sources a(erase_mark k names)b|panLang.Call _ f args=>YcD9 a f args names|_=>true end.
Definition YcDA a(d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a[] (fst(snd(snd d))).
Example checked_record_sources a:forallb(YcDA a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YcDB {F} a(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->record_sources a[]b=true.
Proof.
intros C(vs&V&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof(checked_record_sources a)as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Section Records.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Let origin v:=exists p s e,reached root start p s/\Yb3I p e/\Yb36 a e=true/\eval s e=Some v.
End Records.
End QaK7.
Module QaK8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QkC QiP QBV Qtb QkU QzD.
Local Opaque guestAst Yi evaluate.
Import QaK7 Qoz QPa.
Import alignment.
Definition YcDC(sp w:word 64):bool:= (scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).
Lemma YcDD sp w:YcDC sp w=true<->YYZ sp w.
Proof. unfold YcDC,YYZ;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change(2^3)with 8;tauto. Qed.
End QaK8.
Module QaK9.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qaq QAE.
Lemma YcDE p f args:complete_pairs p=true ->YN p f args ->YbfR f args=true.
Proof.
destruct p;cbn[YN];try contradiction;intros Checked[<- <-].
- destruct o as[[dest handler]|];[destruct handler as[[name[key tail]]|]|];cbn[complete_pairs]in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn[complete_pairs]in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.
Lemma YcDF args:YbfR(strlit "scratch_release")args=true ->args=[Var Local(strlit "mark")].
Proof.
change((match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true ->args=[Var Local(strlit "mark")]).
destruct args as[|e[|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.
Lemma YcDG args:YbfR(strlit "frame_mem_release")args=false.
Proof. reflexivity. Qed.
End QaK9.
Module QcE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QG QkC Qg0 QiP QBV Qtb QkU QzD QA2 QmR QaJ.
Local Opaque guestAst Yi evaluate.
Import QaK7 Qoz QPa QaJx.
Import alignment.
Import QaK8 Qa6q.
Import extra.
Import Qai Qci QaK9 QbF.
Definition YcDH {F} tag(s:state 64 F) :=match YcCO s(Yb5s tag),YcCO s(Yb5t tag)with|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) &&YcDC scratch frame|_,_=>true end.
Lemma YcDI {F} tag(s:state 64 F)scratch frame:eval s(Yb5s tag)=Some(ValWord scratch) ->eval s(Yb5t tag)=Some(ValWord frame) ->YcDH tag s=true ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ YYZ scratch frame.
Proof.
intros S Fm;unfold YcDH;rewrite(YcCP _ _ _ S),(YcCP _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,YcDD.
change(2^3)with 8;tauto.
Qed.
Definition YcDJ {F} (start:state 64 F):=forall tag s,reached QG.entry_call start(YbfU tag)s ->YB QG.entry_call start(clock s+1) ->YA QG.entry_call start(clock s+1) ->YcDH tag s=true.
Lemma YcDK {F} root(start:state 64 F)lo hi:lo<=hi ->YB root start lo ->YA root start lo ->YB root start hi/\ YA root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.
Lemma YcDL {F} (start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YcDJ start ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YB QG.entry_call start lower/\YA QG.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+intros ->;refine(Ywo start M B p s args b ls sh w Site _(N.le_0_l _)Enter W);destruct p;exact Here.
+pose proof(YcDE _ _ _ Check Here)as Form.
split.
*intros ->;rewrite YcDG in Form;discriminate.
*intros ->;apply YcDF in Form;subst args.
apply(YbMI QG.entry_call start s p b ls sh w hp fp sp(proj1 M)eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(Ymi start st(DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1)M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(YcDK QG.entry_call start(lower+1) (clock s+1)ltac:(lia)Prior Pairs)as[P R].
exact(YcDI tag s scratch frame S Fm(Checked tag s At P R)).
Qed.
Theorem Yf6 {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YcDJ start ->YB QG.entry_call start 0/\YA QG.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->YB QG.entry_call start lower/\ YA QG.entry_call start lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- split.
+intros p s f args b ls sh _ At _ _ Low;pose proof(Yay _ _ _ _ At);lia.
+intros tag s scratch frame At Low;pose proof(Yay _ _ _ _ At);lia.
- destruct(IH(fuel-1)ltac:(lia) (lower+1)ltac:(lia))as[Prior Pairs].
exact(YcDL start lower M B Sites Prior Pairs). }
apply(R(clock start+1)0);lia.
Qed.
End QcE.
Module Q6M.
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
Import QT QN QY QJ Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbA.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).
Theorem YcDM(x:prog 64*state 64 F) :forall t,evaluate x=(target,t) ->exists label e u,reached(fst x)(snd x)(Raise label e)u/\ label=tag/\eval u e=Some err.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);intros t Run;cbn[fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->exists label e v,reached p s(Raise label e)v/\label=tag/\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(YOf _ _ _ _ Edge)z Body)as(label&e&v&R&T&E).
exists label,e,v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|auto]. }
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
End Q6M.
Module QaKA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QJ QbP Qdg Qf0 QaH Qoz QbF.
Import panSem panProps.
Import QaEr QG Qaf QaM QU.
Local Opaque root_open YP0 after_open_site preparation evaluate Yi.
Import words.
Import finite_map.
Import asm.
Import Qak.
Definition YcDN:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:YbqC=If YcDN YbqB panLang.Skip.
Proof. reflexivity. Qed.
Lemma YcDO {F} (s t:state 64 F):child_run YbqC s YbqB t ->s=t/\ Ya s(strlit "perr")(n2w 1).
Proof.
rewrite child_revert_shape;intro Step;inversion Step;subst.
destruct(negb(bool_decide(w=n2w 0)))eqn:On in H4;[|discriminate H4].
split;[reflexivity|].
change((match FLOOKUP(locals t)(strlit "perr")with|Some(Val(Word a))=>Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0)) |_=>None end)=Some(ValWord w))in H5.
destruct(FLOOKUP(locals t)(strlit "perr"))as[[[a]| | ]|]eqn:A;try discriminate H5.
destruct(bool_decide(a=n2w 1))eqn:Same.
- apply bool_decide_spec in Same;subst a;exact A.
- injection H5 as<-;discriminate On.
Qed.
Theorem YcDP {F} (start s:state 64 F):code start=Yi ->reached QG.entry_call start(YbfU child_pair)s ->exists en failed,reached QG.entry_call start Ya1 en/\ evaluate(Ya1,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as(A&B&D&E&_).
destruct(YkS _ _ _ _ _ A C Path eq_refl)as(u1&P1&X1).
destruct(YkS _ _ _ _ _ B C P1 eq_refl)as(u2&P2&X2).
destruct(YkS _ _ _ _ _ D C P2 eq_refl)as(u3&P3&X3).
destruct(YkS _ _ _ _ _ E C P3 eq_refl)as(u4&P4&X4).
destruct(YcDO _ _ X2)as[_ Value].
assert(Local:locals u2=locals u3).
{ unfold YbqC,YkP in X3;inversion X3;subst;reflexivity. }
unfold Ya in Value;rewrite Local in Value.
assert(Decl:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya1,One)))by(vm_compute;reflexivity).
unfold YKI in X4;inversion X4;subst.
- match goal with Entry:QJ.entry_call u4 _ _ _ _ _|- _=>destruct Entry as(vs&Args&Look&_)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ P4)Decl Look)as Eq;discriminate Eq.
- cbn[set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:QJ.entry_call u4 _ _ _ _ _|- _=>pose proof Entry as(vs&Args&Look&Time)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ P4)Decl Look)as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End QaKA.
Module QaKB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qaf QJ Qav Qdg Qlo Q6M QaKA QbF Qoz QG.
Theorem YcDQ {F} (s t:state 64 F) :code s=Yi ->evaluate(Ya1,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(YcDM(strlit "EvmErr") (ValWord(n2w 1)) (Ya1,s)t Run)as(label&e&u&At& -> &Value).
pose proof(YaU YbRD YbRG closed_preparation_members Ya1 s(Raise(strlit "EvmErr")e)u C preparation_revert_source_check At)as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false)in Excluded.
destruct e;try discriminate Excluded.
cbn[eval]in Value;injection Value as ->;discriminate Excluded.
Qed.
Theorem YcDR {F} (start s:state 64 F) :code start=Yi ->~reached QG.entry_call start(YbfU child_pair)s.
Proof.
intros C Path;destruct(YcDP start s C Path)as(en&failed&At&Run).
exact(YcDQ en failed(YJ _ _ C _ _ At)Run).
Qed.
End QaKB.
Module Qb7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QG QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4.
Import HostMemory.
Import FrameIterationWork.
Import Qva Qqm QxZ QgV QCD QaR.
Import words.
Import Qa4 QBW Qex Qa3.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QG QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4.
Import HostMemory.
Import FrameIterationWork.
Import Qva Qqm QxZ QgV QCD QaR.
Import words.
Import Qa4 QBW Qex Qa3.
Import Parameters.
Import QCD QBW QzD QaKB QcE Qai QbF Qoz.
Definition Yg7 {F} (start:state 64 F):=forall tag s,tag<>child_pair ->reached QG.entry_call start(YbfU tag)s ->YB QG.entry_call start(clock s+1) ->YA QG.entry_call start(clock s+1) ->YcDH tag s=true.
Lemma Yf7 {F} (start:state 64 F):panSem.code start=Yi ->Yg7 start ->YcDJ start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate)At Prior Saved).
- exact(Live Yb5r s ltac:(discriminate)At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate)At Prior Saved).
- exfalso;exact(YcDR start s C At).
Qed.
End Qb7.
Module QaKC.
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
Import QT QU QN Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgE.
Import Parameters.
Import alist.
Import Qaa QJ QU Qa7U Qgb QKJ.
Import Parameters.
Import QaDV QaP Qlg.
Import extra.
Definition YcDS(q:word 64) (limit:N) :heap_assertion.
Proof.
refine {|cells:=fun a=>a=(q+n2w 8)%w \/a=(q+n2w 16)%w \/a=(q+n2w 32)%w;holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node/\ ((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/ (m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit/\ exists slot,m(q+n2w 32)%w=panSem.Word slot/\ w2n slot<16)) |}.
intros m m' Same(node&Value&Shape);exists node.
rewrite(Same _(or_introl eq_refl)),(Same _(or_intror(or_introl eq_refl))), (Same _(or_intror(or_intror eq_refl)));auto.
Defined.
Local Lemma YcDT {F}(s:state 64 F)q tag w:Ya s Ybw q ->memory s(q+n2w 16)%w=panSem.Word tag ->eval s Yb9y=Some(ValWord w) ->w=(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold Yb9y in G.
set(e:=panLang.Load One(increment Ybw(n2w 16)))in G.
cbn[eval]in G;fold e in G.
destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YSJ _ _ _ _ _ T Cell R)in G.
cbn[word_cmp ValWord]in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.
Local Lemma YcDU {F}(s:state 64 F)q node slot a:Ya s Ybw q ->Ya s(strlit "fnode")node ->memory s(q+n2w 32)%w=panSem.Word slot ->eval s Yb9r=Some(ValWord a) ->a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold Yb9r in A;cbn[eval extra.OPT_MMAP]in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot)as[v|]eqn:R;[|discriminate].
rewrite(YSJ _ _ _ _ _ T Cell R)in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a))in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.
Theorem YcDV {F}(s:state 64 F)q node res fp limit:Ya s Ybw q ->Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->memory s(q+n2w 8)%w=panSem.Word node ->holds(YcDS q limit)(memory s) ->limit<=w2n fp ->Ybie s fp.
Proof.
intros T Nn R Cell(nd&Stored&Cases)Bound;rewrite Cell in Stored;injection Stored as<-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp)as Fit.
destruct Cases as[(Tag&Room)|(Tag&Room&slot&S&Small)];rewrite(YcDT _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite Yo by lia;lia.
- change(forall a,eval s Yb9r=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(YcDU _ _ _ _ _ T Nn S A),Yo by lia;lia.
Qed.
End QaKC.
Module QwW.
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
Import QT QU QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8 QgE.
Import Parameters.
Import alist.
Import QJ QU Qgb.
Import Parameters.
Import QaP.
Import extra.
Import QaKC Qa6 QJd.
Definition YcDW {F}(s:state 64 F) (extension:bool)limit:=exists node,Ya s(strlit "node")node/\ if extension then w2n node+56<=limit/\ exists seg len,Ya s(strlit "seg")seg/\ Ya s(strlit "sl")len else w2n node+176<=limit/\ exists idx,Ya s(strlit "idx")idx/\ w2n idx<16.
Lemma YcDX {F} ext(s t:state 64 F)q parent limit:Ya s(Yb91 ext)q ->Ya s Ybw parent ->YcDW s ext limit ->evaluate(Yb8o(Yb91 ext),s)=(None,t) ->holds(YcDS q limit)(memory t).
Proof.
intros Q T(node&Nn&Inputs)E;exists node.
destruct ext.
- destruct Inputs as(Room&seg&len&S&L).
destruct(Yb8x _ _ _ _ _ _ _ Q T Nn S L E)as(_&_&_&Mem).
split;[|left;split;[|exact Room]];rewrite Mem,YV0;try reflexivity;repeat constructor.
- destruct Inputs as(Room&idx&Iw&Cap).
destruct(Yb8y _ _ _ _ _ _ Q T Nn Iw E)as(_&_&_&Mem).
split;[|right;split;[|split;[exact Room|exists idx;split;[|exact Cap]]]];rewrite Mem,YV0;try reflexivity;repeat constructor.
Qed.
End QwW.
Module QPh.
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
Import QT QU QN Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8 QgE.
Import Parameters.
Import alist.
Import Qaa QaB QJ QU Qgb.
Import Parameters.
Import QaP.
Import extra.
Import QaKC Qa6 QwW Qkb.
Definition YcDY m limit fs:=List.Forall(fun q:word 64=>w2n q+40<=dimword 64/\ holds(YcDS q limit)m)fs.
Lemma YcDZ m m' limit fs low:deletion_stack m low fs ->YcDY m limit fs -> (forall a,low<=w2n a ->m' a=m a) ->YcDY m' limit fs.
Proof.
revert low;induction fs as[|q fs IH];intros low Chain Layout High;[constructor|].
destruct Chain as(Bound&Nz&Parent&Tail).
inversion Layout as[|? ? [Fit View]Views];subst;constructor.
- split;[exact Fit|].
eapply(Y5F _(fun a=>w2n a<low)m m');[| |exact View].
+intros a Outside;apply High;lia.
+intros a Read;change(a=(q+n2w 8)%w \/a=(q+n2w 16)%w \/a=(q+n2w 32)%w)in Read.
destruct Read as[Eq|[Eq|Eq]];subst a;rewrite Yo by lia;lia.
- apply(IH _ Tail Views);intros;apply High;lia.
Qed.
Lemma YcDa {F} ext(s t:state 64 F)sp fp fs limit:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s Ybw(YzZ fs) ->deletion_stack(memory s)(w2n sp)fs ->YcDY(memory s)limit fs ->YcDW s ext limit ->evaluate(YtY ext,s)=(None,t) ->exists q,Ya t Ybw q/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\ w2n q+40<=w2n sp/\ deletion_stack(memory t)(w2n q)(q::fs) /\ YcDY(memory t)limit(q::fs).
Proof.
intros C Sp Fp Range Top Stack Layout Inputs E.
assert(Fields:push_locals s ext).
{ destruct Inputs as(node&Nn&All);split;[now exists node|].
destruct ext;[exact(proj2 All)|destruct All as(_&idx&Id&_);now exists idx]. }
destruct(Yb93 ext s t sp fp fs C Sp Fp Range Top Stack Fields E)as(q&T&G&Above&Room&Chain&High).
exists q;split;[exact T|split;[exact G|split;[exact Above|split;[exact Room|split;[exact Chain|]]]]].
constructor;[split;[pose proof(w2n_lt sp);lia|]|exact(YcDZ _ _ _ _ _ Stack Layout High)].
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&Args&L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,Yz4 in L;injection Args as<-.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(Yzk(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Ge&Fit& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(ptr:=YqL(n2w 40)sp)in*.
assert(Q:Ya entry(Yb91 ext)ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Yb91 ext<>key ->Ya s key w ->Ya entry key w)by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(Par:Ya entry Ybw(YzZ fs))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Fresh:YcDW entry ext limit).
{ destruct Inputs as(node&Nn&All);exists node;split;[apply Other;[destruct ext;discriminate|exact Nn]|].
destruct ext;[destruct All as(B&seg&len&S&Ls);split;[exact B|exists seg,len;split]|destruct All as(B&idx&Id&Cap);split;[exact B|exists idx;split;[|exact Cap]]]; (apply Other;[discriminate|assumption]). }
pose proof(YcDX ext entry u ptr _ limit Q Par Fresh Fill)as View.
assert(New:Ya u Ybw ptr).
{ destruct(Yb92 ext entry u ptr _ Q Par)as(ws& (_&New&_) &_).
- destruct Fresh as(node&Nn&All);split;[now exists node|];destruct ext;[exact(proj2 All)|destruct All as(_&idx&Id&_);now exists idx].
- exact Fill.
- exact New. }
assert(T':Ya(YcU s u(Yb91 ext))Ybw ptr)by(apply Ycy;[destruct ext;discriminate|exact New]).
unfold Ya in T,T';rewrite T' in T;injection T as<-;exact View.
Qed.
End QPh.
Module QPC.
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
Import QT QU QN Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7P.
Import Parameters.
Import alist.
Import QJ QU QaZ Qgb QKJ.
Import Parameters.
Import QaP.
Import extra.
Import QbL.
Lemma YcDb {F} (s t:state 64 F)f args params body:FLOOKUP(code s)(strlit f)=Some(params,(body,One)) ->evaluate(Yb9u f args,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros D E;unfold Yb9u in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
unfold lookup_code in E;rewrite D in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(bool_decide(shape_of v=One))eqn:S;[|discriminate].
apply bool_decide_spec in S;destruct(YfD v S)as(w& ->).
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
exists w;unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcDc {F}(s t:state 64 F):code s=Yi ->evaluate(Yb8k,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros C E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yb9y)as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
destruct(negb _).
- eapply YcDb;[|exact E];rewrite C;vm_compute;reflexivity.
- destruct(Ya2 _ _ _ _ E)as(mid&Store&Call).
eapply YcDb;[|exact Call];rewrite(evaluate_code_invariant _ _ _ _ Store),C;vm_compute;reflexivity.
Qed.
End QPC.
Module QaKD.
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
Import QT QU QN QbB Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ Qf8 Qa7P QgE.
Import Parameters.
Import alist.
Import QaB QJ QU QaO QbB QaZ Qgb QmP QQ.
Import Parameters.
Import QaDV QaP Qlg.
Import extra.
Import QaKC QPh QPC.
Theorem YcDd {F}(s t:state 64 F)q fs hp fp sp low limit res:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->w2n fp<=low ->limit<=w2n fp ->Ya s Ybw q ->Ya s(strlit "res")res ->deletion_stack(memory s)low(q::fs) ->YcDY(memory s)limit(q::fs) ->evaluate(YqZ,s)=(None,t) ->exists next rv,YaI t next fp sp/\YbA next fp sp/\ Ya t Ybw(YzZ fs) /\Ya t(strlit "res")rv/\ deletion_stack(memory t)(w2n q+40)fs/\YcDY(memory t)limit fs.
Proof.
intros M P O Low Ceiling T R Chain Layout Run.
inversion Layout as[|? ? [Fit(node&Cell&Contents)]Remaining];subst.
rewrite Yb8n in Run;destruct(YdW _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
pose proof(YSJ s q 8 node v T Cell Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Env:Ya entry Ybw q/\Ya entry(strlit "fnode")node/\Ya entry(strlit "res")res).
{ unfold entry,Ya,Ybw in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Env as(Te&Nd&Re).
assert(Slots:Ybie entry fp).
{ eapply(YcDV entry q node res fp limit Te Nd Re Cell);[now exists node|exact Ceiling]. }
destruct(Ya2 _ _ _ _ Body)as(mid&Finish&Pop).
destruct(Ybif entry mid hp fp sp M P O Slots Finish)as(next&Rise&Ptr&Ord&High).
assert(Tm:Ya mid Ybw q).
{ unfold Ya;rewrite(Ybf Ybw Yb8k eq_refl _ _ _ Finish I);exact Te. }
assert(Links:deletion_stack(memory mid)low(q::fs)).
{ apply(Yb8z(memory s)_ _ _ Chain);intros a H;apply High;lia. }
destruct(Yb94 mid u low q fs Tm Links Pop)as(Next&Tail).
destruct(YcDc entry mid(proj1 M)Finish)as(rv&Result).
destruct(YcZ _ _ _ _ Pop)as(x&ReadPop& ->).
exists next,rv;split;[exact Ptr|split;[exact Ord|split;[apply Ycy;[discriminate|exact Next]|]]].
split.
- apply Ycy;[discriminate|];unfold Ya,Ybw;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Result.
- split;[exact Tail|].
destruct Chain as(Bound&Nz&Parent&Rest).
apply(YcDZ(memory s) (memory mid)limit fs(w2n q+40)Rest Remaining).
intros a H;apply High;lia.
Qed.
End QaKD.
Module QPk.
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
Import QT QU QN Qbb QcW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ Qf8 QgE.
Import Parameters.
Import alist.
Import QJ QU QcW Qgb QiN QmP Qdd Qbt Qp3 QmT QQ Qap QnQ.
Import Parameters.
Import QaDX QaJz QaP.
Import extra.
Import QaKD QPh QaDW Qaz Qap.
Definition YcDe {F}(s:state 64 F)fs limit:=exists hp fp sp low res,YaI s hp fp sp/\YbA hp fp sp/\ w2n fp<=low/\limit<=w2n fp/\Ya s Ybw(YzZ fs) /\Ya s(strlit "res")res/\ deletion_stack(memory s)low fs/\YcDY(memory s)limit fs.
Theorem YcDf {F}(s t:state 64 F)fs limit r k:mapped s ->YcDe s fs limit ->evaluate(While Yix YqZ,s)=(r,t) ->r<>Some TimeOut ->source_work YE(While Yix YqZ)s=Some k ->k<=4+(4+Yne YqZ YaE0)*YcCS.
Proof.
intros M Start E NT W.
assert(Cap:possible_pops fs<=YcCS).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(Ybil _ _ _ Stack)as Count.
change(possible_pops fs<=1+(heapEnd+39-YcCQ)/40).
destruct O as(_&_&B&_).
assert(YcCQ<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(heapEnd+39-low)/40<=(heapEnd+39-YcCQ)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>mapped st/\exists frames,YcDe st frames limit/\n=possible_pops frames).
set(price:=Yne YqZ YaE0).
assert(B:k<=YE(While Yix YqZ)+(YE(While Yix YqZ)+price)*possible_pops fs).
{ eapply(Yn7 YE Yix YqZ inv price); [|exact(conj M(ex_intro _ fs(conj Start eq_refl)))|exact E|exact NT|exact W].
intros st n v out u(Ms&frames&Ready& ->)G Nz Clock Run Good.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold Yix,YvE in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- split;[intros h H;exact(Yb13(dec_clock st)out u h Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(Yb1j YqZ eq_refl F _ _ Run)].
pose proof(Ybig(dec_clock st)u Ms Run)as Dom.
change(Ya st Ybw q)in Top;change(YNL st "top"<heapEnd)in Dom;unfold YNL in Dom;fold Ybw in Dom;rewrite(Yxd w2n _ _ _ Top)in Dom.
destruct(YcDd(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
exists(possible_pops tail);split;[cbn[possible_pops];apply N.ltb_lt in Dom;rewrite Dom;lia|].
split;[exact(YI _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YE(While Yix YqZ))with 4 in B;unfold price in B;nia.
Qed.
End QPk.
Module QH9.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import Parameters.
Import alist.
Import Qmc QJ Qgb QiN QmP QmT QQ.
Import Parameters.
Import Qaz Qnj QaJE Qh0 QxN Qb4 QbZ QkH QbQ Qa6Q QrG Qbr QoB QG QaJF QaR QPk QaK0 QjR QaK6.
Definition YcDg {F} root(start:state 64 F):=forall s mid,reached root start(Yh guestFn__mpt_delete_node_body)s ->mapped s ->evaluate(While YeD YjH,delete_start s)=(None,mid) ->Yan Yix mid=true ->exists fs,YcDe mid fs scratchStart.
Theorem YcDh {F}root(start:state 64 F):YcDg root start ->YbY root start(Yh guestFn__mpt_delete_node_body)YcCU.
Proof.
intros Descent s r t k At M.
assert(B:Ybr s(Yh guestFn__mpt_delete_node_body) (2+(2+(2+(1+(YcAK+(1+(YcCT+2)))))))).
{ do 3(apply YaPe;intros ? [= <-]_).
change(Ybr(delete_start s) (Seq(While YeD YjH) (Seq(While Yix YqZ)(panLang.Return(named "res")))) (1+(YcAK+(1+(YcCT+2))))).
apply YxV.
- intros o u h;exact(YcAJ(delete_start s)o u h M).
- intros mid Down.
apply YxV.
+intros o u h;destruct(Yan Yix mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(YcDf mid u fs scratchStart o h(YI _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite YaS in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
unfold YcCT;apply N.le_add_r.
+intros u _ o z h _ _ W;rewrite YaS in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Theorem YcDi {F}(s:state 64 F):mapped s ->YcDg QG.entry_call s ->YbY QG.entry_call s(Yh guestFn_mpt_set)YcD4.
Proof.
intros M Slots;pose proof(proj1 M)as C;set(root:=QG.entry_call).
pose proof(Y4s root s _ _ _ _ _ _(Yb10 root s)Yb22(YcD2 s C))as Ins.
pose proof(Y4s root s _ _ _ _ _ _ Ins Yb23(YcDh root s Slots))as Both.
pose proof(Ypm YRi(fun m=>Yh1 root s(YaN m)) (Yas3 root s)Yb0z _ Both)as Env.
exact(Env _ _ _ _ _ Yb25 YcD5).
Qed.
End QH9.
Module QaKE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import QaCl.
Import QGo.
Import list.
Import QLr QaCl.
Lemma YcDj {F} (s t:state 64 F)killed p size off:code s=Yi ->Ya s(strlit "node")killed ->evaluate(YYu,s)=(None,t) ->w2n killed+32<dimword 64 ->w2n p+size<dimword 64 ->off+8<=size -> (killed=p \/Ybef killed 32 p size) -> (off=0 \/32<=off) ->memory t(p+n2w off)%w=memory s(p+n2w off)%w.
Proof.
intros C Node Run K P O Sep Fld;rewrite(proj2(Ybia s t killed C Node Run)).
destruct(decide _)as[Inside|];[|reflexivity]. exfalso;unfold Ybef in Sep.
destruct Inside as[Eq|[Eq|[Eq|[]]]];apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;destruct Sep as[->|Apart];lia.
Qed.
End QaKE.
Module QaKF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QqZ.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import QaCl.
Import list.
Import QaCl.
Definition YcDk {F} (s:state 64 F) (live:word64->Prop) (node hp st pad:word64):=let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in let ptr:=byte_align value in sourceBase<=w2n node/\aligned 3 node/\w2n node+176<=w2n hp/\w2n hp<=w2n Yy/\ aligned 3 st/\aligned 3 pad/\after_workspace st pad node/\memory s node=panSem.Word(n2w 3) /\ w2n vlen<=heapEnd/\ ((n2w 0<+vlen)%w=true ->memaddrs s ptr/\w2n ptr+8<=w2n hp/\after_workspace st pad ptr/\Ybef ptr 8 node 176) /\ (forall i,i<16 ->YkX(memory s)node i<>n2w 0 ->live(YkX(memory s)node i)) /\ (forall c,live c ->w2n c+32<=w2n hp/\after_workspace st pad c/\Ybef c 32 node 176/\ ordinaryDomain(c+n2w 16)%w/\w2n(theWord(memory s(c+n2w 16)%w))<=heapEnd/\ ((n2w 0<+vlen)%w=true ->Ybef ptr 8 c 32)) /\ (forall c d,live c ->live d ->c=d \/Ybef c 32 d 32).
Theorem YcDl {F} (s:state 64 F)live node hp st pad:mapped s ->YcDk s live node hp st pad ->YbKh s node hp st pad.
Proof.
intros M(Base&Al&Size&Lim&As&Ap&WS&Tag&VL&Value&Members&Obj&Apart).
apply(Ybeg s node hp st pad M Base Al Size Lim As Ap WS Tag VL Value).
- intros i I Non;destruct(Obj _(Members i I Non))as(CS&CW&CA&_);auto.
- intros i I Need;pose proof(Members i I(proj1 Need))as Live.
destruct(Obj _ Live)as(_&_&_&Dom&SizeC&ValueC).
split;[exact Dom|split;[exact SizeC|split;[intros j J N;apply Apart;[exact Live|apply Members;assumption]|exact ValueC]]].
Qed.
End QaKF.
Module QaKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QaB QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QvI Qup QqZ.
Definition YcDm:list(word64*field_source):= [(n2w 0,field_literal(n2w 1));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0)); (n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "vptr"));(n2w 56,field_local(strlit "vlen"))].
Lemma YcDn {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAO guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 1) /\ memory t(base+n2w 48)%w=panSem.Word ptr/\memory t(base+n2w 56)%w=panSem.Word len.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcDm ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKz(strlit "nd")YcDm s t base ret Base V Run)as W.
unfold Ya in*.
split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|split];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcDm YbKx field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Theorem YcDo {F} (s t:state 64 F)hp nib nlen ptr len ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->w2n len<=heapEnd -> ((n2w 0<+len)%w=true ->memaddrs s(byte_align ptr) /\ w2n(byte_align ptr)+8<=w2n hp) ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YbId t(Yab hp(n2w 64))hp.
Proof.
intros Map H Lim Nib Nlen Ptr Len Size Data Run.
assert(Sc:YzI(List.map strlit["nib";"nlen";"vptr";"vlen"])s).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Y3S s t hp ret(proj1 Map)H Lim Sc Run)as(Ret&End&_);split;[exact Ret|].
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_).
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdX _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcDn entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
assert(V:forall off f,In(off,f)YcDm ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL0(strlit "nd")YcDm entry u hp ret Nd V Tail)as Valid.
assert(A48:memaddrs entry(hp+n2w 48)%w)by(apply(Valid _(field_local(strlit "vptr")));cbn;tauto).
assert(A56:memaddrs entry(hp+n2w 56)%w)by(apply(Valid _(field_local(strlit "vlen")));cbn;tauto).
pose proof(evaluate_invariants _ _ _ _ Tail)as(EntryDomain&_).
destruct(YbKg u ptr len)as(vf&First).
{ intros Pos;change(memaddrs u=memaddrs s)in Domain;rewrite Domain;exact(proj1(Data Pos)). }
exists ptr,len,vf;cbn[YcU set_locals];change(memaddrs u=memaddrs s)in Domain;repeat split;try assumption;try(rewrite Domain;assumption).
- change(memaddrs u(hp+n2w 48)%w);now rewrite EntryDomain.
- change(memaddrs u(hp+n2w 56)%w);now rewrite EntryDomain.
- intro Pos;pose proof(proj2(Data Pos));lia.
Qed.
End QaKG.
Module QaKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB QvI QaKG.
Lemma leaf_tail_cache {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAO guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcDm ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKz(strlit "nd")YcDm s t base ret Base V Run)as W.
unfold Ya in*.
match goal with|-memory t ?a=_=>specialize(W a);cbn[YcDm YbKx field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YcDp {F} (s t:state 64 F)hp nib nlen ptr len ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memaddrs t(hp+n2w 16)%w.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_).
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdX _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);pose proof(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as Cache.
assert(V:forall off f,In(off,f)YcDm ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL0(strlit "nd")YcDm entry u hp ret Nd V Tail)as Valid.
assert(D16:memaddrs entry(hp+n2w 16)%w)by(apply(Valid _(field_literal(n2w 0)));cbn;tauto).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as D;split;[exact Cache|change(memaddrs u(hp+n2w 16)%w);now rewrite D].
Qed.
End QaKH.
Module QaKI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import Qxs.
Import list.
Import Qxs.
Definition YcDq br key:exp 64:=Op Add[Var Local br;panLang.Const(n2w 32);Panop Mul[LoadByte(Var Local key);panLang.Const(n2w 8)]].
Lemma YcDr {F} (s:state 64 F)br key node(src:word64)i:Ya s br node ->Ya s key src ->eval s(LoadByte(panLang.Const src))=Some(ValWord(n2w i)) ->eval s(YcDq br key)=Some(ValWord(slot_address node i)).
Proof.
intros B K Byte;assert(R:eval s(LoadByte(Var Local key))=Some(ValWord(n2w i)))by(cbn[eval]in Byte|-*;rewrite K;exact Byte).
unfold YcDq;cbn[eval extra.OPT_MMAP]in R|-*;rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YcDs {F} (s t:state 64 F) (k:word64):memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align k)=memory s(byte_align k) ->eval t(LoadByte(panLang.Const k))=eval s(LoadByte(panLang.Const k)).
Proof. intros D BE W;cbn[eval ValWord];unfold mem_load_byte;rewrite D,BE,W;reflexivity. Qed.
End QaKI.
Module QaKJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QaKI.
Definition YcDt k l v vl:list(exp 64):=[Op Add[Var Local k;panLang.Const(n2w 1)];Op Sub[Var Local l;panLang.Const(n2w 1)];Var Local v;Var Local vl].
Definition YcDu lf k l v vl:=DecCall lf One(strlit "node_new_leaf")(YcDt k l v vl) (panLang.Store(YcDq(strlit "br")k)(Var Local lf)).
End QaKJ.
Module QaKK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition YcDv key ptr len:prog 64:=Seq(panLang.Store(increment key(n2w 160))(Var Local ptr))(panLang.Store(increment key(n2w 168))(Var Local len)).
End QaKK.
Module QaKL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QaKF.
Import QaKJ QaKK Qan.
Definition YXz lf k l v vl:=If(Cmp Equal(Var Local l)(panLang.Const(n2w 0))) (YcDv(strlit "br")v vl)(YcDu lf k l v vl).
Definition fresh_split_pool {F} (s:state 64 F)node hp:=exists live,YcDk s live node hp Yc1 Yc0/\forall c,live c ->w2n node+176<=w2n c.
End QaKL.
Module QaKM.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdL QaR Qa1 Qab.
Import byte alignment.
Import QwU Qbb QAn Qdx QaA.
Lemma YcDw {F} full d p size dst:nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->2*size<=dimword 64 ->forall x(s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->YyN s dst(2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->exists y,y<=size<y+d/\cursor t(strlit "i")(strlit "n")y size/\Ya t(strlit "out")dst/\YyN t dst(2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Y1b _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done];[|injection E as<-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Y3e p Ordinary _ _ _ B);destruct r;contradiction||discriminate E. }
destruct Cur as(I&Narg).
assert(P:YyN u dst(2*(x+d)))by(apply(Yboq d 0 p Shape(dec_clock s)u dst x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(Yhy _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(Yhy _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(Yhy _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
exact(IH(size-(x+d))ltac:(lia)(x+d)eq_refl u t Go(conj I' N')D' P E).
Qed.
Theorem YcDx {F} (s t:state 64 F)dst n ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->2*w2n n<=dimword 64 ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YyN t dst(2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Run& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
destruct(YdA _ _ _ _ _(fun a b w=>YaGD _ YaGA a b w eq_refl)Run)as(u&Wide&Tail).
destruct(YdA _ _ _ _ _(fun a b w=>YaGD _ YaGK a b w eq_refl)Tail)as(z&Narrow&Ret).
assert(DS:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(YcDw true 4 YaGA(w2n n)dst(proj1 Ybop)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS ltac:(intros j J;lia)Wide)as(x&Bound&C&Du&Data).
destruct(YcDw false 1 YaGK(w2n n)dst(proj2 Ybop)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z(proj1 Bound)C Du Data Narrow)as(y&Stop&_&_&Full).
assert(Eq:y=w2n n)by lia;subst y;pose proof(Yp4 _ _ _ Ret)as ->;exact Full.
Qed.
Theorem YcDy {F} (s t:state 64 F)dst n ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YyN t dst(2*w2n n).
Proof. intros D N Fit Bound Run;exact(YcDx s t dst n ret D N Fit ltac:(lia)Run). Qed.
End QaKM.
Module QaKN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QdF Qa5l Qa5m Qa12.
Lemma YcDz {F} (s z:state 64 F)base pc ls sh value:code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+176<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->Yav0 z base 22.
Proof.
intros C L A room clear;unfold lookup_code in L;rewrite C,YYE in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
intros j J;refine(YavB 176 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A room clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcE0 {F} (s t:state 64 F)base value:code s=Yi ->FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->aligned 3 base ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->memory t base=panSem.Word(n2w 3) /\forall j,0<j<22 ->memory t(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C H safe aligned_base E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ptr&u&v&args&L&init&fields& ->).
cbn[extra.OPT_MMAP eval]in args;injection args as<-;unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ init)as Cu.
apply(YdX _ _(n2w 176)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p&start&reserve&ceiling& -> &mem&glob);change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p))in start;rewrite H in start;injection start as<-.
pose proof(reserve safe)as size_bound;change(w2n(n2w 176:word 64))with 176 in size_bound.
assert(room:w2n base+176<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(nd:=set_var _ _ _)in fields;destruct(Yrk _ _ _ _ _ _ fields)as(vs&pc&ls&sh&ret&z&args&L&clear&tail).
cbn[extra.OPT_MMAP eval]in args;unfold nd in args;cbn[set_var set_locals locals]in args;rewrite FLOOKUP_UPDATE in args;injection args as<-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(YcDz nd z base pc ls sh ret Cn L aligned_base room clear)as Zero.
set(after:=set_locals(locals nd)z)in tail.
assert(W:Ya after(strlit "nd")base)by(unfold Ya,after,nd;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(fs:=[(n2w 0:word64,field_literal(n2w 3))]).
assert(V:forall off f,In(off,f)fs ->exists v,field_value after f=Some(Val v))by(intros off f[Pair|[]];injection Pair as E1 E2;subst off f;eexists;reflexivity).
pose proof(YbKz(strlit "nd")fs after v base value W V tail)as Read.
cbn[fs YbKx field_value]in Read;rewrite(proj1 WORD_ADD_0)in Read.
split.
- specialize(Read base);destruct(decide(base=base));[now injection Read|contradiction].
- intros j J;specialize(Read(base+n2w(8*j))%w);destruct(decide _)as[Eq|Ne].
+apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
+change(memory after(base+n2w(8*j))%w)with(memory z(base+n2w(8*j))%w)in Read;rewrite(Zero j ltac:(lia))in Read;now injection Read.
Qed.
End QaKN.
Module QaKO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import ProtectedGlobal.
Definition split_body:=Yh guestFn__create_branch_from_two_leaves.
End QaKO.
Module QFF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qaa Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAn QaKM.
Definition Yzb {F} (s:state 64 F) (key len:word64)(floor:N):=w2n key+w2n len<=floor/\YyN s key(w2n len).
Lemma YcE1 {F} (s:state 64 F)key len floor off:floor<dimword 64 ->Yzb s key len floor ->off<=w2n len ->Yzb s(key+n2w off)%w(n2w(w2n len-off))floor.
Proof.
intros Bound(Fit&Bytes)Off;unfold Yzb;rewrite w2n_n2w,N.mod_small by lia;rewrite Yo by lia.
split;[lia|intros i I;replace((key+n2w off)+n2w i)%w with(key+n2w(off+i))%w;[apply Bytes;lia|rewrite<-word_add_n2w;word_ring]].
Qed.
Theorem YcE2 {F} (s t:state 64 F)dst n floor ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->Yzb t dst(n2w(2*w2n n))floor.
Proof.
intros D N Fit Cap Lim Run;unfold Yzb;rewrite w2n_n2w,N.mod_small by lia.
split;[exact Cap|exact(YcDy s t dst n ret D N Fit ltac:(lia)Run)].
Qed.
End QFF.
Module QaKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAn QFF Qbb.
Definition YcE3 src len dest:prog 64:=panLang.Call(Some(None,None))(strlit "key_to_nibbles")[src;len;dest].
Lemma YcE4 {F} (s t:state 64 F)src size dest n dst floor:code s=Yi ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(YcE3 src size dest,s)=(None,t) ->Yzb t dst(n2w(2*w2n n))floor/\globals t=globals s/\locals t=locals s.
Proof.
intros C N D Fit Room Limit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as<-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst/\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out&Count);split;[exact(YcE2 entry z dst n floor ret Out Count Fit Room Limit Body)|].
exact(conj(proj1(YaGO entry z dst n ret Out Count Fit ltac:(lia)Body))eq_refl).
Qed.
End QaKP.
Module QLs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAn QFF Qbb Qad QaD QaKP.
Definition YcE5 hashed:exp 64:=if hashed:bool then panLang.Const(n2w 32)else Var Local(strlit "klen").
Definition YcE6 hashed:exp 64:=if hashed:bool then panLang.Const(n2w 64)else Panop Mul[panLang.Const(n2w 2);Var Local(strlit "klen")].
Definition YcE7 hashed key src:prog 64:=DecCall key One(strlit "alloc")[YcE6 hashed] (Seq(YcE3 src(YcE5 hashed)(Var Local key)) (panLang.Return(panLang.RStruct[Var Local key;YcE6 hashed]))).
Definition key_words hashed(n:word64):=if hashed:bool then 32 else w2n n.
Lemma YcE8 {F} (s:state 64 F)hashed n:Ya s(strlit "klen")n ->eval s(YcE5 hashed)=Some(ValWord(n2w(key_words hashed n))) /\eval s(YcE6 hashed)=Some(ValWord(n2w(2*key_words hashed n))).
Proof.
intros L;destruct hashed;[split;reflexivity|]. cbn[key_words YcE5 YcE6 eval extra.OPT_MMAP];rewrite n2w_w2n,L.
split;[reflexivity|cbn[ValWord andb list.EVERY forallb List.map pan_op option_map option.OPTION_BIND];rewrite L;change(Some(ValWord(n2w 2*n)%w)=Some(ValWord(n2w(2*w2n n))));rewrite<-word_mul_n2w,n2w_w2n;reflexivity].
Qed.
Definition YcE9 {F} (s:state 64 F)hp(bytes:N) (ret:panSem.v 64):=let n:=n2w bytes:word64 in let next:=Yab hp n in ret=panSem.RStruct[ValWord hp;ValWord n] /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord next) /\ w2n next<=w2n Yy/\Yzb s hp n(w2n next).
Theorem YcEA {F} (s t:state 64 F)hp n hashed key src ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->evaluate(YcE7 hashed key src,s)=(Some(panSem.Return ret),t) ->YcE9 t hp(2*key_words hashed n)ret.
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in*;set(bytes:=2*count)in*.
destruct(YcE8 s hashed n L)as(_&Size);destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u&Args&Look&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as<-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yez in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(YdX _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&Room&Cap& -> &_&G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp/\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&Le);destruct(YcE8 entry hashed n Le)as(Count&_).
destruct(YaE(YcE3 src(YcE5 hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y&Call&End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
destruct(YcE4 entry y src _(Var Local key)(n2w count)hp(w2n(Yab hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as(Slice&Gl&Loc).
assert(YK:Ya y key hp)by(unfold Ya;rewrite Loc;exact K).
assert(YL:Ya y(strlit "klen")n)by(unfold Ya;rewrite Loc;exact Le).
destruct(YcE8 y hashed n YL)as(_&Bytes).
rewrite evaluate_eqn in End;cbn[evaluate_body eval extra.OPT_MMAP]in End;rewrite YK,Bytes in End.
cbn[option.OPTION_BIND]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
unfold YcE9;fold count bytes;split;[reflexivity|split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w bytes))));rewrite Gl;change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|split;[exact Cap|rewrite W in Slice;exact Slice]]].
Qed.
End QLs.
Module QMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaB QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qa2.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAn Qbb Qad QaD.
Import QLs ProtectedGlobal Qa2.
Definition YcEB:=match Yh guestFn_mpt_nibble_key with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition YcEC:prog 64:=panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "key");Var Local(strlit "klen");Var Global(strlit "mpt_hash_scratch")].
Definition YcED:=YcE7 true(strlit "nb")(Var Global(strlit "mpt_hash_scratch")).
Definition YcEE:=YcE7 false(strlit "nb2")(Var Local(strlit "key")).
Example key_conversion_cases:Yh guestFn_mpt_nibble_key=Seq(If YcEB(Seq YcEC YcED)panLang.Skip)YcEE.
Proof. reflexivity. Qed.
Lemma YcEF {F} (s t:state 64 F)mode k src:evaluate(YcE7 mode k src,s)<>(None,t).
Proof.
intro Run;destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&_&_&Tail&_).
destruct(Ya2 _ _ _ _ Tail)as(y&Call&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval y _)as[w|];[destruct(_<=?_)|];discriminate.
Qed.
Example key_hash_preserves_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)YcEC=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcEG {F} (s t:state 64 F)hp n ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->exists hashed,w2n hp+2*key_words hashed n<=w2n(Yab hp(n2w(2*key_words hashed n))) /\ YcE9 t hp(2*key_words hashed n)ret/\exists cond,eval s YcEB=Some(ValWord cond) /\hashed=negb(bool_decide(cond=n2w 0)).
Proof.
intros Code Hp Lim N Fit Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YcEB)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq YcEC YcED,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya2 _ _ _ _ Secure)as(z&Hash&Rest);exfalso;exact(YcEF z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaE YcEC _ s t ret eq_refl Secure)as(z&Hash&Enc).
pose proof(YbN _ _(YbK _ 16)YcEC key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybf _ YcEC eq_refl s z None Hash Logic.I);exact N).
pose proof(YcEA z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Data.
exists true;split;[destruct Data as(_&_&_&A&_);exact A|split;[exact Data|exists cond;auto]].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YcEA s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Data.
exists false;split;[destruct Data as(_&_&_&A&_);cbn[key_words]in A;rewrite w2n_n2w,(N.mod_small(2*w2n n))in A by lia;exact A|split;[exact Data|exists cond;auto]].
Qed.
End QMz.
Module QwN.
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
Import QT QU QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8.
Import Parameters.
Import alist.
Import QJ QU Qgb.
Import Parameters.
Import QaP.
Import extra.
Import Qa6 QwW QAn QVn.
Definition YcEH:exp 64:=LoadByte(Op Add[Var Local(strlit "key");Var Local(strlit "level")]).
Definition YcEI:=Dec(strlit "idx")One YcEH(YtY false).
Fixpoint index_declarations(p:prog 64):list(prog 64):=match p with|Dec k _ _ b=>if bool_decide(k=strlit "idx")then p::index_declarations b else index_declarations b|Seq a b|If _ a b=>index_declarations a++index_declarations b|While _ b|DecCall _ _ _ _ b=>index_declarations b|_=>[]end.
Lemma YcEJ {F}(s:state 64 F)key level count node limit v:Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "node")node ->YyN s key count ->w2n level<count ->w2n node+176<=limit ->eval s YcEH=Some v ->YcDW(set_var(strlit "idx")v s)false limit.
Proof.
intros K L Nn Bytes Index Room Read.
destruct(Yboh s _(Bytes _ Index))as(i&Small&Scalar).
rewrite(n2w_w2n level)in Scalar.
unfold YcEH in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,L in Read.
change(eval s(LoadByte(panLang.Const(key+(level+n2w 0))%w))=Some v)in Read.
rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as<-.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn|].
split;[exact Room|exists(n2w i);split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite w2n_n2w,N.mod_small;[exact Small|change(i<18446744073709551616);lia].
Qed.
End QwN.
Module QNS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import asm.
Import Qa6I Qf8.
Definition YcEK:=Cmp Lower(Var Local(strlit "pl"))(Var Local(strlit "sl")):exp 64.
Definition YcEL:=If YcEK(Assign Local(strlit "res")(Var Local(strlit "node")))(YtY true).
Definition YcEM:=DecCall(strlit "pl")One(strlit "common_prefix_length")Yb1N YcEL.
Definition YcEN(p:prog 64):=match p with DecCall k _ f[panLang.Const w] (Seq(panLang.Store _(Var Local src))_)=>bool_decide(k=strlit "fr") &&bool_decide(f=strlit "scratch_alloc") &&bool_decide(w=n2w 40) &&bool_decide(src=strlit "top")|_=>false end.
Example delete_extension_route:unique_route[binding_tail;conditional_no]YcEN YcEM(YtY true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcEO {F}(start s:state 64 F)key level len seg sl:code start=Yi ->reached QG.entry_call start(YtY true)s ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->w2n level<=w2n len ->w2n level+w2n sl<=w2n len.
Proof.
intros C At K Le L Seg Sl Cap.
destruct(YeW _ _ _ _ _ _ delete_extension_route C At)as(st&Site&Path).
pose proof(YJ _ _ C _ _ Site)as Cs.
destruct Path as(q&u& [= <-] &B&q2&fin& [= <-] &Cond&_& <-).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ delete_extension_route Cs B)as(pc&ls&rt&val&z&Enter&Exec& ->).
inversion Cond;subst.
match goal with G:eval _ YcEK=Some(ValWord ?b),H:(if negb _ then _ else _)=_|- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
unfold Ya in K,Le,L,Seg,Sl;cbn[set_var set_locals locals]in K,Le,L,Seg,Sl;rewrite FLOOKUP_UPDATE in K,Le,L,Seg,Sl.
destruct(Yb1O st z pc ls rt val seg sl key level len Cs Seg Sl K Le L Enter Exec)as(pl& -> &Wsl&Wlen).
rewrite word_sub_w2n in Wlen by(apply WORD_LS;lia).
change(Ya st(strlit "sl")sl)in Sl.
match goal with G:eval _ YcEK=_|- _=>rename G into Guard end.
unfold YcEK in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite !FLOOKUP_UPDATE in Guard.
change((match FLOOKUP(locals st)(strlit "sl")with Some(panSem.Val(panSem.Word y))=>Some(ValWord(if(pl<+y)%w then n2w 1 else n2w 0))|_=>None end)=Some(ValWord w))in Guard.
rewrite Sl in Guard;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord w))in Guard;rewrite word_lo_w2n in Guard;destruct(N.ltb_spec(w2n pl)(w2n sl));[injection Guard as<-;discriminate Side|lia].
Qed.
End QNS.
Module QwP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QwN QaW QcC Qtj QAn.
Definition YcEP(p:prog 64):=match p with Dec k _(LoadByte _) (DecCall fr _ f _ _)=>bool_decide(k=strlit "idx") &&bool_decide(fr=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Definition YcEQ:=Eval vm_compute in hd panLang.Skip(YeM(Yjw YcEP)QG.entry_call).
Example delete_terminal_route:unique_route[conditional_no]YcEP YcEQ YcEI.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcER {F}(start s:state 64 F)level len:code start=Yi ->reached QG.entry_call start YcEI s ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->w2n level<=w2n len ->w2n level<w2n len.
Proof.
intros C At Lv Kl Cap;destruct(YeW _ _ _ _ _ _ delete_terminal_route C At)as(st&Site&q&u& [= <-] &Edge&_& <-).
inversion Edge;subst.
match goal with H:(if negb(bool_decide(?b=n2w 0))then _ else _)=_|- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
pose proof(Yb1W _ _ _ _ _ Lv Kl)as G.
match goal with H:eval _(Cmp _ _ _)=Some(ValWord _) |- _=>rewrite G in H;destruct(bool_decide(level=len))eqn:Same;[injection H as<-;discriminate Side|]end.
assert(level<>len)by(intro Eq;subst;rewrite bool_decide_eq_true_2 in Same by reflexivity;discriminate).
assert(w2n level<>w2n len)by(intro Eq;apply H;rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity).
lia.
Qed.
End QwP.
Module QGZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QaZ Qf8 QJd QaB QaO QbB Qdx QU.
Definition YcES {F}(p:prog 64):=forall(s t:state 64 F)level sl,Ya s(strlit "level")level ->Ya s(strlit "sl")sl ->evaluate(p,s)=(None,t) ->Ya t(strlit "level")(level+sl)%w.
Lemma YcET {F} p q:framed(strlit "level")p=true ->framed(strlit "sl")p=true -> @YcES F q ->@YcES F(Seq p q).
Proof.
intros Fl Fs Next s t level sl L S E;destruct(Ya2 _ _ _ _ E)as(mid&First&Tail).
apply(Next mid t level sl);[unfold Ya;rewrite(Ybf _ _ Fl _ _ _ First I);exact L|unfold Ya;rewrite(Ybf _ _ Fs _ _ _ First I);exact S|exact Tail].
Qed.
Lemma YcEU {F}:@YcES F(Yb8o(Yb91 true)).
Proof.
let p:=eval hnf in(Yb8o(Yb91 true))in change(@YcES F p).
repeat first[apply YcET;[reflexivity|reflexivity|]].
intros s t level sl L S E;destruct(Ya2 _ _ _ _ E)as(mid&Step&End).
destruct(YcZ _ _ _ _ Step)as(v&Read& ->).
cbn[eval OPT_MMAP]in Read;rewrite L,S in Read.
change(Some(ValWord(level+(sl+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
unfold Ya;lazymatch type of End with evaluate(?p,_)=_=>rewrite(Ybf(strlit "level")p eq_refl _ _ _ End I)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcEV {F}:@YcES F(YtY true).
Proof.
intros s t level sl L S E;destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&_&_&_&Run& ->).
apply Ycy;[discriminate|].
lazymatch type of Run with evaluate(_,?en)=_=>apply(YcEU en u level sl)end;try exact Run;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YcEW {F}(s t:state 64 F)level:Ya s(strlit "level")level ->evaluate(YtY false,s)=(None,t) ->Ya t(strlit "level")(level+n2w 1)%w.
Proof.
intros L E;pose proof(Yhy(strlit "level")(YtY false)1 eq_refl s level L)as Step.
now rewrite E in Step.
Qed.
End QGZ.
Module QOf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qv9 Qbe QaB Qkd.
Definition YcEX {F}(start:state 64 F)keys(p:prog 64):=forall s t key len level,reached QG.entry_call start p s ->Qv9.word_locals keys s ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->evaluate(p,s)=(None,t) ->exists j,Ya t(strlit "level")j/\w2n j<=w2n len.
Lemma YcEY {F}(start:state 64 F)keys p:framed(strlit "level")p=true ->YcEX start keys p.
Proof. intros Ok s t key len level At Words K L Lv B E;exists level;split;[unfold Ya;rewrite(Ybf _ _ Ok _ _ _ E I);exact Lv|exact B]. Qed.
Lemma cursor_seq {F}(start:state 64 F)keys a b:forallb(fun k=>framed k a)(strlit "key"::strlit "klen"::keys)=true ->YcEX start keys a ->YcEX start keys b ->YcEX start keys(Seq a b).
Proof.
intros Fr A B s t key len level At W K L Lv Room E;cbn[forallb]in Fr;apply Bool.andb_true_iff in Fr as(Fk&Fr);apply Bool.andb_true_iff in Fr as(Fl&Fw).
destruct(Ya2 _ _ _ _ E)as(u&First&Last).
destruct(A s u key len level(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))W K L Lv Room First)as(j&J&Cap).
eapply(B u t key len j);[eapply reached_child;[exact At|apply seq_right_run;exact First]| | | |exact J|exact Cap|exact Last].
- intros k In;destruct(W k In)as(v&V);exists v;unfold Ya;rewrite(Ybf k a(proj1(List.forallb_forall _ _)Fw k In)_ _ _ First I);exact V.
- unfold Ya;rewrite(Ybf _ _ Fk _ _ _ First I);exact K.
- unfold Ya;rewrite(Ybf _ _ Fl _ _ _ First I);exact L.
Qed.
Lemma YcEZ {F}(start:state 64 F)keys g a b:YcEX start keys a ->YcEX start keys b ->YcEX start keys(If g a b).
Proof.
intros A B s t key len level At W K L Lv Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as Ch;destruct(negb _); [exact(A _ _ _ _ _ Ch W K L Lv Room E)|exact(B _ _ _ _ _ Ch W K L Lv Room E)].
Qed.
Definition YcEa k:=k<>strlit "key" /\k<>strlit "klen" /\k<>strlit "level".
Lemma YcEb {F}(start:state 64 F)keys k e p:YcEa k -> (forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YcEX start(k::keys)p ->YcEX start keys(Dec k One e p).
Proof.
intros(Dk&Dl&Dj)Scalar Next s t key len level At W K L Lv Cap E.
destruct(YvR _ _ _ _ _ _ _ _ At E)as(v&u&Read&Ch&Run& ->).
destruct(Scalar s v Read)as(w& ->).
destruct(Next _ _ key len level Ch(YbDD keys s k w W) (Yat _ _ _ _ _ Dk K)(Yat _ _ _ _ _ Dl L)(Yat _ _ _ _ _ Dj Lv)Cap Run)as(j&J&Bound).
exists j;split;[exact(Ycy s u k _ _ Dj J)|exact Bound].
Qed.
Lemma YcEc {F}(start:state 64 F)keys k f args p:YcEa k ->YcEX start(k::keys)p ->YcEX start keys(DecCall k One f args p).
Proof.
intros(Dk&Dl&Dj)Next s t key len level At W K L Lv Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Test;[|discriminate E];apply Bool.andb_true_iff in Test as(Sh&Rt);apply bool_decide_spec in Sh,Rt.
destruct(evaluate(p,_))as[o u]eqn:Tail;injection E as -> <-.
assert(Enter:QJ.entry_call s f args pc ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run Sh Rt))as Ch.
destruct(YfD _ Sh)as(w& ->);set(saved:=set_locals(locals s)z)in*.
destruct(Next _ _ key len level Ch(YbDD keys saved k w W) (Yat saved _ _ _ _ Dk K)(Yat saved _ _ _ _ Dl L)(Yat saved _ _ _ _ Dj Lv)Cap Tail)as(j&J&Bound).
exists j;split;[exact(Ycy s u k _ _ Dj J)|exact Bound].
Qed.
End QOf.
Module Quu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QCA Qhh Qrv QaM QJ QN QU QT Qam QaI Qao Qa6 Qaa QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcEd {F} (caller:state 64 F):=caller_path Y3C Yapa caller.
Lemma YcEe {F} fields(caller s:state 64 F)rec(child:word 64):FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child -> (forall off key,List.In(off,key)fields ->off<104/\exists w,Ya s key w) ->YcEd caller(fill_resume fields)s ->globals caller=globals s/\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Sep Keys P.
- pose proof(Yb4k Y3C Yapa caller s eq_refl P)as ->;auto.
- destruct(Yb4j Y3C Yapa caller s(Store(YfH(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u&Put&Tail).
destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YbQ s u _(Var Local key)_ w(YdJ _ _ _ _ Rec)W Put)as(_&_&Other).
destruct(Ybm _ _ _ _ Put)as(L&G).
destruct(IH u ltac:(rewrite G;exact Rec)Sep ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Mem].
split;[exact(eq_trans Global G)|intros a Hi;rewrite Mem by exact Hi;apply Other].
intro Eq;subst a;rewrite Yo in Hi by(pose proof(w2n_lt child);lia);lia.
Qed.
Lemma YcEf {F} (caller s:state 64 F)q:YcEd caller(Seq panLang.Skip q)s ->YcEd caller q s.
Proof.
intro P;destruct(Yb4j Y3C Yapa caller s panLang.Skip q eq_refl P)as(u&E&Rest).
rewrite evaluate_eqn in E;injection E as<-;exact Rest.
Qed.
Lemma YcEg {F} (caller s:state 64 F)k sh f args q:YcEd caller(DecCall k sh f args q)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\ YcEd caller q(set_var k v(set_locals(locals s)mid)).
Proof. intros P;inversion P;subst;try discriminate;eauto 10. Qed.
Lemma return_state {F} (s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)in|- *;[destruct(_<=?_)|];congruence. Qed.
Lemma YcEh {F} (caller s:state 64 F)rec(child:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->YiW s(strlit "csnap"::YfT) ->YcEd caller Ynz s ->globals caller=globals s/\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
intros C Rec Sep Keys P.
pose proof(YcEf caller s _(YcEf caller s _ P))as Snap.
destruct(YcEg caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YKh)Snap)as(pc&ls&rt&v&mid& (vs&Args&Look&Clock) &Run&Sh&Path).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as<- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with YcEd _ _ ?st=>set(u:=st)in*end.
refine(YcEe YKh caller u rec child Rec Sep _ Path).
intros off key In;cbn[YKh List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfT List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Quu.
Module Qt2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH QMz QFF Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition setter_body:=Yh guestFn_mpt_set.
Definition Y3n:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0)].
Definition YyT:prog 64:=panLang.Call(Some(Some(Local,strlit "root"),None))(strlit "_mpt_delete_node")Y3n.
Definition YcEi f(p:prog 64):=match p with panLang.Call _ n _=>bool_decide(n=f)|_=>false end.
Definition YcEj:=[binding_tail;declaration_tail;seq_first;conditional_yes].
Example delete_arm_origin:unique_route YcEj(YcEi(strlit "_mpt_delete_node"))setter_body YyT.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcEk {F}(s:state 64 F):=exists hp n,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy/\ Ya s(strlit "klen")n/\2*w2n n+4<dimword 64.
Definition YcEl {F}(s:state 64 F):=exists key len floor,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) /\Yzb s key len floor/\floor<=w2n Yy.
Theorem YcEm {F}(start s:state 64 F):code start=Yi ->(forall st,reached QG.entry_call start setter_body st ->YcEk st) ->reached QG.entry_call start YyT s ->YcEl s.
Proof.
intros C Input At.
destruct(YeW _ _ _ _ _ _ delete_arm_origin C At)as(st&Site&Path).
destruct(Input st Site)as(hp&n&Hp&Lim&K&Fit).
pose proof(YJ _ _ C _ _ Site)as Cs.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &Decl&p3&st3& [= <-] &SeqEdge&p4&st4& [= <-] &Cond&_& <-).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ delete_arm_origin Cs Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m"))as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEG entry z hp n val Cs Hp Lim En Fit Exec)as(mode&_&Eq&_).
destruct Eq as(-> &_&Cap&Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:try match goal with H: (if ?b then _ else _)=_|- _=>destruct b in H;[|discriminate H]end.
all:eexists;eexists;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End Qt2.
Module QKT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcC Qc9 QaW Qav Qaq.
Definition invokes_name f(p:prog 64):=match p with panLang.Call _ n _|DecCall _ _ n _ _=>bool_decide(n=f)|_=>false end.
Definition YcEn marker f site:=YAU marker Ymt(fun n=>bool_decide(n=f)) /\ excludes_site(Yip marker Ymt)(fun _=>true)QG.entry_call=true/\ marker QG.entry_call=false/\YeM(invokes_name f)QG.entry_call=[site].
Lemma YcEo {F} marker f site body(start en:state 64 F):YcEn marker f site ->marker body=true ->code start=Yi ->reached QG.entry_call start body en ->exists caller args ls rt,reached QG.entry_call start site caller/\ YN site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Ygi _ _ _ D Parents QG.entry_call start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc3 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;destruct Only as[<-|[]];eauto 8.
Qed.
Definition Y7F:=Yh guestFn__mpt_delete_node.
Definition YcEp:=match Y7F with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YcEq:=[binding_tail;declaration_tail;declaration_tail;seq_first].
Definition YcEr:=YJ9 YcEq(invokes_name(strlit "_mpt_delete_node_body")).
Definition YcEs(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "top") &&bool_decide(b=strlit "res") &&bool_decide(c=strlit "go")|_=>false end.
Definition YcEt:=match Yh guestFn_mpt_set with DecCall _ _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Example wrapper_single_call:YcEn YcEr(strlit "_mpt_delete_node")YcEt.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_single_call:YcEn YcEs(strlit "_mpt_delete_node_body")YcEp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_call_route:unique_route YcEq(invokes_name(strlit "_mpt_delete_node_body"))Y7F YcEp.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QKT.
Module Qnz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH QFF Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Quu Qt2 QKT.
Definition YcEu {F}(s:state 64 F):=exists key len floor,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")(n2w 0) /\Yzb s key len floor/\floor<=w2n Yy.
Definition YOk:=List.map(fun k=>(strlit k,One))["node";"key";"klen";"level"].
Example delete_wrapper_decl:FLOOKUP Yi(strlit "_mpt_delete_node")=Some(YOk,(Y7F,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcEv {F}(s:state 64 F)ls rt:code s=Yi ->YcEl s ->QJ.entry_call s(strlit "_mpt_delete_node")Y3n Y7F ls rt ->YcEu(set_locals ls(dec_clock s)).
Proof.
intros C(key&len&floor&Pair&Slice) (vs&Args&Look&Tick).
cbn[Y3n OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root"))as[v|];[|discriminate Args].
change(Some[v;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YOk set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.
Theorem YcEw {F}(start en:state 64 F):code start=Yi -> (forall s,reached QG.entry_call start YyT s ->YcEl s) ->reached QG.entry_call start Y7F en ->YcEu en.
Proof.
intros C Enc At;destruct(YcEo _ _ _ Y7F start en wrapper_single_call eq_refl C At)as(s&args&ls&rt&Site& (_&A) &Enter& ->).
change(Y3n=args)in A;subst args.
exact(YcEv s ls rt(YJ _ _ C _ _ Site)(Enc s Site)Enter).
Qed.
Lemma YcEx {F}(s t:state 64 F):code s=Yi ->YcEu s ->follows_route YcEq Y7F s YcEp t ->YcEu t.
Proof.
intros C(key&len&floor&K&L&Le&Slice)Path.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &D1&p3&st3& [= <-] &D2&p4&st4& [= <-] &SeqEdge&_& <-).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:exists key,len,floor;split;[|split;[|split]];try exact Slice;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qnz.
Module Qa0.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD QeK Qfl QxW Qdi QlZ.
Definition tx_rows:list record_table:=[Build_record_table 8 20 24 32;Build_record_table 16 20 24 32;Build_record_table 24 52 56 32;Build_record_table 32 20 24 8;Build_record_table 40 52 56 8;Build_record_table 48 32 32 8;Build_record_table 56 20 24 8;Build_record_table 64 52 56 8].
Definition YcEy:prog 64:=Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))).
Definition YcEz:=match tx_rows with[]=>YcEy|r::rs=>Ybo2(strlit "ts")r(fold_right(Ybnw(strlit "ts"))YcEy rs)end.
Example tx_initializer_shape:YbDo=Seq(panLang.Store(YRF(strlit "ts")(n2w 0))(Var Global(strlit "bs")))YcEz.
Proof. reflexivity. Qed.
Lemma YcF0 {F}:@Ybnx F(strlit "ts")72[]YcEy.
Proof.
intros s t base hp ret M Ts Ptr Al Low Base Limit Run.
destruct(YaE(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
exists hp;split;[change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord hp));rewrite FLOOKUP_UPDATE;exact Ptr|].
split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]].
Qed.
Theorem YcF1 {F}:@Ybnx F(strlit "ts")72 tx_rows YcEz.
Proof.
assert(C:plan_fields_ok 72 tx_rows=true)by(vm_compute;reflexivity).
unfold tx_rows,YcEz;cbv iota beta zeta.
apply Ybo4;[now left|vm_compute;reflexivity|exact(Yjg 72 tx_rows C)|exact(proj1(proj2(proj2(Ybo5 _ _ _ C))))|].
apply Ybo6;[now left|vm_compute;reflexivity|apply YcF0].
Qed.
End Qa0.
Module QaKQ.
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
Import QN QT Qax QQ QaP Qad Qbw Qh5 Qeg QaN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qae QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qd6 Qpc QjC Qc8 Qqz QsK Qzl Qyr QmQ Qce QaT QaD Qam QeK Qag Qfl QxW Qdi Qa0 QlZ QaN.
Import Parameters.
Theorem YcF2 {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\exists stop,Yn t stop/\aligned 3 stop/\w2n hp+72<=w2n stop<=w2n Yy/\ records_in_order t hp(Yab hp(n2w 72))stop tx_rows.
Proof.
intros M Ptr[Low Fit]E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDo,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE first YbDo s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(w&Args&Arg& ->).
injection Args as<-.
destruct(YdX(set_locals ls(dec_clock s))z(n2w 72)v(proj1 M)Arg Call)as(base&At&Room&Limit& -> &Mem&Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At.
unfold Yn in Ptr;rewrite Ptr in At;injection At as<-;specialize(Room Fit).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Heap:Yn bound(Yab hp(n2w 72))).
{ unfold Yn,bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 72))));rewrite Glob,FLOOKUP_UPDATE;reflexivity. }
assert(A:aligned 3(Yab hp(n2w 72)))by apply aligned_align.
change(w2n(n2w 72:word 64))with 72 in Room.
assert(Binding:FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp)).
{ rewrite(Yap(strlit "ts")YT6(Ybnz _(or_introl eq_refl)) (YbDo,bound) (proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Finish);exact Ts. }
split;[exact Binding|].
rewrite tx_initializer_shape in Finish.
destruct(YcV _ _ _ _ _ _ Finish)as(mid&Store&Tail).
destruct(Ybm _ _ _ _ Store)as(_&G).
unfold Yn in Heap.
destruct(YcF1 mid t hp(Yab hp(n2w 72))ret(YI _ _ _ _ Store Mb)ltac:(rewrite G;exact Ts)ltac:(unfold Yn;rewrite G;exact Heap)A ltac:(lia)Room Limit Tail)as(stop&H&Al&End&Rows&_).
exists stop;split;[exact H|split;[exact Al|split;[lia|exact Rows]]].
Qed.
  End QaKQ.
Module QJv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlJ QG QcT QkC Qaq QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qaq Qav QPZ.
Import alignment.
Import QaT Qt2 Qc9 QcC Qa7k.
Definition setter_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key")|_=>false end.
Example setter_writers_exclusion:forallb(YaF setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_init_exclusion:forallb(YaF setter_site YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcF3 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->setter_site p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU setter_site YjX setter_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy4 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2n YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel setter_site setter_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Example setter_call_origins:YAU(QaX.YJ9 YcEj(YcEi(strlit "_mpt_delete_node")))Ymt(fun f=>bool_decide(f=strlit "mpt_set")).
Proof. vm_compute;split;reflexivity. Qed.
Example setters_are_statements:forallb(YaF(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcF4 {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->YcEk st.
Proof.
intros M Base Site;destruct(YcF3 start st setter_body M Base eq_refl Site)as(hp&Hp&Low&High&Al).
destruct setter_call_origins as(D&Parents).
destruct(Ygi _ _ _ D Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&Seen&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->].
- match type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>destruct(YbGr start u kind args setter_body ls rt(proj1 M)Seen Enter)as(n&K&Bound)end.
exists hp,n;split;[exact Hp|split;[exact High|split;[exact K|change(2*w2n n+4<18446744073709551616);lia]]].
- discriminate No.
Qed.
Theorem YcF5 {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YyT s ->YcEl s.
Proof. intros M B;apply(YcEm start s(proj1 M));intros;now apply(YcF4 start). Qed.
End QJv.
Module QnH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaq QKT Qnz QJv QQ.
Import Parameters.
Lemma YcF6 {F}(s:state 64 F)args ls rt:YN YcEp(strlit "_mpt_delete_node_body")args ->code s=Yi ->YcEu s ->QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yh guestFn__mpt_delete_node_body)ls rt ->YcEu(set_locals ls(dec_clock s)).
Proof.
intros(_& <-)C(key&len&floor&K&L&Lv&Slice) (vs&Args&Look&Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
destruct(FLOOKUP(locals s)(strlit "node"))as[node|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YOk,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YOk set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.
Theorem YcF7 {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->YcEu en.
Proof.
intros M Base At.
destruct(YcEo _ _ _(Yh guestFn__mpt_delete_node_body)start en body_single_call eq_refl(proj1 M)At)as(s&args&ls&rt&Site&Call&Enter& ->).
destruct(YeW _ _ _ _ _ _ body_call_route(proj1 M)Site)as(w&Wrapper&Route).
pose proof(YcEw start w(proj1 M) (fun s=>YcF5 start s M Base)Wrapper)as Key.
exact(YcF6 _ _ _ _ Call(YJ _ _(proj1 M)_ _ Site) (YcEx _ _(YJ _ _(proj1 M)_ _ Wrapper)Key Route)Enter).
Qed.
End QnH.
Module QO6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbe QaB Qf8 QwN QNS QwP QGZ.
Import lemmas.
Import QdL QmP Qdb Qaa QOf QkH Qnj.
Import Parameters.
Lemma YcF8 {F}(start:state 64 F)keys:code start=Yi ->List.In(strlit "seg")keys ->List.In(strlit "sl")keys ->YcEX start keys(YtY true).
Proof.
intros C Is Il s t key len level At W K L Lv Cap E;destruct(W _ Is)as(seg&S);destruct(W _ Il)as(sl&Sl).
pose proof(YcEO start s key level len seg sl C At K Lv L S Sl Cap)as Fits.
exists(level+sl)%w;split;[exact(YcEV s t level sl Lv Sl E)|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[exact Fits|pose proof(w2n_lt len);lia].
Qed.
Lemma YcF9 {F}(start:state 64 F)keys:code start=Yi ->YcEX start keys YcEI.
Proof.
intros C s t key len level At W K L Lv Cap E.
pose proof(YcER start s level len C At Lv L Cap)as Fit.
destruct(YdW _ _ _ _ _ _ E)as(v&u&Read&Run& ->).
exists(level+n2w 1)%w;split.
- apply(Ycy s u(strlit "idx")(strlit "level")_ ltac:(discriminate));exact(YcEW _ u level(Yat s(strlit "idx")v(strlit "level")level ltac:(discriminate)Lv)Run).
- rewrite Yo by(pose proof(w2n_lt len);lia);lia.
Qed.
Theorem YcFA {F}(start:state 64 F):code start=Yi ->YcEX start[]YjH.
Proof.
intros C;unfold YjH,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[apply YcEY;reflexivity|apply YcF8;[exact C|cbn;tauto|cbn;tauto] |apply YcF9;exact C|apply cursor_seq;[reflexivity| |] |apply YcEZ|apply YcEb;[unfold YcEa;repeat split;discriminate|intros;eapply Yg4;eassumption|] |apply YcEc;[unfold YcEa;repeat split;discriminate|]].
Qed.
End QO6.
Module QaKR.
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
Import QT QN Qae Qad Qcr QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint allocation_prefix(xs:list(mlstring*N))(tail:prog 64):prog 64:=match xs with[]=>tail|(key,n)::more=>Seq(Ymg key n)(allocation_prefix more tail)end.
Fixpoint allocation_result(xs:list(mlstring*N))(hp:word 64)(gs:fmap varname(v 64)):word 64*fmap varname(v 64):=match xs with[]=>(hp,gs) |(key,n)::more=>let next:=Yab hp(n2w n)in allocation_result more next((gs|+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp))end.
Definition YcFB(x:mlstring*N):=negb(bool_decide(fst x=strlit "heap_ptr")) && (snd x<? dimword 64).
Theorem YcFC {F} xs tail(s t:state 64 F)hp ret:List.forallb YcFB xs=true ->code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(allocation_prefix xs tail,s)=(Some(panSem.Return ret),t) ->let '(last,gs):=allocation_result xs hp(globals s)in exists u,globals u=gs/\Yn u last/\w2n hp<=w2n last<=w2n Yy/\code u=Yi/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction xs as[|[key n]xs IH];intros s hp Valid C H Hi E.
- cbn[allocation_result];exists s;repeat apply conj;assumption||reflexivity.
- cbn[List.forallb]in Valid;apply andb_true_iff in Valid as(A&More).
unfold YcFB in A;apply andb_true_iff in A as(K&Nn);apply Bool.negb_true_iff in K;apply N.ltb_lt in Nn.
assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst key;discriminate K);change(n<dimword 64)in Nn.
destruct(YaE(Ymg key n) (allocation_prefix xs tail)s t ret eq_refl E)as(b&Alloc&Rest).
destruct(Ytr s b key n hp C H Hi Nn Alloc)as(Room&High&Al&G).
set(next:=Yab hp(n2w n))in*.
assert(Hb:Yn b next).
{ unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
pose proof(IH b next More(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Hb High Rest)as Suf.
cbn[allocation_result];fold next;rewrite<-G;destruct(allocation_result xs next(globals b))as[last gs].
destruct Suf as(u&Gu&Ptr&Range&Code&End);exists u;repeat apply conj;assumption||lia.
Qed.
End QaKR.
Module QaKS.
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
Import QT QN Qae Qad Qcr QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa2.
Definition YcFD:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32);(strlit "mpt_nib_scratch",64)].
Definition YcFE:=match Yh guestFn_mpt_init with Seq _(Seq _(Seq _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition YcFF:=Ymg(strlit "mpt_hash_scratch")40.
Definition YcFG:=Ymg(strlit "mpt_key_scratch")16.
Example mpt_init_phrases:Yh guestFn_mpt_init=allocation_prefix YcFD(Seq YcFF(Seq YcFG YcFE)).
Proof. reflexivity. Qed.
Theorem YcFH {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists out last,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\Yn t last/\ w2n hp<=w2n out/\w2n out+40<=w2n last<=w2n Yy.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcFC YcFD _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcFD hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaE YcFF _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ytr u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yab out(n2w 40))in*.
assert(Hb:Yn b after_hash)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaE YcFG _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ytr b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFE=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbN k _(YbK k 6)_ Q z t _ Cz End). }
exists out,(Yab after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yn;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaKS.
Module Qks.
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
Import QT QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QaKS QJ Qag QlY Qav Qpa Qc7 Qch QaS QbI Qaq Qak ProtectedGlobal QaM QaA.
Definition YD5:=discard "mpt_init" [].
Definition YF2:=match YFi with Seq _(Seq _ p)=>p|_=>panLang.Skip end.
Definition Ytq(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "mpt_init")).
Definition YcFI(f:funname):=negb(bool_decide(f=strlit "main")).
Definition YcFJ(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init")|_=>false end.
Example mpt_scratch_checks:List.forallb(entry_ok(strlit "mpt_hash_scratch")Ytq)(functions guestAst)=true/\ keeps_key(strlit "mpt_hash_scratch")Ytq YF2=true/\ List.forallb(YaF YcFJ YcFI)(functions guestAst)=true/\ excludes_site YcFJ YcFI YF2=true/\ check_marks[]YF2=true/\Yg5 YF2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcFK {F}(s t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YD5,s)=(None,t) ->exists out,w2n hp<=w2n out/\forall observer,List.forallb(YaF observer writer_family)(functions guestAst)=true ->forall p u,reached YF2 t p u ->observer p=true ->FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\YaK(w2n out+40)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YcFH(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out&last&Out&Last&Lo&End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_scratch_checks as(Closed&Safe&Ex&Pure&Marks&Writes).
split;[rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(YnQ YF2 _(w2n out+40)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End Qks.
Module Qd1.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qag QlY Qav Qc7 QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QJj.
Definition YcFL(p:prog 64):=transaction_array_mark p||match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_host_input")||bool_decide(f=strlit "nodedb_build")|_=>false end.
Definition YHP(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit["mem_init";"sha256_init";"keccak_init";"ssz_init";"alloc";"trap_with";"mpt_init";"memzero";"memcpy";"keccak256";"keccak_absorb_block";"keccak_f1600"]).
Example witness_observer_checked:List.forallb(YaF YcFL YHP)(functions guestAst)=true/\ List.forallb(YaF YcFL writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcFM {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcFL YHP a=true ->YcFL p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 witness_observer_checked)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Definition YcJ {F}(start:state 64 F):=List.fold_left(fun s p=>snd(evaluate(p,s)))[YgB;Ynl;YnR;mpt_ssz_start;YD5] (set_locals FEMPTY(dec_clock start)).
Theorem YcFN {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcFL p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaK(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcFM YgB _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(YcFM Ynl _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcFM YnR _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcFM mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcFM YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAd ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFK d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcFL(proj2 witness_observer_checked)p u T5 Mark)as(Val&Span).
exists out;split;[|auto].
unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qd1.
Module QPi.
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
Import QT QN Qcr QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qc7 QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qd1 QJv Qan Qcr.
Example setter_scratch_checks:List.forallb(YaF setter_site YHP)(functions guestAst)=true/\ List.forallb(YaF setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcFO {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site setter_site YHP a=true ->setter_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 setter_scratch_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcFP {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached QG.entry_call start p u ->Yb6 u Yc1 Yc0 YG/\exists out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaK(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcFO YgB _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(YcFO Ynl _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcFO YnR _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcFO mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcFO YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAd ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFK d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable setter_site(proj2 setter_scratch_checks)p u T5 Mark)as(Val&Span).
split;[exact(Y94 entry a b c M0 Base Mem Sha Sponge p u T3)|exists out;split;[|auto]].
unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QPi.
Module QPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Import alignment.
Import QaP.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAn Qbb Qad QaD QLs QaKP Quu.
Lemma YcFQ {F} (s t:state 64 F)src size dest n dst floor:code s=Yi ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(YcE3 src size dest,s)=(None,t) ->YdV s t(w2n dst)(2*w2n n).
Proof.
intros C N D Fit Room Limit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as<-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst/\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out&Count);exact(proj2(YaGO entry z dst n ret Out Count Fit ltac:(lia)Body)).
Qed.
Theorem YcFR {F} (s t:state 64 F)hp n hashed key src ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->evaluate(YcE7 hashed key src,s)=(Some(panSem.Return ret),t) ->YdV s t(w2n hp)(2*key_words hashed n).
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in*;set(bytes:=2*count)in*.
destruct(YcE8 s hashed n L)as(_&Size);destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u&Args&Look&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as<-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yez in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(YdX _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&Room&Cap& -> &AllocMem&G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp/\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&Le);destruct(YcE8 entry hashed n Le)as(Count&_).
destruct(YaE(YcE3 src(YcE5 hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y&Call&End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
pose proof(YcFQ entry y src _(Var Local key)(n2w count)hp(w2n(Yab hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as DiffMem.
apply return_state in End;subst u;intros a Outside;change(memory y a=memory s a);rewrite DiffMem.
- change(memory z a=memory s a);rewrite AllocMem;reflexivity.
- rewrite W;exact Outside.
Qed.
End QPl.
Module QPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qa2.
Import QaM QvB.
Import alignment.
Import QaP QeZ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAn Qbb Qad QaD.
Import ProtectedGlobal Qa2.
Import QMz QPl QaP QXo Qgc Qcr QeZ.
Theorem YcFS {F}(s t:state 64 F)hp n ret st pad frontier out frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->Yb6 s st pad frontier ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+32<=dimword 64 ->(forall a,cells frame a ->w2n a+8<=w2n hp) ->Yy6 frame st pad out ->holds frame(memory s) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Code Hp Lim N Fit(St&Pad&As&Ap&Rst&Rpad)Output Room Protect HashOK Own Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YcEB)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq YcEC YcED,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya2 _ _ _ _ Secure)as(z&Hash&Rest);exfalso;exact(YcEF z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaE YcEC _ s t ret eq_refl Secure)as(z&Hash&Enc).
pose proof(YbN _ _(YbK _ 16)YcEC key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybf _ YcEC eq_refl s z None Hash Logic.I);exact N).
assert(OwnZ:holds frame(memory z)).
{ apply(YbnH s z(Var Local(strlit "key"))(Var Local(strlit "klen"))(Var Global(strlit "mpt_hash_scratch"))st pad out n Code St Pad Output N As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)Room Hash);assumption. }
pose proof(YcFR z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Diff.
apply(YbIn z t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact OwnZ].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YcFR s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Diff.
apply(YbIn s t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact Own].
Qed.
End QPm.
Module Q66.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX QFF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn Qli.
Import lemmas.
Import asm.
Import alignment.
Import Qaa.
Definition YLV(key:word 64)(count:N):footprint:=fun a=>exists i,i<count/\a=byte_align(key+n2w i)%w.
Definition YcFT(domain:word 64->Prop)(endian:bool)(key:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=YLV key count;holds:=fun m=>forall i,i<count ->exists w,mem_load_byte m domain endian(key+n2w i)%w=Some w/\w2n w<16|}.
intros m m' Same Bytes i In;destruct(Bytes i In)as(w&Word&Small).
exists w;split;[unfold mem_load_byte;rewrite(Same _(ex_intro _ i(conj In eq_refl)));exact Word|exact Small].
Defined.
Theorem YcFU {F}(s t:state 64 F)p out key len floor writes:evaluate(p,s)=(out,t) ->Yzb s key len floor ->YvZ writes(memory s)(memory t) ->YiA(YLV key(w2n len))writes ->Yzb t key len floor.
Proof.
intros E(Fit&Bytes)Stores Sep;split;[exact Fit|].
pose proof(Y5F(YcFT(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Stores Sep Bytes)as Framed.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
intros i In;destruct(Framed i In)as(w&Word&Small);exists w;split;[unfold Yh4;rewrite Dom,Be;exact Word|exact Small].
Qed.
Lemma YcFV(key len:word 64)floor a:w2n key+w2n len<=floor ->floor<dimword 64 ->YLV key(w2n len)a ->w2n a<floor.
Proof.
intros Fit Cap(i&B& ->);unfold byte_align;rewrite w2n_align;change(w2n(key+n2w i)%w/8*8<floor).
rewrite Yo by lia;pose proof(N.mul_div_le(w2n key+i)8 ltac:(lia));nia.
Qed.
End Q66.
Module QOR.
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
Import QT QU QN Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8 QgE.
Import Parameters.
Import alist.
Import Qaa QaB QJ QU Qgb.
Import Parameters.
Import QaP.
Import extra.
Import Qa6 Qkb Q66 QFF.
Theorem YcFW {F} ext(s t:state 64 F)fp sp parent:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s Ybw parent ->push_locals s ext ->evaluate(YtY ext,s)=(None,t) ->YvZ(fun a=>w2n fp<=w2n a)(memory s)(memory t).
Proof.
intros C Sp Fp Range Top Fields E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,Yz4 in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(Yzk(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=YqL(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(Yb91 ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Yb91 ext<>key ->Ya s key w ->Ya entry key w)by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(Par:Ya entry Ybw parent)by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]Fs];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct Fs as(seg&len&S&L);exists seg,len;split|destruct Fs as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(Yb92 ext entry u q parent Q Par Inputs Fill)as(ws& (_&_&_&Effect) &Off).
intros a Below;change(memory u a=memory s a);rewrite Effect.
assert(Old:memory entry a=memory s a)by(change(memory z a=memory s a);rewrite Mem;reflexivity).
clear Effect;rewrite Old;generalize(memory s a);induction Off as[|[i w]rest Bound Others IH];intros old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|];[|reflexivity].
subst a;cbn[fst]in Bound;rewrite Yo in Below by(pose proof(w2n_lt sp);lia);lia.
Qed.
Theorem YcFX {F} ext(s t:state 64 F)fp sp parent key len floor:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s Ybw parent ->push_locals s ext ->evaluate(YtY ext,s)=(None,t) ->floor<=w2n fp ->Yzb s key len floor ->Yzb t key len floor.
Proof.
intros C Sp Fp Order Top Inputs E Ceiling Slice.
eapply(YcFU s t _ _ key len floor _ E Slice(YcFW ext s t fp sp parent C Sp Fp Order Top Inputs E)).
intros a Read;pose proof(YcFV key len floor a(proj1 Slice)ltac:(pose proof(w2n_lt fp);lia)Read);lia.
Qed.
End QOR.
Module QaKT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QgE Qkb QaB QU QOR Qf8 QJd Qxs QqZ QbB QaZ QaO.
Definition YcFY:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]).
Lemma YcFZ {F}(s:state 64 F)node idx v:Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->eval s YcFY=Some v ->v=ValWord(YkX(memory s)node(w2n idx)).
Proof.
intros Nn Ix;set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qxs.slot_address node(w2n idx)))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nn,Ix.
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(Qxs.slot_address node(w2n idx)))).
rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(YkX(memory s)node(w2n idx)));cbn[eval];rewrite A;unfold YkX.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YcFa {F}(s t:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s Ybw parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(Yb8o(strlit "fr2"),s)=(None,t) ->Ya t(strlit "node")(YkX(memory t)node(w2n idx)).
Proof.
intros Q Par Nn Ix Run.
destruct(Yb8p s q _ _ s t(Yb8t s q parent node idx Q Par Nn Ix)eq_refl Run)as(u&Loc&_&_&Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya2 _ _ _ _ Tail)as(m&Top&More);destruct(Ya2 _ _ _ _ More)as(z&AssignNode&Rest).
destruct(YcZ _ _ _ _ Top)as(top&ReadTop& ->).
destruct(YcZ _ _ _ _ AssignNode)as(v&Read& ->).
assert(N':Ya(set_var Ybw top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
assert(I':Ya(set_var Ybw top u)(strlit "idx")idx)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "idx")=Some(ValWord idx));rewrite Loc;exact Ix).
pose proof(YcFZ _ _ _ _ N' I' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(Yb8u p eq_refl st t Rest)as Obs;unfold Ya;rewrite(Ybf(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcFb {F}(s t:state 64 F)node idx parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s Ybw parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->w2n node+176<=w2n fp ->evaluate(YtY false,s)=(None,t) ->Ya t(strlit "node")(YkX(memory s)node(w2n idx)).
Proof.
intros C Sp Fp Order Top Nn Ix I16 Room E.
assert(Fields:Qf8.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YcFW false s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(Qxs.slot_address node(w2n idx))<w2n fp).
{ unfold Qxs.slot_address;rewrite Yo by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:YkX(memory t)node(w2n idx)=YkX(memory s)node(w2n idx))by(unfold YkX;rewrite Frame by lia;reflexivity).
rewrite<-Cell.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,Yz4 in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(Yzk(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Space& -> &Mem&Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply Ycy;[discriminate|].
eapply(YcFa entry u(YqL(n2w 40)p)parent node idx);[| | | |exact Fill];unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Ix].
Qed.
End QaKT.
Module Q3G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaZ Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM QvB.
Definition YcFc:list(word64*field_source):= [(n2w 0,field_literal(n2w 2));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0)); (n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "child"))].
Lemma YcFd {F} (s t:state 64 F)base nib nlen child ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(YaAO guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 2) /\ memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)YcFc ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbKz(strlit "nd")YcFc s t base ret Base V Run)as W.
unfold Ya in*.
split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcFc YbKx field_value]in W;rewrite Nib,Nlen,Ch in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Import SourceSemantics.
End Q3G.
Module QX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM QvB Qav Qbp QlJ QG QcT QkC QaJ Qcj Qg0 QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qcj.
Import Parameters.
Import QaJ Qav QPZ.
Import alignment.
Import QaT.
Definition YcFe(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")|_=>false end.
Example node_alloc_writers_exclusion:forallb(YaF YcFe writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example node_alloc_init_exclusion:forallb(YaF YcFe YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YMM {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YcFe p=true ->reached QG.entry_call s p u ->YgH u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU YcFe YjX node_alloc_init_exclusion YgB(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgB,?st)=(None,?a) |- _=>pose proof(Yy4 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgH a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YV5 YoO a 0)by(apply(Yb2n YoO a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLX YoO a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(YbdS YoO a 0 C B Rel YcFe node_alloc_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QX0.
Module QqW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QgE QU QOR Qf8 Qxs QqZ QaKT.
Import Parameters.
Definition YfI(live:word 64->Prop)(x:word 64):=x=n2w 0 \/live x.
Definition YcFf(limit:N)(m:word 64->word_lab 64)(live:word 64->Prop):=forall node,live node ->let tag:=theWord(m node)in w2n node+32<=limit/\ (tag=n2w 2 ->w2n node+56<=limit/\YfI live(theWord(m(node+n2w 48)%w))) /\ (tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->w2n node+176<=limit/\ forall i,i<16 ->YfI live(YkX m node i)).
Definition YcFg:=YcFf scratchStart.
Lemma YcFh m live lo hi:lo<=hi ->YcFf lo m live ->YcFf hi m live.
Proof.
intros Le Old node In;destruct(Old _ In)as(Header&Ext&Branch);split;[lia|split].
- intro Tag;destruct(Ext Tag)as(R&Ch);split;[lia|exact Ch].
- intros A B C;destruct(Branch A B C)as(R&Ch);split;[lia|exact Ch].
Qed.
Definition YcFi(m m':word 64->word_lab 64):=forall a,w2n a<scratchStart ->m' a=m a \/m' a=panSem.Word(n2w 0).
Lemma YcFj(m m':word 64->word_lab 64)live a:YcFi m m' ->w2n a<scratchStart ->YfI live(theWord(m a)) ->YfI live(theWord(m' a)).
Proof. intros Changes Low Valid;destruct(Changes a Low)as[->| ->];[exact Valid|left;reflexivity]. Qed.
Lemma YcFk m m' live:YcFi m m' ->YcFg m live ->YcFg m' live.
Proof.
intros Ch Old node In;destruct(Old node In)as(Room&Ext&Branch);split;[exact Room|].
destruct(Ch node ltac:(lia))as[Tag|Zero].
- rewrite Tag;split.
+intro E;destruct(Ext E)as(B&Child);split;[exact B|].
apply(YcFj m m' _ _ Ch);[assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia|exact Child].
+intros N0 N1 N2;destruct(Branch N0 N1 N2)as(B&Kids);split;[exact B|intros i I16].
unfold YkX;apply(YcFj m m' _ _ Ch);[|exact(Kids i I16)].
unfold Qxs.slot_address;assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia.
- rewrite Zero;cbn[theWord];split;[discriminate|intro Bad;contradiction].
Qed.
Theorem YcFl {F}(s t:state 64 F)live node idx parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->Ya s Ybw parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->YcFg(memory s)live ->live node ->let tag:=theWord(memory s node)in tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->evaluate(YtY false,s)=(None,t) ->YcFg(memory t)live/\ exists child,Ya t(strlit "node")child/\YfI live child.
Proof.
intros C Sp Fp(Base&Order)Top Nn Ix I16 Closed Live tag N0 N1 N2 Run.
destruct(Closed node Live)as(_&_&Branch);destruct(Branch N0 N1 N2)as(Room&Children).
assert(Fields:Qf8.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YcFW false s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply YcFk;[|exact Closed]|exists(YkX(memory s)node(w2n idx));split].
- intros a Low;left;apply Frame;lia.
- exact(YcFb s t node idx parent sp fp C Sp Fp Order Top Nn Ix I16 ltac:(lia)Run).
- exact(Children _ I16).
Qed.
End QqW.
Module Q3T.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import Parameters.
Import QqW.
Lemma YcFm live(fresh x:word 64):YfI live x ->YfI(fun a=>live a \/a=fresh)x.
Proof. unfold YfI;tauto. Qed.
End Q3T.
Module QuI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import QU QaZ.
Import Parameters.
Import Qax QvB QaP.
Definition YcFn:list(word64*field_source):=[(n2w 0,field_local(strlit "root_node"));(n2w 8,field_local(strlit "secured"))].
Definition YcFo(base root secured:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=base \/a=(base+n2w 8)%w;holds:=fun m=>m base=panSem.Word root/\m(base+n2w 8)%w=panSem.Word secured|}.
intros m m' Same(R&S);rewrite(Same _(or_introl eq_refl)),(Same _(or_intror eq_refl));auto.
Defined.
Lemma YcFp {F}(s t:state 64 F)base root sec ret:Ya s(strlit "m")base ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->evaluate(YaAO guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->holds(YcFo base root sec)(memory t).
Proof.
intros M R S Run.
assert(V:forall off f,List.In(off,f)YcFn ->exists v,field_value s f=Some(Val v)).
{ intros off f[H|[H|[]]];injection H as<- <-;cbn[field_value];eexists;eassumption. }
pose proof(YbKz(strlit "m")YcFn s t base ret M V Run)as W.
unfold Ya in R,S;split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcFn YbKx field_value]in W;rewrite R,S in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YcFq {F}(s t:state 64 F)base root sec ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->Y3D s t base 16 ret/\holds(YcFo base root sec)(memory t).
Proof.
intros C Hp Lim Root Sec Run;split.
- apply(YaAN(strlit "m")[strlit "root_node";strlit "secured"]16(YaAO guestFn_mpt_new)); [cbn;intuition discriminate|vm_compute;reflexivity|reflexivity|exact C|exact Hp|exact Lim|intros k[<-|[<-|[]]];eexists;eassumption|exact Run].
- destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdX _ _(n2w 16)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 16:word64)))(strlit "n")=Some(ValWord(n2w 16:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(ptr&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
apply(YcFp entry u base root sec ret);[| | |exact Tail];unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QuI.
Module Qxg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import Qaa Qxs QqZ.
Import Parameters.
Import QqW QvB QaP.
Definition YcFr(base:word 64)(live:word 64->Prop)(a:word 64):=w2n a+8<=w2n base/\exists node,live node/\(a=node \/a=(node+n2w 48)%w \/exists i,i<16/\a=Qxs.slot_address node i).
Definition YcFs(base:word 64)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YcFr base live;holds:=fun m=>YcFf(w2n base)m live|}.
intros m m' Same Closed node In;destruct(Closed node In)as(Room&Ext&Branch).
assert(Tag:m' node=m node)by(apply Same;split;[lia|exists node;tauto]).
rewrite Tag;split;[exact Room|split].
- intro Kind;destruct(Ext Kind)as(Fit&Child);split;[exact Fit|].
assert(S:m'(node+n2w 48)%w=m(node+n2w 48)%w).
{ apply Same;split;[rewrite Yo by(pose proof(w2n_lt base);lia);lia|exists node;tauto]. } now rewrite S.
- intros N0 N1 N2;destruct(Branch N0 N1 N2)as(Fit&Children);split;[exact Fit|intros i I16].
unfold YkX;rewrite Same;[exact(Children i I16)|split].
+unfold Qxs.slot_address;rewrite Yo by(pose proof(w2n_lt base);lia);lia.
+exists node;split;[exact In|right;right;exists i;auto].
Defined.
End Qxg.
Module QHO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2.
Definition YP4:=match setter_body with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcFt:=match YP4 with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Lemma YcFu {F}(s:state 64 F)v:eval s YcFt=Some v ->exists handle root,Ya s(strlit "m")handle/\memory s handle=Word root/\v=ValWord root.
Proof.
cbn[YcFt YP4 setter_body Yh guestFn_mpt_set body eval OPT_MMAP].
destruct(FLOOKUP(locals s)(strlit "m"))as[[[m]| |]|]eqn:M;try discriminate.
change((if classical_dec(memaddrs s(m+(n2w 0+n2w 0))%w)then Some(Val(memory s(m+(n2w 0+n2w 0))%w))else None)=Some v ->exists handle root,Ya s(strlit "m")handle/\memory s handle=Word root/\v=ValWord root).
rewrite !(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate;destruct(memory s m)as[root]eqn:R.
intros[= <-];exists m,root;unfold Ya;auto.
Qed.
Lemma YcFv {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YyT s ->exists before handle root,reached QG.entry_call start YP4 before/\ Ya before(strlit "m")handle/\memory before handle=Word root/\memory s=memory before/\Ya s(strlit "root")root.
Proof.
intros C At;assert(Route:unique_route[declaration_tail;seq_first;conditional_yes](YcEi(strlit "_mpt_delete_node"))YP4 YyT)by(exact(proj2 delete_arm_origin)).
destruct(YeW _ _ _ _ _ _ Route C At)as(st&Seen&p&st1& [= <-] &Decl&p2&st2& [= <-] &SeqEdge&p3&st3& [= <-] &Cond&_& <-).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:match goal with Read:eval ?before(panLang.Load _ _)=Some ?v|- _=>destruct(YcFu before v Read)as(handle&root&Handle&Rd& ->)end.
all:eexists;exists handle,root;split;[exact Seen|split;[exact Handle|split;[exact Rd|split;[reflexivity|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QHO.
Module QEu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan QaP Qgc QeZ QuI Qxg QqW Qxs Qaa.
Import Parameters.
Definition YgK(out:word 64):=N.max(w2n YG)(w2n out+40).
Lemma YcFw frame out: (forall a,cells frame a ->YgK out<=w2n a) ->Yy6 frame Yc1 Yc0 out.
Proof.
intros Above;unfold Yy6,YiA,YnO;repeat split;intros a Read[Touch _];specialize(Above a Read);unfold YgK in Above;change(w2n YG)with 2701132496 in Above;change(w2n Yc1)with 2701132160 in*;change(w2n Yc0)with 2701132360 in*;lia.
Qed.
Lemma YcFx handle root sec hp out:w2n handle+16<=w2n hp ->YgK out<=w2n handle ->owned_below(YcFo handle root sec)hp/\Yy6(YcFo handle root sec)Yc1 Yc0 out.
Proof.
intros Fit Low;pose proof(w2n_lt hp)as Cap;split.
- intros a[->| ->];[lia|rewrite Yo by lia;lia].
- apply YcFw;intros a[->| ->];[lia|rewrite Yo by lia;lia].
Qed.
Lemma YcFy {F}(s:state 64 F)hp live out:w2n hp<=w2n Yy ->YcFf(w2n hp)(memory s)live -> (forall n,live n ->YgK out<=w2n n) ->owned_below(YcFs hp live)hp/\Yy6(YcFs hp live)Yc1 Yc0 out.
Proof.
intros Lim Closed Above;split;[intros a[B _];exact B|apply YcFw].
intros a(End&node&In& [->|[->|(i&I& ->)]]);specialize(Above node In);try exact Above;destruct(Closed node In)as(Header&_);assert(Cap:w2n Yy+176<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- unfold Qxs.slot_address;rewrite Yo by lia;lia.
Qed.
End QEu.
Module QaKU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj Qnz.
Import Parameters.
Import Qnj Qaq Qt2 QKT Qnz Quu QJv QHO.
Lemma YcFz {F}(s:state 64 F)ls rt root:code s=Yi ->YcEl s ->Ya s(strlit "root")root ->QJ.entry_call s(strlit "_mpt_delete_node")Y3n Y7F ls rt ->Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros C(key&len&floor&Pair&Slice)Root(vs&Args&Look&Tick).
cbn[Y3n OPT_MMAP eval]in Args;rewrite Pair in Args.
rewrite Root in Args.
change(Some[ValWord root;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[YOk set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YcG0 {F}(s t:state 64 F)root:code s=Yi ->Ya s(strlit "node")root ->follows_route YcEq Y7F s YcEp t ->memory t=memory s/\Ya t(strlit "node")root.
Proof.
intros C Root Path.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &D1&p3&st3& [= <-] &D2&p4&st4& [= <-] &SeqEdge&_& <-).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Root].
Qed.
Lemma YcG1 {F}(s:state 64 F)args ls rt root:YN YcEp(strlit "_mpt_delete_node_body")args ->code s=Yi ->YcEu s ->Ya s(strlit "node")root ->QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yh guestFn__mpt_delete_node_body)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros(_& <-)C(key&len&floor&K&L&Lv&Slice)Root(vs&Args&Look&Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
rewrite Root in Args.
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YOk,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[YOk set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YcG2 {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->exists before handle root,reached QG.entry_call start YP4 before/\ Ya before(strlit "m")handle/\memory before handle=Word root/\memory en=memory before/\Ya en(strlit "node")root.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YcEo _ _ _(Yh guestFn__mpt_delete_node_body)start en body_single_call eq_refl C At)as(s&args&ls&rt&Site&Call&Enter& ->).
destruct(YeW _ _ _ _ _ _ body_call_route C Site)as(w&Wrapper&Route).
pose proof(YJ _ _ C _ _ Wrapper)as Cw.
pose proof(YcEw start w C(fun st=>YcF5 start st M Base)Wrapper)as Key.
destruct(YcEo _ _ _ Y7F start w wrapper_single_call eq_refl C Wrapper)as(st&ar&ls0&rt0&Del& (_&A) &Pass& ->).
change(Y3n=ar)in A;subst ar.
destruct(YcFv start st C Del)as(before&handle&root&Seen&H&Cell&Mem&R).
pose proof(YcFz st ls0 rt0 root(YJ _ _ C _ _ Del)(YcF5 start st M Base Del)R Pass)as W.
destruct(YcG0 _ _ root Cw W Route)as(Ms&Nn).
exists before,handle,root;split;[exact Seen|split;[exact H|split;[exact Cell|split]]].
- change(memory s=memory before);rewrite Ms;exact Mem.
- exact(YcG1 _ _ _ _ root Call(YJ _ _ C _ _ Site)(YcEx _ _ Cw Key Route)Nn Enter).
Qed.
End QaKU.
Module QuF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QJv QPi QPm Qan QaP QuI QqW QHO.
Import Parameters.
Import QEu QaKU.
Definition YcG3 {F}(s:state 64 F):=exists hp handle root sec live out,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\Ya s(strlit "m")handle/\ FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ w2n handle+16<=w2n hp/\YgK out<=w2n handle/\ (forall n,live n ->YgK out<=w2n n) /\holds(YcFo handle root sec)(memory s) /\ YcFf(w2n hp)(memory s)live/\YfI live root.
Definition YcG4:=YJ9[declaration_tail;seq_first;conditional_yes](YcEi(strlit "_mpt_delete_node")).
Example setter_binding_path:unique_route[binding_tail]YcG4 setter_body YP4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcG5 {F}(start before:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcG3 st) ->reached QG.entry_call start YP4 before ->exists handle root live,Ya before(strlit "m")handle/\memory before handle=Word root/\ YcFg(memory before)live/\YfI live root.
Proof.
intros M B Input At;destruct(YeW _ _ _ _ _ _ setter_binding_path(proj1 M)At)as(st&Site&p&u& [= <-] &Edge&_& <-).
destruct(Input st Site)as(hp&handle&root&sec&live&out&Hp&Hm&Out&Room&Low&Nodes&Handle&Closed&Valid).
destruct(YcF4 start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcFP start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcFS entry z hp n val Yc1 Yc0 YG out)as Transfer.
destruct(YcFx handle root sec hp out Room Low)as(Fh&Ph).
destruct(YcFy st hp live out Lim Closed Nodes)as(Ft&Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Closed Exec)as TreeZ.
exists handle,root,live;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
split;[exact(proj1 HandZ)|split;[apply(YcFh _ _(w2n hp)scratchStart Lim TreeZ)|exact Valid]].
Qed.
Theorem YcG6 {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcG3 st) ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->exists root live,Ya en(strlit "node")root/\YcFg(memory en)live/\YfI live root.
Proof.
intros M B Input At;destruct(YcG2 start en M B At)as(st&h&root&Site&H&Cell&Mem&Node).
destruct(YcG5 start st M B Input Site)as(handle&r&live&H0&Cell0&Closed&Valid).
unfold Ya in H0;rewrite H in H0;injection H0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
exists root,live;rewrite Mem;auto.
Qed.
End QuF.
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
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QgE Qkb QaB QU QOR Qf8 QJd QbB QaZ QaO.
Definition YcG7:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]).
Lemma YcG8 {F}(s:state 64 F)node v:Ya s(strlit "node")node ->eval s YcG7=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w)).
Proof.
intro Nn;unfold YcG7;cbn[eval extra.OPT_MMAP];rewrite Nn.
change((if classical_dec(memaddrs s(node+(n2w 48+n2w 0))%w)then Some(Val(memory s(node+(n2w 48+n2w 0))%w))else None)=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w))).
rewrite(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YcG9 {F}(s t:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s Ybw parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Yb8o(strlit "fr"),s)=(None,t) ->Ya t(strlit "node")(theWord(memory t(node+n2w 48)%w)).
Proof.
intros Q Par Nn Seg Len Run.
destruct(Yb8p s q _ _ s t(Yb8s s q parent node seg len Q Par Nn Seg Len)eq_refl Run)as(u&Loc&_&_&Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya2 _ _ _ _ Tail)as(m&Top&More);destruct(Ya2 _ _ _ _ More)as(z&AssignNode&Rest).
destruct(YcZ _ _ _ _ Top)as(top&ReadTop& ->).
destruct(YcZ _ _ _ _ AssignNode)as(v&Read& ->).
assert(N':Ya(set_var Ybw top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
pose proof(YcG8 _ _ _ N' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(Yb8u p eq_refl st t Rest)as Obs;unfold Ya;rewrite(Ybf(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcGA {F}(s t:state 64 F)node seg len parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s Ybw parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->w2n node+56<=w2n fp ->evaluate(YtY true,s)=(None,t) ->Ya t(strlit "node")(theWord(memory s(node+n2w 48)%w)).
Proof.
intros C Sp Fp Order Top Nn Seg Len Room E.
assert(Fields:Qf8.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YcFW true s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(node+n2w 48)%w<w2n fp).
{ rewrite Yo by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:theWord(memory t(node+n2w 48)%w)=theWord(memory s(node+n2w 48)%w))by(rewrite Frame by lia;reflexivity).
rewrite<-Cell.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,Yz4 in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(Yzk(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Space& -> &Mem&Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply Ycy;[discriminate|].
eapply(YcG9 entry u(YqL(n2w 40)p)parent node seg len);[| | | | |exact Fill];unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Seg|exact Len].
Qed.
End QaKV.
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
Import QN QT QU QbL QJ QaX QFF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn QVn Qli.
Import lemmas.
Import asm.
Import alignment.
Import byte.
Import QLr QGo.
Lemma YcGB(addr:word 64)big:get_byte addr(n2w 0)big=n2w 0.
Proof.
unfold get_byte,byte_index;change(dimindex 64/8)with 8.
assert(B:w2n addr mod 8<8)by(apply N.mod_lt;lia).
remember(w2n addr mod 8)as j;assert(E:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
destruct E as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];destruct big;reflexivity.
Qed.
Theorem YcGC {F}(s t:state 64 F)p out key len floor:evaluate(p,s)=(out,t) ->(forall a,memory t a=memory s a \/memory t a=Word(n2w 0)) ->Yzb s key len floor ->Yzb t key len floor.
Proof.
intros E Change(Fit&Bytes);split;[exact Fit|];intros i In.
destruct(Bytes i In)as(w&Read&Small).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&End&_).
unfold Ybof,Yh4,mem_load_byte in*;rewrite Dom,End.
set(addr:=(key+n2w i)%w)in*;destruct(Change(byte_align addr))as[->| ->].
- exists w;auto.
- destruct(memory s(byte_align addr));destruct(classical_dec _)eqn:Check;try discriminate Read.
rewrite YcGB;exists(n2w 0);split;[reflexivity|vm_compute;reflexivity].
Qed.
Theorem YcGD {F}(s t:state 64 F)node key len floor:code s=Yi ->Ya s(strlit "node")node ->evaluate(YYu,s)=(None,t) ->Yzb s key len floor ->Yzb t key len floor.
Proof.
intros C Nn E Slice;destruct(Ybia _ _ _ C Nn E)as(_&Effect).
apply(YcGC s t _ _ key len floor E);[intro a;rewrite Effect;destruct(decide _);auto|exact Slice].
Qed.
End QaKW.
Module QPD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import QgE QU QOR Qf8 QLr QGo.
Import Parameters.
Import QqW QaKV.
Theorem YcGE {F}(s t:state 64 F)live node:code s=Yi ->Ya s(strlit "node")node ->evaluate(YYu,s)=(None,t) ->YcFg(memory s)live ->YcFg(memory t)live.
Proof.
intros C Nn Run Closed;eapply YcFk;[|exact Closed].
destruct(Ybia _ _ _ C Nn Run)as(_&Changes);intros a Low;rewrite Changes;destruct(decide _);auto.
Qed.
Theorem YcGF {F}(s t:state 64 F)live node seg len parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->Ya s Ybw parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->YcFg(memory s)live ->live node ->theWord(memory s node)=n2w 2 ->evaluate(YtY true,s)=(None,t) ->YcFg(memory t)live/\ exists child,Ya t(strlit "node")child/\YfI live child.
Proof.
intros C Sp Fp(Base&Order)Top Nn Seg Len Closed Live Tag Run.
destruct(Closed node Live)as(_&Ext&_);destruct(Ext Tag)as(Room&Child).
assert(Fields:Qf8.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YcFW true s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply YcFk;[|exact Closed]|exists(theWord(memory s(node+n2w 48)%w));split].
- intros a Low;left;apply Frame;lia.
- exact(YcGA s t node seg len parent sp fp C Sp Fp Order Top Nn Seg Len ltac:(lia)Run).
- exact Child.
Qed.
End QPD.
Module QwT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ.
Import lemmas.
Import QkH Qnj QnH QiN.
Import Parameters.
Import QO6 Qnj QcC QaW Qc9 QaJ QkH.
Definition YND:=While YeD YjH.
Definition YcGG:=match Yh guestFn__mpt_delete_node_body with Dec _ _ _(Dec _ _ _(Dec _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcGH(p:prog 64):=match p with Seq(Assign Local k _) (If _(Assign Local r _) (Dec name _ _ _))=>bool_decide(k=strlit "go") &&bool_decide(r=strlit "res") &&bool_decide(name=strlit "k")|_=>false end.
Definition YcGI(p:prog 64):=match p with While _ b=>YcGH b|_=>false end.
Definition YcGJ(p:prog 64):=match p with Seq a _=>YcGI a|_=>false end.
Example erase_loop_origins:YAU YcGI(Yjw YcGI)Ymt/\ YeM(Yjw YcGI)QG.entry_call=[YcGG;YND] /\ unique_route[declaration_tail;declaration_tail;declaration_tail]YcGJ(Yh guestFn__mpt_delete_node_body)YcGG.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcGK {F}(s:state 64 F):=exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<=w2n len.
Theorem YcGL {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YND s ->YcGK s.
Proof.
intros M Base Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Ygi _ _ _ D P QG.entry_call start s YND(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeW _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct(YcF7 start en M Base Entry)as(key&len&floor&K&L&Lv&_).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists key,len,(n2w 0);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact K|split;[exact L|split;[exact Lv|apply N.le_0_l]]].
- inversion Edge;subst.
assert(Run:evaluate(YjH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YE4 YjH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yay _ _ _ _ At)as Time.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(key&len&level&K&L&Lv&Bound).
assert(Row:reached QG.entry_call start YjH(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
destruct(YcFA start(proj1 M) (dec_clock before)s key len level Row ltac:(intros j H;contradiction)K L Lv Bound Run)as(j&J&Cap).
exists key,len,j;split;[unfold Ya;rewrite(Ybf(strlit "key")YjH eq_refl _ _ _ Run I);exact K|].
split;[unfold Ya;rewrite(Ybf(strlit "klen")YjH eq_refl _ _ _ Run I);exact L|exact(conj J Cap)].
Qed.
End QwT.
Module QPJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QaB QQ Qf8.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import QPh QPk Qnj Qar Qf8 QgE QaB QaO QwW.
Import ProtectedGlobal Qa2 Qkb.
Import alignment.
Definition YcGM {F}(s:state 64 F)fs:=exists hp fp sp res,YaI s hp fp sp/\YbA hp fp sp/\Ya s Ybw(YzZ fs) /\Ya s(strlit "res")res/\ deletion_stack(memory s)(w2n sp)fs/\YcDY(memory s)scratchStart fs.
Lemma YcGN {F}(s:state 64 F)fs:YcGM s fs ->YcDe s fs scratchStart.
Proof.
intros(hp&fp&sp&res&P&O&T&R&Chain&Layout);exists hp,fp,sp,(w2n sp),res.
split;[exact P|split;[exact O|]];destruct O as(_&_&Lo&Ord&_);auto 8.
Qed.
Lemma YcGO {F}(s:state 64 F):YZ s ->YcGM(delete_start s)[].
Proof.
intros(hp&fp&sp&P&O);exists hp,fp,sp,(n2w 0);split;[exact P|split;[exact O|]].
split;[reflexivity|split;[reflexivity|split;[exact Logic.I|constructor]]].
Qed.
Lemma YcGP {F} ext(s t:state 64 F)sp q:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) ->evaluate(YtY ext,s)=(None,t) ->aligned 3 q.
Proof.
intros C Sp Final Run;destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,Yz4 in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yzk(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&Fr&Above&Room& -> &Mem&G).
lazymatch type of Fill with evaluate(?b,?entry)=_=>pose proof(YbN _ _(YbK(strlit "scratch_ptr")0)b ltac:(destruct ext;reflexivity)entry u None(eq_trans Cz C)Fill)as Same end.
change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite Same in Final;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite G,FLOOKUP_UPDATE in Final;injection Final as<-.
unfold YqL;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
Qed.
Lemma YcGQ {F} ext(s t:state 64 F)fs:mapped s ->YcGM s fs ->YcDW s ext scratchStart ->evaluate(YtY ext,s)=(None,t) ->exists q,YcGM t(q::fs).
Proof.
intros M(hp&fp&sp&res&P&O&Top&Res&Chain&Layout)Input Run.
assert(A:YZ s)by(exists hp,fp,sp;auto).
destruct P as(Hp&Fp&Sp);pose proof O as(_&_&Lower&Order&_).
assert(Positive:0<w2n fp)by(change(2952790016<=w2n fp)in Lower;lia).
destruct(YcDa ext s t sp fp fs scratchStart(proj1 M)Sp Fp ltac:(lia)Top Chain Layout Input Run)as(q&T&G&B&Room&Ch&La).
assert(Al:aligned 3 q)by(eapply(YcGP ext s t sp q(proj1 M)Sp);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Run]).
assert(NewOrder:YbA hp fp q).
{ destruct O as(Lo&Hi&Floor&Le&Cap&Ah&Af&As);unfold YbA;repeat split;try assumption;lia. }
exists q,hp,fp,q,res;split;[unfold YaI;rewrite G,!FLOOKUP_UPDATE;auto|split;[exact NewOrder|split;[exact T|split;[|exact(conj Ch La)]]]].
unfold Ya;rewrite(Ybf(strlit "res")(YtY ext)ltac:(destruct ext;reflexivity)_ _ _ Run I);exact Res.
Qed.
End QPJ.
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
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qf8.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qaa.
Import Parameters.
Import QPh Qnj Qar QgE QaN QPJ QLf Qf8 QPC QPA QGo QLr QaI Qgb.
Lemma YcGR {F}(s t:state 64 F)fs:YcGM s fs ->globals t=globals s ->FLOOKUP(locals t)Ybw=FLOOKUP(locals s)Ybw ->FLOOKUP(locals t)(strlit "res")=FLOOKUP(locals s)(strlit "res") -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YcGM t fs.
Proof.
intros(hp&fp&sp&res&P&O&Top&Res&Ch&La)Gl T R High.
pose proof O as(_&_&Floor&Ord&_);exists hp,fp,sp,res;split;[unfold YaI;rewrite Gl;exact P|split;[exact O|]].
unfold Ya;rewrite T,R;split;[exact Top|split;[exact Res|split]].
- apply(Yb8z _ _ _ _ Ch);intros;apply High;lia.
- apply(YcDZ _ _ _ _ _ Ch La);intros;apply High;lia.
Qed.
Lemma YcGS {F}(s t:state 64 F)fs node:code s=Yi ->Ya s(strlit "node")node ->w2n node+32<=scratchStart ->YcGM s fs ->evaluate(YYu,s)=(None,t) ->YcGM t fs.
Proof.
intros C Nn Room Stack Run;destruct(YbiY s t node C Nn Run)as(Loc&_).
destruct(Ybia s t node C Nn Run)as(Gl&Effect).
apply(YcGR s t fs Stack Gl);try now rewrite Loc.
intros a High;rewrite Effect;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];subst a;rewrite Yo in High by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Lemma YcGT {F}(s t:state 64 F)fs addr rhs a w:YcGM s fs ->eval s addr=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n a<scratchStart ->evaluate(panLang.Store addr rhs,s)=(None,t) ->YcGM t fs.
Proof.
intros Stack A V Low Run;destruct(YbQ s t addr rhs a w A V Run)as(_&_&Other).
destruct(Ybm _ _ _ _ Run)as(L&G).
apply(YcGR s t fs Stack G);[rewrite L;reflexivity|rewrite L;reflexivity|intros x High;apply Other;intro Eq;subst;lia].
Qed.
Theorem YcGU {F}(s t:state 64 F)fs:mapped s ->YcGM s fs ->evaluate(Ybih,s)=(None,t) ->YcGM t fs.
Proof.
intros M(hp&fp&sp&res&P&O&T&R&Ch&La)E.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Result:exists w,Ya t(strlit "res")w)by(eapply YcDb;[rewrite(proj1 M);exact D|exact E]).
destruct Result as(w&W).
destruct(Yql _ _ _ _ _ E)as(args&pc&ls&sh&v&z&Args&Look&Run& ->).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(Ybhz entry z hp fp sp v M P O Run)as(next&Rise&P' &O' &High).
exists next,fp,sp,w;split;[exact P'|split;[exact O'|split;[|split;[exact W|split]]]].
- unfold Ya;cbn[set_var set_kvar set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- change(deletion_stack(memory z)(w2n sp)fs);apply(Yb8z _ _ _ _ Ch);intros;apply High;destruct O as(_&_&_&Ord&_);lia.
- change(YcDY(memory z)scratchStart fs);apply(YcDZ _ _ _ _ _ Ch La);intros;apply High;destruct O as(_&_&_&Ord&_);lia.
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
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qv9 QaB Qkd QQ.
Import lemmas.
Import Qse Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QgE QaB QaO QPJ Qgb QaKX Qse Qkd Qv9 QJ QaZ QaR QdL.
Definition YcGV {F} root(start:state 64 F)keys p:=forall s t fs,reached root start p s ->mapped s ->word_locals keys s ->YcGM s fs ->evaluate(p,s)=(None,t) ->exists gs,YcGM t gs.
Lemma YcGW {F}(s:state 64 F)fs k v:k<>Ybw ->k<>strlit "res" ->YcGM s fs ->YcGM(set_var k v s)fs.
Proof.
intros A B Stack;apply(YcGR s _ fs Stack);try reflexivity;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YcGX {F}(s t:state 64 F)fs k:k<>Ybw ->k<>strlit "res" ->YcGM t fs ->YcGM(YcU s t k)fs.
Proof.
intros A B Stack;apply(YcGR t _ fs Stack);try reflexivity;unfold YcU;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma YcGY {F} root(start:state 64 F)keys a b:forallb(fun k=>QaO.framed k a)keys=true ->YcGV root start keys a ->YcGV root start keys b ->YcGV root start keys(Seq a b).
Proof.
intros Fr A B s t fs At M W Stack Run;destruct(Ya2 _ _ _ _ Run)as(u&First&Next).
destruct(A s u fs(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))M W Stack First)as(gs&St).
eapply(B u t gs);[eapply reached_child;[exact At|apply seq_right_run,First]|exact(YI _ _ _ _ First M)| |exact St|exact Next].
intros k In;destruct(W k In)as(w&H);exists w;unfold Ya;rewrite(Ybf _ _(proj1(List.forallb_forall _ _)Fr k In)_ _ _ First I);exact H.
Qed.
Lemma YcGZ {F} root(start:state 64 F)keys g a b:YcGV root start keys a ->YcGV root start keys b ->YcGV root start keys(If g a b).
Proof.
intros A B s t fs At M W St E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as R;destruct(negb _);[exact(A _ _ _ R M W St E)|exact(B _ _ _ R M W St E)].
Qed.
Lemma layout_decl {F} root(start:state 64 F)keys k sh e q:k<>Ybw ->k<>strlit "res" -> (forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YcGV root start(k::keys)q ->YcGV root start keys(Dec k sh e q).
Proof.
intros Ne Nr Word Tail s t fs At M Keys St E;destruct(YvR _ _ _ _ _ _ _ _ At E)as(v&z&Read&R&Run& ->).
destruct(Word s v Read)as(w& ->);destruct(Tail _ _ fs R M(YbDD _ _ _ _ Keys)(YcGW _ fs _ _ Ne Nr St)Run)as(gs&Next).
exists gs;now apply YcGX.
Qed.
Lemma YcGa {F} root(start:state 64 F)keys k f args q:k<>Ybw ->k<>strlit "res" ->YaEx f=true ->YcGV root start(k::keys)q ->YcGV root start keys(DecCall k One f args q).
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
destruct(YfD _ S)as[w ->].
rewrite(proj1 M)in L;pose proof(YPG f Allowed vs pc ls rt L(set_locals ls(dec_clock s))z _(proj1 M)Run)as Obs.
set(saved:=set_locals(locals s)z).
assert(Chain:YcGM saved fs)by(apply(YcGR s saved fs Stack);[exact(f_equal snd Obs)|reflexivity|reflexivity|intros;exact(f_equal(fun m=>fst m a)Obs)]).
destruct(Tail _ _ fs Cont(YI _ _ _ _ Run M) (YbDD _ _ _ _ W) (YcGW saved fs _ _ Ne Nr Chain)Body)as(gs&Next).
exists gs;now apply YcGX.
Qed.
End QaKY.
Module QQb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO Qv9 Qf8 QNR.
Import lemmas.
Import QkH Qse Qnj.
Import Parameters.
Import Qnj QkH QaP Qaa.
Import Parameters.
Import QgE QaO QwW QPJ Qf8 QGo Qgb QaKX Qse Qaj Qv9 QJ QaZ QaR QmP QdL Qdb QbB QaKY QkH Qnj QNR.
Definition YcGb {F} root(start:state 64 F):= (forall ext s,reached root start(YtY ext)s ->YcDW s ext scratchStart) /\ (forall s node,reached root start YYu s ->Ya s(strlit "node")node ->w2n node+32<=scratchStart) /\ (forall off s node,List.In off[160;168] ->reached root start(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)))s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart).
Lemma YcGc {F} root(start:state 64 F)keys p:Ymw YaEx p=true ->QaO.framed Ybw p=true ->QaO.framed(strlit "res")p=true ->YcGV root start keys p.
Proof.
intros Check T R s t fs At M W St E;pose proof(Ygp _(@YPG F)_ Check _ _ _(proj1 M)E)as Obs.
exists fs;apply(YcGR s t fs St);[exact(f_equal snd Obs)|exact(Ybf _ _ T _ _ _ E I)|exact(Ybf _ _ R _ _ _ E I)|intros a _;exact(f_equal(fun m=>fst m a)Obs)].
Qed.
Lemma YcGd {F} root(start:state 64 F)keys e: (forall(s:state 64 F)v,word_locals keys s ->eval s e=Some v ->exists w,v=ValWord w) ->YcGV root start keys(Assign Local(strlit "res")e).
Proof.
intros Word s t fs At M W(hp&fp&sp&res&P&O&Top&R&Ch&La)E.
destruct(YcZ _ _ _ _ E)as(v&Read& ->);destruct(Word s v W Read)as(w& ->).
exists fs,hp,fp,sp,w;split;[exact P|split;[exact O|split;[|split;[|exact(conj Ch La)]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Top|reflexivity].
Qed.
Lemma YcGe {F} root(start:state 64 F)keys off:List.In off[160;168] ->List.In(strlit "node")keys ->YcGb root start ->YcGV root start keys(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0))).
Proof.
intros Field Key(_&_&Bounds)s t fs At M W St E;destruct(W _ Key)as(node&Nn).
pose proof(Bounds off s node Field At Nn)as Room;exists fs.
apply(YcGT s t fs _(Const(n2w 0)) (node+n2w off)%w(n2w 0)St(Ybg _ _ _ _ Nn)eq_refl);[|exact E].
destruct Field as[<-|[<-|[]]];rewrite Yo by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Theorem YcGf {F}root(start:state 64 F):YcGb root start ->YcGV root start[strlit "node"]YjH.
Proof.
intros Bound;unfold YjH,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[lazymatch goal with|-YcGV _ _ _(DecCall _ _(strlit "scratch_alloc")_ _)=>intros s t fs At M W St E;first[destruct(YcGQ true s t fs M St(proj1 Bound true s At)E)as(q&New)|destruct(YcGQ false s t fs M St(proj1 Bound false s At)E)as(q&New)];exists(q::fs);exact New end|lazymatch goal with|-YcGV _ _ _(panLang.Call _(strlit "node_invalidate")_)=>intros s t fs At M W St E;destruct(W(strlit "node")ltac:(cbn;tauto))as(node&Nn);exists fs;apply(YcGS s t fs node(proj1 M)Nn(proj1(proj2 Bound)s node At Nn)St E)end|lazymatch goal with|-YcGV _ _ _(panLang.Call _(strlit "_collapse_branch")_)=>intros s t fs At M W St E;exists fs;exact(YcGU s t fs M St E)end|apply(YcGe _ _ _ 160);[cbn;tauto|cbn;tauto|exact Bound] |apply(YcGe _ _ _ 168);[cbn;tauto|cbn;tauto|exact Bound] |apply YcGc;[vm_compute;reflexivity|reflexivity|reflexivity] |apply YcGd;intros s v W Read;first[injection Read as<-;eexists;reflexivity|destruct(W(strlit "node")ltac:(cbn;tauto))as(w&Word);change(FLOOKUP(locals s)(strlit "node")=Some v)in Read;rewrite Word in Read;injection Read as<-;eexists;reflexivity] |apply YcGY;[reflexivity| |] |apply YcGZ|apply layout_decl;[discriminate|discriminate|intros;first[eapply Yg4;eassumption|eapply Ybii;eassumption]|] |apply YcGa;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
End QQb.
Module QaKZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QG QkC QiP QBV Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci QKT QcE Qb7.
Example delete_body_excludes_writers:forallb(YaF YcEs YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_body_excludes_initializers:forallb(YaF YcEs YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcGg {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YB QG.entry_call s lower ->YA QG.entry_call s lower ->YcEs p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
apply(Yli YcEs s u p lower delete_body_excludes_writers delete_body_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YcGh {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->YZ s.
Proof.
intros M B Sites At;destruct(Yf6 _ M B(Yf7 _(proj1 M)Sites))as(Standalone&Pairs).
eapply(YcGg start s(Yh guestFn__mpt_delete_node_body)0 M B Standalone Pairs eq_refl At);apply N.le_0_l.
Qed.
End QaKZ.
Module QIx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QNR.
Import lemmas.
Import QkH QdO Qnj QiN.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import QPJ Qgb QNR QJ QaR QdL QdO QQb QH9 QkH QbL Qnj QaKZ Qb7.
Theorem YcGi {F}root(start:state 64 F)g s t:YcGb root start ->reached root start(While g YjH)s ->mapped s -> (exists fs,YcGM s fs) ->evaluate(While g YjH,s)=(None,t) ->exists fs,YcGM t fs.
Proof.
intros Bound;revert t;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At M Chain E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On;[|injection E as<-;exact Chain].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start YjH(dec_clock s))by(exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))).
destruct(evaluate(YjH,dec_clock s))as[[v|]u]eqn:Run.
- pose proof(YfF YjH eq_refl _ _ _ Run)as Ord;destruct v;try contradiction;discriminate E.
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
destruct(Ybij _ _ Run)as(node&Nn);destruct Chain as(fs&Stack).
assert(Next:exists gs,YcGM u gs).
{ eapply(YcGf root start Bound _ _ fs Visit M);[intros k[<-|[]];exists node;exact Nn|exact Stack|exact Run]. }
exact(IH(clock u)L u eq_refl t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl))) (YI _ _ _ _ Run M)Next E).
Qed.
Definition YcGj {F}(start:state 64 F):=forall s,reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->YcGb(While YeD YjH)(delete_start s).
Theorem YcGk {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->YcGj start ->YcDg QG.entry_call start.
Proof.
intros M B P Sites s mid At Ms Run Active.
pose proof(YcGh start s M B P At)as A.
destruct(YcGi _ _ YeD(delete_start s)mid(Sites _ At)(reached_root _ _)Ms(ex_intro _[] (YcGO s A))Run)as(fs&St).
exists fs;apply YcGN,St.
Qed.
End QIx.
Module QQr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QkH Qtj Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj QGo Qgb QkH QaX Qtj QrZ QbB.
Import asm.
Definition kind_guard:=Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 0)):exp 64.
Definition YcGl:=If kind_guard(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip.
Lemma YcGm {F}(s t:state 64 F)tag:code s=Yi ->Ya s(strlit "k")tag ->evaluate(YcGl,s)=(None,t) ->tag<>n2w 0/\t=s.
Proof.
intros C K Run;assert(Q:eval s kind_guard=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(unfold kind_guard;cbn[eval];rewrite K;reflexivity).
unfold YcGl in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Q in Run.
destruct(bool_decide(tag=n2w 0))eqn:B;cbn[bool_decide negb]in Run.
- exfalso;exact(Y8o _ _ _ _ C Run I).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;split;[intro E;subst;discriminate B|reflexivity].
Qed.
Definition Ybp4:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second].
Definition Y8b:=match YjH with Seq _(If _ _(Dec _ _ _(Seq _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition YcGn(p:prog 64):=match p with If(Cmp asm.Equal(Var Local k)(panLang.Const _))(Seq(Assign Local r(Var Local n))_) (If _ _ _) =>bool_decide(k=strlit "k") &&bool_decide(r=strlit "res") &&bool_decide(n=strlit "node")|_=>false end.
Example Ybp6:unique_route Ybp4 YcGn YjH Y8b.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcGo {F}a b(s t:state 64 F):a<>b ->child_run(Seq a b)s b t ->evaluate(a,s)=(None,t).
Proof. intros Ne Edge;inversion Edge;subst;congruence||assumption. Qed.
Lemma YcGp {F}g a b(s t:state 64 F):a<>b ->child_run(If g a b)s b t ->t=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros Ne Edge;inversion Edge;subst;split;[reflexivity|].
match goal with E:(if negb(bool_decide(?w=n2w 0))then _ else _)=_|- _=>destruct(bool_decide(w=n2w 0))eqn:B in E;[apply bool_decide_spec in B;subst;assumption|cbn in E;contradiction]end.
Qed.
Definition YcGq {F}(s:state 64 F)tag:=set_var(strlit "k")(ValWord tag)(set_var(strlit "go")(ValWord(n2w 0))s).
Theorem YcGr {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->follows_route Ybp4 YjH s Y8b t ->let tag:=theWord(memory s node)in node<>n2w 0/\tag<>n2w 0/\evaluate(YYu,YcGq s tag)=(None,t).
Proof.
intros C Nn Path tag;destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &E4&p5&u5& [= <-] &E5&_& <-).
apply YcGo in E1;[|discriminate];destruct(YcZ _ _ _ _ E1)as(v& [= <-] & ->).
apply YcGp in E2;[|discriminate];destruct E2 as(-> &Non).
assert(Ne:node<>n2w 0).
{ intro Z;subst node;cbn[eval]in Non.
change(FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 0))s))(strlit "node")=Some(ValWord(n2w 0)))in Nn;rewrite Nn in Non;discriminate. }
apply YcGo in E4;[|discriminate];apply YcGo in E5;[|discriminate].
inversion E3;subst.
set(before:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(N0:Ya before(strlit "node")node)by exact Nn.
assert(Cell:memory before(node+n2w 0)%w=Word tag).
{ rewrite(proj1 WORD_ADD_0);change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity. }
pose proof(Yxc before node 0 tag val N0 Cell H5)as ->.
change(evaluate(YcGl,YcGq s tag)=(None,u4))in E4.
destruct(YcGm(YcGq s tag)u4 tag C ltac:(reflexivity)E4)as(Nonzero& ->);auto.
Qed.
End QQr.
Module QQU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX QFF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP QqW.
Import Parameters.
Import QqW Qnj QGo QLr Qgb QQr QaKW QPD.
Lemma YcGs {F}(s:state 64 F)tag k w:k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya(YcGq s tag)k w.
Proof. intros A B W;unfold YcGq,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact W. Qed.
Theorem YcGt {F}(s t:state 64 F)live node key len floor:code s=Yi ->Ya s(strlit "node")node ->YfI live node ->YcFg(memory s)live ->Yzb s key len floor ->follows_route Ybp4 YjH s Y8b t ->let tag:=theWord(memory s node)in live node/\tag<>n2w 0/\Ya t(strlit "node")node/\Ya t(strlit "k")tag/\ theWord(memory t node)=tag/\YcFg(memory t)live/\Yzb t key len floor/\globals t=globals s/\ (forall k w,k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya t k w).
Proof.
intros C Nn Live Closed Slice Path tag;destruct(YcGr _ _ _ C Nn Path)as(Non&Good&Run).
set(pre:=YcGq s tag)in*.
assert(Node:Ya pre(strlit "node")node)by exact Nn.
destruct(YbiY pre t node C Node Run)as(Loc&_).
destruct(Ybia pre t node C Node Run)as(Gl&Changes).
assert(Same:memory t node=memory pre node).
{ rewrite Changes;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];rewrite<-(proj1 WORD_ADD_0 node)in Eq at 2;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
destruct Live as[Z|Live];[contradiction|];split;[exact Live|split;[exact Good|split;[unfold Ya;rewrite Loc;exact Node|split;[unfold Ya;rewrite Loc;reflexivity|]]]].
split;[rewrite Same;reflexivity|split;[exact(YcGE pre t live node C Node Run Closed)|split;[exact(YcGD pre t node key len floor C Node Run Slice)|split;[exact Gl|]]]].
intros k w A B W;unfold Ya;rewrite Loc;exact(YcGs s tag k w A B W).
Qed.
End QQU.
Module QQH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX QbH QbP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO QQ QwN QwP.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QwT.
Fixpoint branch_framed(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&branch_framed key rest b|declaration_tail::rest,Dec k _ _ b=>negb(bool_decide(key=k)) &&branch_framed key rest b|conditional_no::rest,If _ _ b=>branch_framed key rest b|_,_=>false end.
Lemma YcGu {F} ds p goal key(s t:state 64 F):branch_framed key ds p=true ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Safe Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
destruct d,p;try discriminate Safe;injection Child as<-;try(apply andb_true_iff in Safe as(Keep&Safe));rewrite(IH _ _ Safe Steps);inversion Edge;subst;try reflexivity.
+eapply(Ybf _ _ Keep);[eassumption|exact Logic.I].
+cbn[set_var set_locals locals];apply Y4M;exact Keep.
Qed.
Definition YcGv:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second;conditional_no;conditional_no;conditional_no].
Example reached_branch_path:YqB YcGH YND/\unique_route YcGv YcEP YjH YcEI.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcGw {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcEI s ->exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<w2n len.
Proof.
intros M B Site;destruct reached_branch_path as(Parent&Route).
destruct(YeW _ _ _ _ _ _ Route(proj1 M)Site)as(row&Seen&Path).
destruct(YkS _ _ _ _ _ Parent(proj1 M)Seen eq_refl)as(head&Loop&Edge).
destruct(YcGL start head M B Loop)as(key&len&lev&K&L&Lv&Cap).
assert(Same:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(K':Ya s(strlit "key")key)by(unfold Ya;rewrite(YcGu YcGv YjH YcEI(strlit "key")_ _ eq_refl Path),Same;exact K).
assert(L':Ya s(strlit "klen")len)by(unfold Ya;rewrite(YcGu YcGv YjH YcEI(strlit "klen")_ _ eq_refl Path),Same;exact L).
assert(V':Ya s(strlit "level")lev)by(unfold Ya;rewrite(YcGu YcGv YjH YcEI(strlit "level")_ _ eq_refl Path),Same;exact Lv).
exists key,len,lev;repeat split;try assumption;exact(YcER start s lev len(proj1 M)Site V' L' Cap).
Qed.
End QQH.
Module QQZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QFF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qf8 QwN.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP QqW.
Import Parameters.
Import QqW Qnj QwW Qf8 Qgb.
Import QQU QQr QQH QwN QwW QaX QAn QkH.
Definition YcGx {F}(s:state 64 F):=exists live node key len floor,Ya s(strlit "node")node/\YfI live node/\YcFg(memory s)live/\ Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Yzb s key len floor/\floor<=scratchStart.
Lemma YcGy {F}(s t:state 64 F)rest target:follows_route(Ybp4++rest)YjH s target t ->exists u,follows_route Ybp4 YjH s Y8b u/\follows_route rest Y8b u target t.
Proof.
intros(p&u& [= <-] &A&p2&u2& [= <-] &B&p3&u3& [= <-] &C&p4&u4& [= <-] &D&p5&u5& [= <-] &E&Tail).
exists u5;split;[|exact Tail];do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
Lemma YcGz {F}(s t:state 64 F)a b tag i:Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s b t ->a<>b ->tag<>n2w i/\t=s.
Proof.
intros K Edge Diff;destruct(YcGp _ _ _ _ _ Diff Edge)as(-> &Test);split;[|reflexivity].
intro Eq;subst tag;cbn[eval]in Test;rewrite K in Test;cbn[ValWord asm.word_cmp]in Test;rewrite bool_decide_eq_true_2 in Test by reflexivity;discriminate.
Qed.
Example branch_push_from_index:unique_route[declaration_tail] (fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end)YcEI(YtY false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcH0 {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall s,reached QG.entry_call start YjH s ->YcGx s) ->reached QG.entry_call start(YtY false)st ->YcDW st false scratchStart.
Proof.
intros M Start Inputs At;destruct(YeW _ _ _ _ _ _ branch_push_from_index(proj1 M)At)as(idx&Site&p&en& [= <-] &Decl&_& <-).
destruct(YeW _ _ _ _ _ _(proj2 reached_branch_path) (proj1 M)Site)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling).
destruct(YcGy row idx[conditional_no;conditional_no;conditional_no]YcEI Path)as(d&Prefix&Tail).
destruct(YcGt row d live node key len floor(YJ _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
destruct(YcGz _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcGz _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcGp in E3;[|discriminate];destruct E3 as(-> &_).
destruct(Tree node Member)as(_&_&Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room&_).
destruct(YcGw start d M Start Site)as(k&n&lv&Ks&Ls&Level&Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as<-;rewrite Len in Ls;injection Ls as<-.
inversion Decl;subst;eapply(YcEJ _ key lv(w2n len)node scratchStart);[exact Key|exact Level|exact Nd|exact(proj2 KeySlice)|exact Strict|exact Room|eassumption].
Qed.
End QQZ.
Module QRd.
Import QY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QcC QaW Qc9 QkH QaP.
Import Parameters.
Import QwT Qnj QGo Qgb.
Import QQr QQH QaX QAn QkH QQZ QcC Qav QaW QbL Qc9 QwT.
Definition YcH1(p:prog 64):=match p with panLang.Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "node_invalidate") &&bool_decide(k=strlit "node")|_=>false end.
Definition YcH2(p:prog 64):=match p with Seq a b=>YcH1 a&&YcGn b|_=>false end.
Definition YcH3(p:prog 64):=Yjw YcH1 p&&negb(YcH2 p).
Definition YcH4(f:funname):=List.existsb(fun n=>bool_decide(f=n))(List.map strlit["_collapse_branch";"alloc";"common_prefix_length";"memcpy";"memeq";"min";"mpt_fail";"nibbles_concat";"node_invalidate";"node_new_ext";"node_new_leaf";"scratch_alloc";"trap_with"]).
Example descent_callee_exclusion:forallb(YaF YcH3 YcH4)(functions guestAst)=true/\ excludes_site YcH3 YcH4 YND=true.
Proof. vm_compute;split;reflexivity. Qed.
Example invalidate_origins:YAU YcH1(Yjw YcH1)Ymt/\ YeM YcH2 QG.entry_call=[Seq YYu Y8b].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcH5:=[seq_second;conditional_no;declaration_tail;seq_second].
Example invalidate_parent_route:unique_route YcH5 YcH2 YjH(Seq YYu Y8b).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcH6 {F}(start head st:state 64 F)node:code start=Yi ->reached QG.entry_call start YND head -> (forall row,reached QG.entry_call start YjH row ->YcGx row) ->reached YND head YYu st ->Ya st(strlit "node")node ->w2n node+32<=scratchStart.
Proof.
intros C Loop Inputs Site Nn;pose proof(YJ _ _ C _ _ Loop)as Ch.
destruct invalidate_origins as((D&P) &Only).
destruct(Ygi _ _ _ D P YND head st YYu Ch eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(YaU _ _(proj1 descent_callee_exclusion)YND head p before Ch(proj2 descent_callee_exclusion)At)as No.
unfold YcH3 in No;rewrite Marked in No;destruct(YcH2 p)eqn:Which;[|discriminate No].
assert(Global:reached QG.entry_call start p before)by(eapply reached_trans;[exact Loop|exact At]).
pose proof(Yc3 _ _ _ _ _ C Global Which)as I;rewrite Only in I;destruct I as[<-|[]].
assert(Same:st=before)by(inversion Edge;subst;reflexivity);subst st.
destruct(YeW _ _ _ _ _ _ invalidate_parent_route C Global)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&n&key&len&floor&N&Cut&Tree&_).
unfold Ya in Nn;rewrite(YcGu YcH5 YjH _(strlit "node")_ _ eq_refl Path),N in Nn;injection Nn as<-.
destruct Cut as[->|In];[vm_compute;discriminate|exact(proj1(Tree n In))].
Qed.
End QRd.
Module QQ4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qf8 QNS.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj QwW Qf8 Qgb.
Import QQU QQr QwW QaX QAn QkH QQZ QNS.
Definition YcH7:=[conditional_no;conditional_yes;declaration_tail;declaration_tail;binding_tail;conditional_no].
Example ext_row_route:unique_route(Ybp4++YcH7)YcEN YjH(YtY true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcH8 {F}(s t:state 64 F)a b tag i:Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s a t ->a<>b ->tag=n2w i/\t=s.
Proof.
intros K Edge Ne;assert(Q:eval s(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))=Some(ValWord(if bool_decide(tag=n2w i)then n2w 1 else n2w 0)))by(cbn[eval];rewrite K;reflexivity).
inversion Edge;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |- _=>first[rewrite Q in H;injection H as<-|fail 1]end.
destruct(bool_decide(tag=n2w i))eqn:D;[apply bool_decide_spec in D;exact D|congruence|| (cbn in*;congruence)].
Qed.
Theorem YcH9 {F}(start st:state 64 F):mapped start -> (forall s,reached QG.entry_call start YjH s ->YcGx s) ->reached QG.entry_call start(YtY true)st ->YcDW st true scratchStart.
Proof.
intros M Inputs At;destruct(YeW _ _ _ _ _ _ ext_row_route(proj1 M)At)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling).
destruct(YcGy row st YcH7 _ Path)as(d&Prefix&Tail).
destruct(YcGt row d live node key len floor(YJ _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &D1&p4&u4& [= <-] &D2&p5&u5& [= <-] &Bind&p6&u6& [= <-] &Cond&_& <-).
destruct(YcGz _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_& ->).
destruct(YcH8 _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt& ->).
destruct(Tree node Member)as(_&Ext&_);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room&_).
assert(DispatchCode:code d=Yi).
{ unfold Ybp4 in Prefix;destruct Prefix as(b&v1&_&P1&b2&v2&_&P2&b3&v3&_&P3&b4&v4&_&P4&b5&v5&_&P5&_& <-).
exact(YfB _ _ _ _(YfB _ _ _ _(YfB _ _ _ _(YfB _ _ _ _(YfB _ _ _ _(YJ _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yi)by(exact(YfB _ _ _ _(YfB _ _ _ _ DispatchCode D1)D2)).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)as(b&ls&rt&val&z&_&_& ->).
apply YcGp in Cond;[|discriminate];destruct Cond as(-> &_).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfD v(eq_sym Sh))as(w& ->);clear Sh end.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd|split;[exact Room|]].
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QQ4.
Module QRe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj QLf Qgb.
Import QQU QQr QaX QAn QkH QQZ QaN.
Definition clear_cell off:=panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)).
Definition clear_tail:=Seq(clear_cell 160)(Seq(clear_cell 168)Ybih).
Definition clear_mark(off:N)(p:prog 64):=match p with panLang.Store(Op asm.Add[Var Local k;Const n])(Const z)=>bool_decide(k=strlit "node") &&bool_decide(n=n2w off) &&bool_decide(z=n2w 0)|_=>false end.
Definition YcHA(p:prog 64):=match p with Seq a(Seq b _) =>clear_mark 160 a&&clear_mark 168 b|_=>false end.
Definition YcHB:=[conditional_no;conditional_no;conditional_yes;conditional_no].
Example clear_pair_route:unique_route(Ybp4++YcHB)YcHA YjH clear_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example clear_sites:unique_route[seq_first](clear_mark 160)clear_tail(clear_cell 160) /\ unique_route[seq_second;seq_first](clear_mark 168)clear_tail(clear_cell 168).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcHC {F}g a b(s t:state 64 F)p:child_run(If g a b)s p t ->s=t.
Proof. inversion 1;reflexivity. Qed.
Lemma YcHD {F}(start s:state 64 F):code start=Yi -> (forall row,reached QG.entry_call start YjH row ->YcGx row) ->reached QG.entry_call start clear_tail s ->exists node,Ya s(strlit "node")node/\w2n node+176<=scratchStart.
Proof.
intros C Inputs Site;destruct(YeW _ _ _ _ _ _ clear_pair_route C Site)as(row&Seen&Path).
destruct(YcGy row s YcHB _ Path)as(d&Prefix&Tail).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Cap).
destruct(YcGt row d live node key len floor(YJ _ _ C _ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&_).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &E4&_& <-).
destruct(YcGz _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcGz _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcHC in E3,E4;subst u3 u4.
destruct(Tree node Member)as(_&_&Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room&_);exists node;auto.
Qed.
Theorem YcHE {F}(start s:state 64 F)off node:code start=Yi -> (forall row,reached QG.entry_call start YjH row ->YcGx row) ->List.In off[160;168] ->reached QG.entry_call start(clear_cell off)s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart.
Proof.
intros C Inputs[<-|[<-|[]]]Site Nn.
- destruct(YeW _ _ _ _ _ _(proj1 clear_sites)C Site)as(pre&At&p&u& [= <-] &Edge&_& <-).
destruct(YcHD start pre C Inputs At)as(n&N&Room);inversion Edge;subst;unfold Ya in Nn;rewrite N in Nn;now injection Nn as<-.
- destruct(YeW _ _ _ _ _ _(proj2 clear_sites)C Site)as(pre&At&p&u& [= <-] &E1&p2&u2& [= <-] &E2&_& <-).
apply YcGo in E1;[|discriminate];destruct(Ybm _ _ _ _ E1)as(Loc&_).
destruct(YcHD start pre C Inputs At)as(n&N&Room);inversion E2;subst;unfold Ya in Nn;rewrite Loc,N in Nn;now injection Nn as<-.
Qed.
End QRe.
Module QQh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qgb QJ QaZ QmP QdL QbB QkH Qnj QaR.
Lemma YcHF {F}(s t:state 64 F):Ya s(strlit "node")(n2w 0) ->evaluate(YjH,s)=(None,t) ->t=set_var(strlit "res")(ValWord(n2w 0))(set_var(strlit "go")(ValWord(n2w 0))s).
Proof.
intros Null Run;rewrite erase_reset_site in Run;destruct(Ya2 _ _ _ _ Run)as(mid&Reset&Tail).
destruct(YcZ _ _ _ _ Reset)as(v& [= <-] & ->).
unfold YaI2 in Tail;cbn[YjH outer_step first_loop Yh guestFn__mpt_delete_node_body body]in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail.
change(Ya(set_var(strlit "go")(ValWord(n2w 0))s)(strlit "node")(n2w 0))in Null.
rewrite Null in Tail.
change(evaluate(Assign Local(strlit "res")(Const(n2w 0)),set_var(strlit "go")(ValWord(n2w 0))s)=(None,t))in Tail.
destruct(YcZ _ _ _ _ Tail)as(v& [= <-] & ->);reflexivity.
Qed.
End QQh.
Module QRf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX QbP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QkH Qnj QnH QiN.
Import Parameters.
Import Qnj QcC QaW QaJ QkH Qt2 QQH QQZ QuF QwT.
Definition YcHG {F}(s:state 64 F):=exists w,eval s YeD=Some(ValWord w) /\w<>n2w 0.
Definition YcHH {F}(start:state 64 F):=forall s t,reached QG.entry_call start YjH s ->YcGx s ->evaluate(YjH,s)=(None,t) ->YcHG t ->YcGx t.
Theorem YcHI {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcG3 st) ->YcHH start ->reached QG.entry_call start YND s ->YcHG s ->YcGx s.
Proof.
intros M Base Trees Step Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->Active.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Ygi _ _ _ D P QG.entry_call start s YND(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeW _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct(YcG6 start en M Base Trees Entry)as(node&live&Nd&Closed&Valid).
destruct(YcF7 start en M Base Entry)as(key&len&floor&K&L&Lv&Slice&Cap).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists live,node,key,len,floor;split;[exact Nd|split;[exact Valid|split;[exact Closed|split;[exact K|split;[exact L|exact(conj Slice Cap)]]]]].
- inversion Edge;subst.
assert(Run:evaluate(YjH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YE4 YjH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yay _ _ _ _ At)as Time.
assert(Old:YcHG before)by(exists w;auto).
pose proof(IH(clock start-clock before)ltac:(lia)before At eq_refl Old)as Ready.
assert(Row:reached QG.entry_call start YjH(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
exact(Step _ _ Row Ready Run Active).
Qed.
Theorem YcHJ {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcG3 st) ->YcHH start ->reached QG.entry_call start YjH s ->YcGx s.
Proof.
intros M B Trees Step At;destruct(YkS _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head&Site&Edge).
inversion Edge;subst;apply(YcHI start head M B Trees Step Site);exists w;auto.
Qed.
End QRf.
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
Import QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ Qf8.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj Qf8 Qgb.
Import QaX QAn QkH QQZ QbL QRd QQ4 QRe QIx QY.
Theorem YcHK {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall s,reached QG.entry_call start YjH s ->YcGx s) ->YcGj start.
Proof.
intros M B Rows body At;destruct(Ybik _ _ body At)as(Visit&_).
split;[intros ext s Push;assert(G:reached QG.entry_call start(YtY ext)s)by(eapply reached_trans;[exact Visit|exact Push]);destruct ext;[exact(YcH9 start s M Rows G)|exact(YcH0 start s M B Rows G)]|split].
- intros s n Inv Node;exact(YcH6 start(delete_start body)s n(proj1 M)Visit Rows Inv Node).
- intros off s n Member Seen Node;apply(YcHE start s off n(proj1 M)Rows Member);[eapply reached_trans;[exact Visit|exact Seen]|exact Node].
Qed.
End QaKa.
Module QaKb.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX QFF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaO Qf8.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW QPD Qnj Qar QgE QaO QOR Qf8 Qgb.
Import QaX QAn QQZ QbL.
Definition YcHL {F}(ext:bool)(s:state 64 F)(node:word 64):Prop:=let tag:=theWord(memory s node)in if ext then(exists seg sl,Ya s(strlit "seg")seg/\Ya s(strlit "sl")sl) /\tag=n2w 2 else(exists idx,Ya s(strlit "idx")idx/\w2n idx<16) /\tag<>n2w 0/\tag<>n2w 1/\tag<>n2w 2.
Theorem YcHM {F} ext(s t:state 64 F)live node key len floor parent:code s=Yi ->YZ s ->Ya s Ybw parent ->Ya s(strlit "node")node ->live node ->YcFg(memory s)live ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Yzb s key len floor ->floor<=scratchStart ->YcHL ext s node ->evaluate(YtY ext,s)=(None,t) ->YcGx t.
Proof.
intros C(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Order&_)Top Nd Member Closed K L Slice Cap Select Run.
assert(Fields:Qf8.push_locals s ext).
{ split;[now exists node|destruct ext;cbn in Select|-*;[exact(proj1 Select)|destruct Select as((i&Ix&_) &_);now exists i]]. }
pose proof(YcFX ext s t fp sp parent key len floor C Sp Fp Order Top Fields Run ltac:(lia)Slice)as KeyFrame.
assert(Post:YcFg(memory t)live/\ exists child,Ya t(strlit "node")child/\YfI live child).
{ destruct ext.
- destruct Select as((seg&sl&Seg&Sl) &Tag).
exact(YcGF s t live node seg sl parent sp fp C Sp Fp(conj Low Order)Top Nd Seg Sl Closed Member Tag Run).
- destruct Select as((idx&Ix&Strict) &N0&N1&N2).
exact(YcFl s t live node idx parent sp fp C Sp Fp(conj Low Order)Top Nd Ix Strict Closed Member N0 N1 N2 Run). }
destruct Post as(Tree&child&Child&Valid);exists live,child,key,len,floor;repeat first[exact Child|exact Valid|exact Tree|exact KeyFrame|exact Cap|split].
- unfold Ya;rewrite(Ybf(strlit "key")(YtY ext)ltac:(destruct ext;reflexivity)s t None Run I);exact K.
- unfold Ya;rewrite(Ybf(strlit "klen")(YtY ext)ltac:(destruct ext;reflexivity)s t None Run I);exact L.
Qed.
End QaKb.
Module QaKc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX QbP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QcC QaW QaJ QkH QaP.
Import Parameters.
Import QwT Qnj QgE Qgb.
Import QQH QaX QAn QkH QcC QaW QbL QwT Qs0.
Theorem YcHN {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YND s ->YKo s Ybw=Some One.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Ygi _ _ _ D P QG.entry_call start s YND(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeW _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
unfold YKo;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some(shape_of val)=Some One);f_equal;symmetry;assumption.
- inversion Edge;subst.
assert(Run:evaluate(YjH,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YE4 YjH eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yay _ _ _ _ At)as Time.
rewrite(YbFw Ybw YjH eq_refl _ _ None Run I).
exact(IH(clock start-clock before)ltac:(lia)before At eq_refl).
Qed.
Theorem YcHO {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YjH s ->exists w,Ya s Ybw w.
Proof.
intros M At;destruct(YkS _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head&Site&Edge).
pose proof(YcHN start head M Site)as S;inversion Edge;subst;unfold YKo in S.
destruct(FLOOKUP(locals head)Ybw)as[v|]eqn:L;[|discriminate];injection S as Sh.
destruct(YfD v Sh)as[parent ->];exists parent;exact L.
Qed.
End QaKc.
Module QaKd.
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
Import QhQ QbL QaM QaX QaO QbH.
Fixpoint conditional_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&conditional_slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&conditional_slot_route key rest b|conditional_yes::rest,If _ a _=>conditional_slot_route key rest a|conditional_no::rest,If _ _ b=>conditional_slot_route key rest b|_,_=>false end.
Theorem YcHP {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->conditional_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfB _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;first[apply andb_true_iff in Frame as(Safe&Next)|rename Frame into Next];rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(Ybf _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4M;exact Safe.
+destruct(Yl0 _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4M;exact Safe.
Qed.
End QaKd.
Module QaKe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qf8 QNS.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj QgE Qf8 Qgb.
Import QQr QQH QaX QAn QkH QbL QQ4 QaKc QaKd QNS.
Definition YcHQ ext:=if ext:bool then Ybp4++YcH7 else YcGv++[declaration_tail].
Definition YcHR ext:=if ext:bool then YcEN else(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end).
Lemma YcHS ext:unique_route(YcHQ ext)(YcHR ext)YjH(YtY ext).
Proof. destruct ext;vm_compute;repeat split;reflexivity. Qed.
Theorem YcHT {F}(start s:state 64 F)ext:mapped start ->reached QG.entry_call start(YtY ext)s ->exists parent,Ya s Ybw parent.
Proof.
intros M At;destruct(YeW _ _ _ _ _ _(YcHS ext) (proj1 M)At)as(row&Seen&Path).
destruct(YcHO start row M Seen)as(parent&Word);exists parent;unfold Ya.
rewrite(YcHP _ _ _ _ Ybw _ _(YcHS ext)ltac:(destruct ext;reflexivity) (YJ _ _(proj1 M)_ _ Seen)Path);exact Word.
Qed.
End QaKe.
Module QaKf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QG QkC QiP QBV Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci QcE Qb7 Qf8.
Definition YcHU(p:prog 64):=match p with DecCall k _ f _ _=> (bool_decide(k=strlit "fr") ||bool_decide(k=strlit "fr2")) &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example delete_push_excludes_writers:forallb(YaF YcHU YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_push_excludes_initializers:forallb(YaF YcHU YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcHV {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YB QG.entry_call s lower ->YA QG.entry_call s lower ->YcHU p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
apply(Yli YcHU s u p lower delete_push_excludes_writers delete_push_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YcHW {F}(start s:state 64 F)ext:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start(YtY ext)s ->YZ s.
Proof.
intros M B Sites At;destruct(Yf6 _ M B(Yf7 _(proj1 M)Sites))as(Standalone&Pairs).
apply(YcHV start s(YtY ext)0 M B Standalone Pairs);[destruct ext;reflexivity|exact At|apply N.le_0_l].
Qed.
End QaKf.
Module QaKg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qf8.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj Qf8 Qgb.
Import QaX QAn QkH QbL QaKe.
Fixpoint lexical_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):= (if mark p then[[]]else[]) ++match p with|Seq a b=>List.map(cons seq_first)(lexical_paths mark a)++List.map(cons seq_second)(lexical_paths mark b) |If _ a b=>List.map(cons conditional_yes)(lexical_paths mark a)++List.map(cons conditional_no)(lexical_paths mark b) |Dec _ _ _ b=>List.map(cons declaration_tail)(lexical_paths mark b) |DecCall _ _ _ _ b=>List.map(cons binding_tail)(lexical_paths mark b) |_=>[]end.
Lemma YcHX {F} ds mark p(s:state 64 F)q t:mark q=true ->follows_route ds p s q t ->List.In ds(lexical_paths mark p).
Proof.
revert p s;induction ds as[|d ds IH];intros p s Mark Path.
- destruct Path as[->_];destruct q;cbn[lexical_paths];rewrite Mark;left;reflexivity.
- destruct Path as(b&u&Child&_&Next);specialize(IH b u Mark Next).
destruct d,p;try discriminate Child;injection Child as<-;cbn[lexical_paths];apply List.in_or_app;right;first[apply List.in_map;exact IH|apply List.in_or_app;first[left;apply List.in_map;exact IH|right;apply List.in_map;exact IH]].
Qed.
Theorem YcHY {F} ds ext(row st:state 64 F):follows_route ds YjH row(YtY ext)st ->ds=YcHQ ext.
Proof.
intro Path;pose proof(YcHX ds(YcHR ext)YjH row(YtY ext)st ltac:(destruct ext;reflexivity)Path)as In.
assert(Only:lexical_paths(YcHR ext)YjH=[YcHQ ext])by(destruct ext;vm_compute;reflexivity).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
End QaKg.
Module QaKh.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaO QaB Qf8.
Import lemmas.
Import QkH Qnj QiN.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj QaB QaO Qf8 Qgb.
Import QaX QAn QkH QQZ QbL QdL QmP QnL QRf.
Definition YcHZ {F} p(s:state 64 F):=forall ds ext st u,follows_route ds p s(YtY ext)st ->evaluate(YtY ext,st)=(None,u) ->YcGx u.
Definition YcHa {F}(t:state 64 F):=inactive(strlit "go")t \/YcGx t.
Definition YcHb {F} p:=forall(s t:state 64 F),inactive(strlit "go")s ->YcHZ p s ->evaluate(p,s)=(None,t) ->YcHa t.
Lemma YcHc {F} d p(s:state 64 F)b u:descend d p=Some b ->child_run p s b u ->YcHZ p s ->YcHZ b u.
Proof. intros H E P ds ext st last Path Run;apply(P(d::ds)ext st last);[exists b,u;auto|exact Run]. Qed.
Lemma YcHd {F} p:QaO.framed(strlit "go")p=true ->@YcHb F p.
Proof. intros H s t Z _ E;left;unfold inactive,Ya;rewrite(Ybf _ _ H _ _ _ E I);exact Z. Qed.
Lemma YcHe {F} ext:@YcHb F(YtY ext).
Proof. intros s t _ Post E;right;apply(Post[]ext s t);[split;reflexivity|exact E]. Qed.
Lemma exit_seq {F} a b:QaO.framed(strlit "go")a=true ->@YcHb F b ->@YcHb F(Seq a b).
Proof.
intros H Next s t Z Post E;destruct(Ya2 _ _ _ _ E)as(u&A&B).
apply(Next u t);[unfold inactive,Ya;rewrite(Ybf _ _ H _ _ _ A I);exact Z|eapply(YcHc seq_second(Seq a b)s b u);[reflexivity|apply seq_right_run,A|exact Post]|exact B].
Qed.
Lemma YcHf {F} g a b:@YcHb F a ->@YcHb F b ->@YcHb F(If g a b).
Proof.
intros A B s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(branch_run g a b s w G)as Edge;destruct(negb _).
- exact(A s t Z(YcHc conditional_yes(If g a b)s a s eq_refl Edge Post)E).
- exact(B s t Z(YcHc conditional_no(If g a b)s b s eq_refl Edge Post)E).
Qed.
Definition YcHg(k:mlstring):=k<>strlit "go" /\k<>strlit "node" /\k<>strlit "key" /\k<>strlit "klen".
Lemma YcHh {F} (s t:state 64 F)k:YcHg k ->YcHa t ->YcHa(YcU s t k).
Proof.
intros(G&Nn&K&L)[Z|(live&n&key&len&floor&N&Live&Tree&Key&Len&Slice&Cap)].
- left;apply Ycy;assumption.
- right;exists live,n,key,len,floor;split;[now apply Ycy|split;[exact Live|split;[exact Tree|split;[now apply Ycy|split;[now apply Ycy|exact(conj Slice Cap)]]]]].
Qed.
Lemma YcHi {F} k sh e q:YcHg k ->@YcHb F q ->@YcHb F(Dec k sh e q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate];destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-.
apply YcHh;[exact Bind|eapply Next;[| |exact R]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcHc declaration_tail(Dec k sh e q)s q _);[reflexivity|apply dec_run;eassumption|exact Post].
Qed.
Lemma YcHj {F} k sh f args q:YcHg k ->@YcHb F q ->@YcHb F(DecCall k sh f args q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
apply YcHh;[exact Bind|eapply Next;[| |exact Body]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcHc binding_tail(DecCall k sh f args q)s q _);[reflexivity|eapply continuation_run;eassumption|exact Post].
Qed.
Theorem YcHk {F}:@YcHb F YaI2.
Proof.
unfold YaI2,YjH,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[apply YcHd;reflexivity|exact(YcHe true)|exact(YcHe false)|apply exit_seq;[reflexivity|]|apply YcHf|apply YcHi;[repeat split;discriminate|]|apply YcHj;[repeat split;discriminate|]].
Qed.
Theorem YcHl {F}(s t:state 64 F):YcHZ YjH s ->evaluate(YjH,s)=(None,t) ->YcHG t ->YcGx t.
Proof.
intros Post E Active;rewrite erase_reset_site in E,Post;destruct(Ya2 _ _ _ _ E)as(u&Reset&Tail).
assert(Sub:YcHZ YaI2 u)by(eapply(YcHc seq_second(Seq(Assign Local(strlit "go") (Const(n2w 0)))YaI2)s YaI2 u);[reflexivity|apply seq_right_run,Reset|exact Post]).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate].
assert(Z:inactive(strlit "go")(set_var(strlit "go")(ValWord(n2w 0))s))by(unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcHk _ t Z Sub Tail)as[Stop|Done];[|exact Done].
destruct Active as(w&Test&NZ);unfold inactive,Ya in Stop;cbn[YeD YvE eval]in Test;rewrite Stop in Test;injection Test as<-;exfalso;apply NZ;reflexivity.
Qed.
End QaKh.
Module QaKi.
Import Qb7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qf8 QwN.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH QaP.
Import Parameters.
Import Qnj Qf8 Qgb.
Import QQU QQr QQH QwN QaX QAn QkH QQZ QbL QaKb QaKe QaKf.
Lemma YcHm {F} ds p(s:state 64 F)q t root start:reached root start p s ->follows_route ds p s q t ->reached root start q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R Path;[destruct Path as[<- <-];exact R|].
destruct Path as(b&u&_&Edge&Tail);eapply IH;[eapply reached_child;[exact R|exact Edge]|exact Tail].
Qed.
Theorem YcHn {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start YjH row ->YcGx row ->follows_route(YcHQ false)YjH row(YtY false)st ->evaluate(YtY false,st)=(None,t) ->YcGx t.
Proof.
intros M B Pairs Seen(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling)Path Run.
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcHT start st false M At)as(parent&Top).
pose proof(YcHW start st false M B Pairs At)as Arenas.
destruct(YcGy row st[conditional_no;conditional_no;conditional_no;declaration_tail]_ Path)as(d&Prefix&Tail).
destruct(YcGt row d live node key len floor(YJ _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &Decl&_& <-).
destruct(YcGz _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcGz _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcGp in E3 as Same;[|discriminate];destruct Same as(-> &_).
assert(Site:reached QG.entry_call start YcEI d).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply YcHm;[exact Seen|exact Prefix]|exact E1]|exact E2]|exact E3]. }
destruct(YcGw start d M B Site)as(k&n&lv&Ks&Ls&Level&Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as<-;rewrite Len in Ls;injection Ls as<-.
destruct(Tree node Member)as(_&_&Br);rewrite TagMem in Br;destruct(Br Nonzero NotLeaf NotExt)as(Room&_).
inversion Decl;subst.
match goal with H:eval _ _=Some ?v|- _=>destruct(YcEJ _ key lv(w2n len)node scratchStart v Key Level Nd(proj2 KeySlice)Strict Room H)as(_&_&_&idx&Ix&Small)end.
eapply(YcHM false _ t live node key len floor parent);[exact(YJ _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member|exact Tree| | |exact KeySlice|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- split;[exists idx;exact(conj Ix Small)|change(theWord(memory d node)<>n2w 0/\theWord(memory d node)<>n2w 1/\theWord(memory d node)<>n2w 2);rewrite TagMem;auto].
Qed.
End QaKi.
Module QaKj.
Import Qb7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH QFF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ Qf8 QNS.
Import lemmas.
Import QkH Qse Qnj.
Import Parameters.
Import Qnj QkH QaP QqW.
Import Parameters.
Import QqW Qnj Qf8 Qgb.
Import QQU QQr QaX QAn QkH QQZ QbL QQ4 QaKb QaKe QaKf QaKi Q66 QNS.
Theorem YcHo {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start YjH row ->YcGx row ->follows_route(YcHQ true)YjH row(YtY true)st ->evaluate(YtY true,st)=(None,t) ->YcGx t.
Proof.
intros M B Pairs Seen(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling)Path Run.
pose proof(YcHm _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcHT start st true M At)as(parent&Top).
pose proof(YcHW start st true M B Pairs At)as Arenas.
destruct(YcGy row st YcH7 _ Path)as(d&Prefix&Tail).
destruct(YcGt row d live node key len floor(YJ _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &D1&p4&u4& [= <-] &D2&p5&u5& [= <-] &Bind&p6&u6& [= <-] &Cond&_& <-).
destruct(YcGz _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_& ->).
destruct(YcH8 _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt& ->).
destruct(Tree node Member)as(_&Ext&_);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room&_).
assert(DispatchCode:code d=Yi).
{ unfold Ybp4 in Prefix;destruct Prefix as(b&v1&_&P1&b2&v2&_&P2&b3&v3&_&P3&b4&v4&_&P4&b5&v5&_&P5&_& <-).
exact(YfB _ _ _ _(YfB _ _ _ _(YfB _ _ _ _(YfB _ _ _ _(YfB _ _ _ _(YJ _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yi)by(exact(YfB _ _ _ _(YfB _ _ _ _ DispatchCode D1)D2)).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)as(b&ls&rt&val&z& (vs&Args&Look&Ticks) &Call& ->).
rewrite Cu in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs b ls rt Look(set_locals ls(dec_clock u4))z _ Cu Call)as Obs.
assert(Memory:memory z=memory u4)by(exact(f_equal fst Obs)).
assert(Slice4:Yzb u4 key len floor)by(inversion D1;subst;inversion D2;subst;exact KeySlice).
pose proof(YcFU(set_locals ls(dec_clock u4))z b _ key len floor(fun _=>False)Call Slice4 ltac:(intros a _;rewrite Memory;reflexivity)ltac:(intros a _ Bad;exact Bad))as SliceZ.
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key.
pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
apply YcGp in Cond;[|discriminate];destruct Cond as(-> &_).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfD v(eq_sym Sh))as(w& ->);clear Sh end.
eapply(YcHM true _ t live node key len floor parent);[exact(YJ _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member| | | |exact SliceZ|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd.
- change(YcFg(memory z)live);rewrite Memory;exact Tree.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Len.
- split;[do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity|change(theWord(memory z node)=n2w 2);rewrite Memory;exact(eq_trans TagMem IsExt)].
Qed.
End QaKj.
Module QaKk.
Import Qb7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QkH Qnj.
Import Parameters.
Import Qnj QkH Qt2 QaP.
Import Parameters.
Import QuF Qnj Qgb.
Import QaX QAn QkH QQZ QbL QuF Qt2 QRf QaKg QaKh QaKj QaKi.
Theorem YcHp {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->YcHH start.
Proof.
intros M Base Pairs row t Seen Inputs Run On;eapply(YcHl row t);[|exact Run|exact On].
intros ds ext st u Path Push;pose proof(YcHY ds ext row st Path)as ->.
destruct ext;[exact(YcHo start row st u M Base Pairs Seen Inputs Path Push)|exact(YcHn start row st u M Base Pairs Seen Inputs Path Push)].
Qed.
Theorem YcHq {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->(forall s,reached QG.entry_call start setter_body s ->YcG3 s) ->forall row,reached QG.entry_call start YjH row ->YcGx row.
Proof.
intros M B Pairs Trees row At;exact(YcHJ start row M B Trees(YcHp start M B Pairs)At).
Qed.
End QaKk.
Module QRy.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qpa Qc7 QaS Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qd1 Qan Qfj QEu.
Definition YcHr(p:prog 64):=match p with DecCall k _ f _ _=> (bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")|_=>false end.
Example trie_allocation_checks:List.forallb(YaF YcHr YHP)(functions guestAst)=true/\ List.forallb(YaF YcHr writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcHs {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcHr YHP a=true ->YcHr p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 trie_allocation_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcHt {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcHr p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaK(YgK out)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHs YgB _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(YcHs Ynl _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcHs YnR _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcHs mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcHs YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAd ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFK d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcHr(proj2 trie_allocation_checks)p u T5 Mark)as(Val&Span).
assert(Floor:YaK(w2n YG)(globals u)).
{ destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnQ YFi c(w2n YG) (proj1 Mc)_ YcHr(proj2 trie_allocation_checks)Marks Pure(YbxI entry a b c M0 Base Mem Sha Sponge)p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
exists out;split;[|split;[exact Val|]];cycle 1.
- destruct Span as(h&H&Low&HighBound);destruct Floor as(h2&H2&Low2&_);rewrite H in H2;injection H2 as<-.
exists h;split;[exact H|unfold YgK;lia].
- unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QRy.
Module QP9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QuI QqW.
Import Parameters.
Import QuF QqW Qnj Qgb.
Import QaX QAn QbL QuF QuI QEu.
Definition YcHu {F}(s:state 64 F)(handle:word 64):=exists hp root sec live out,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ w2n handle+16<=w2n hp/\YgK out<=w2n handle/\(forall n,live n ->YgK out<=w2n n) /\ holds(YcFo handle root sec)(memory s) /\YcFf(w2n hp)(memory s)live/\YfI live root.
Lemma YcHv {F}(s:state 64 F)handle:Ya s(strlit "m")handle ->YcHu s handle ->YcG3 s.
Proof. intros H(hp&root&sec&live&out&Ptr&Hash&Rest);exists hp,handle,root,sec,live,out;auto. Qed.
End QP9.
Module QaKl.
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
Import QT QN Qae Qad Qcr QaD.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa2 QaKS.
Theorem YcHw {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists dst last,FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\Yn t last/\ w2n hp<=w2n dst/\w2n dst+16<=w2n last<=w2n Yy.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcFC YcFD _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcFD hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaE YcFF _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ytr u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yab out(n2w 40))in*.
assert(Hb:Yn b after_hash)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaE YcFG _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ytr b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFE=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbN k _(YbK k 6)_ Q z t _ Cz End). }
exists after_hash,(Yab after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yn;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaKl.
Module QaKm.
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
Import QT QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qpa Qc7 Qch QaS QbI Qaq Qak ProtectedGlobal QaM QaA.
Import Qks QaKl.
Example mpt_index_checks:List.forallb(entry_ok(strlit "mpt_key_scratch")Ytq)(functions guestAst)=true/\ keeps_key(strlit "mpt_key_scratch")Ytq YF2=true/\ List.forallb(YaF YcFJ YcFI)(functions guestAst)=true/\ excludes_site YcFJ YcFI YF2=true/\ check_marks[]YF2=true/\Yg5 YF2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcHx {F}(s t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YD5,s)=(None,t) ->exists out,w2n hp<=w2n out/\forall observer,List.forallb(YaF observer writer_family)(functions guestAst)=true ->forall p u,reached YF2 t p u ->observer p=true ->FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\YaK(w2n out+16)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YcHw(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out&last&Out&Last&Lo&End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_index_checks as(Closed&Safe&Ex&Pure&Marks&Writes).
split;[rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(YnQ YF2 _(w2n out+16)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End QaKm.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qc7 QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG Qd1 QaKm.
Definition YcHy(p:prog 64):=match p with DecCall k _ f _ _=> ((bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")) ||(bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word"))|_=>false end.
Example index_workspace_checks:List.forallb(YaF YcHy YHP)(functions guestAst)=true/\ List.forallb(YaF YcHy writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcHz {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcHy YHP a=true ->YcHy p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcI0 {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcHy p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcJ start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaK(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcHz YgB _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(YcHz Ynl _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcHz YnR _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcHz mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcHz YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAd ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcHx d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcHy(proj2 index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcJ;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QaKn.
Module QaKo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QuI.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QRy QuI QEu QaKn Qbb.
Definition YcI1 {F}(s:state 64 F)h:=exists hp out dst,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ YgK out<=w2n h/\w2n dst+16<=w2n h/\holds(YcFo h(n2w 0)(n2w 0))(memory s).
Theorem YcI2 {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_new)s ->Ya s(strlit "root_node")(n2w 0) ->Ya s(strlit "secured")(n2w 0) ->evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->exists h,ret=ValWord h/\YcI1 t h.
Proof.
intros M B Site R S Run.
destruct(YcHt start s(Yh guestFn_mpt_new)M B eq_refl Site)as(out&_&Hash&hp&Ptr&Low&Hi).
destruct(YcI0 start s(Yh guestFn_mpt_new)M B eq_refl Site)as(dst&_&Key&hp2&Ptr2&IndexLow&_).
rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(YcFq s t hp _ _ ret(YJ _ _(proj1 M)_ _ Site)Ptr Hi R S Run)as((Ret&Room&_&G&_) &Handle).
exists hp;split;[exact Ret|exists(Yab hp(n2w 16)),out,dst;rewrite G,!FLOOKUP_UPDATE].
exact(conj eq_refl(conj Hash(conj Key(conj Room(conj Low(conj IndexLow Handle)))))).
Qed.
End QaKo.
Module QaKp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL.
Definition YcI3:=match Yh guestFn_build_mpt_indexed with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcI4:=match YcI3 with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcI5(p:prog 64):=match p with Dec i _ _(Seq(While _(DecCall k _ f _ _))_)=>bool_decide(i=strlit "i") &&bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Example installed_index_init:unique_route[binding_tail]YcI5 YcI3 YcI4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaKo.
Theorem YcI6 {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcI4 st ->exists handle,Ya st(strlit "m")handle/\YcI1 st handle.
Proof.
intros M B At;destruct(YeW _ _ _ _ _ _ installed_index_init(proj1 M)At)as(s&Site&p&u& [= <-] &Edge&_& <-).
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ installed_index_init C Edge)as(pc&ls&rt&v&z&Enter&Run& ->).
destruct Enter as(vs&Args&Look&Pos);cbn[OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
assert(Look0:=Look);unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Entry:reached QG.entry_call start(Yh guestFn_mpt_new)entry).
{ eapply reached_child;[exact Site|apply bound_run with(rt:=One);eexists;split;[reflexivity|exact(conj Look0 Pos)]]. }
assert(Root:Ya entry(strlit "root_node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sec:Ya entry(strlit "secured")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcI2 start entry z _ M B Entry Root Sec Run)as(handle& -> &Owned).
exists handle;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Owned].
Qed.
End QaKp.
Module QaKq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import QuF Qnj Qgb.
Import QaX QAn QbL QuF Qt2 QP9 Qa6Q.
Lemma YcI7 {F}(s:state 64 F)h k a b c d ls rt:code s=Yi ->Ya s k h ->YcHu s h ->QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->YcG3(set_locals ls(dec_clock s)).
Proof.
intros C H Own(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb25 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
apply(YcHv _ h);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Own].
Qed.
End QaKq.
Module QaKr.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QaKp Qw6.
Definition indexed_set_call:=match Yhm with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark Yhm indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ytk:=match YcI4 with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YcI8:=match indexed_set_call with panLang.Call _ _ args=>args|_=>[]end.
End QaKr.
Module QRT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QuI Qxg QqW Qxs Qaa QaS.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL Qxg QuI QEu QaS QP9 QfL QEs Qbb.
Definition YcI9 {F}(s:state 64 F)h:=exists hp out dst root sec live,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ YgK out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcFo h root sec)(memory s) /\YcFf(w2n hp)(memory s)live/\YfI live root.
Lemma YcIA {F}(s:state 64 F)h:YcI9 s h ->YcHu s h.
Proof.
intros(hp&out&dst&root&sec&live&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Tree&Valid).
exists hp,root,sec,live,out;split;[exact Ptr|split;[exact Hash|split;[exact Room|split;[exact Low|split;[intros n In;pose proof(NodeLow n In);lia|exact(conj Handle(conj Tree Valid))]]]]].
Qed.
Theorem YcIB {F}(s t:state 64 F)h dst w ret:code s=Yi ->YcI9 s h ->YaK(w2n dst+16)(globals s) ->FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(YZd,s)=(Some(panSem.Return ret),t) ->YcI9 t h.
Proof.
intros C(hp&out&d&root&sec&live&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Tree&Valid) (hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbEI s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
exists hp,out,dst,root,sec,live;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(YcFo h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yo by lia;lia]|split;[|exact Valid]].
eapply(holds_local(YcFs hp live));[|exact Tree].
intros a(_&n&In& [->|[->|(i&Idx& ->)]]);apply Outside;right;pose proof(NodeLow n In)as Above;destruct(Tree n In)as(Header&_);assert(Cap:w2n Yy+176<dimword 64)by(vm_compute;reflexivity); [lia|rewrite Yo by lia;lia|unfold Qxs.slot_address;rewrite Yo by lia;lia].
Qed.
End QRT.
Module QaKs.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QaP.
Import Parameters.
Import QuF Qnj Qgb.
Import QaX QAn QbL QuF Qt2 Qw6 QEs QaKr QRT QaKn QaKq QaKi.
Lemma YcIC {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhm row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->YcI9 row h ->follows_route[binding_tail;seq_first]Yhm row indexed_set_call st ->Ya st(strlit "m")h/\YcI9 st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YJ _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Yl0 _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcI0 start row Yhm M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZd,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcIB entry z h dst i val C Own Floor Key D W Run)].
Qed.
Theorem YcID {F}(start head row st:state 64 F)h ls rt:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ytk head ->Ya head(strlit "m")h ->YcI9 head h ->child_run Ytk head Yhm row ->follows_route[binding_tail;seq_first]Yhm row indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcI8 setter_body ls rt ->YcG3(set_locals ls(dec_clock st)).
Proof.
intros M B Seen H Forest Edge Path Enter.
pose proof(reached_child _ _ _ _ _ _ Seen Edge)as Row;pose proof(YcHm _ _ _ _ _ _ _ Row Path)as Site.
assert(W:exists i,Ya row(strlit "i")i).
{ inversion Edge;subst.
match goal with G:eval head _=Some(ValWord _) |- _=>cbn[eval]in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[i]| |]|]eqn:Ix;try discriminate G;exists i;exact Ix end. }
assert(L:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(Fo:YcI9 row h)by(inversion Edge;subst;exact Forest).
destruct W as(i&Ix);destruct(YcIC start row st h i M B Row ltac:(unfold Ya;rewrite L;exact H)Ix Fo Path)as(Hm&Ready).
eapply(YcI7 st h(strlit "m"));[exact(YJ _ _(proj1 M)_ _ Site)|exact Hm|exact(YcIA _ _ Ready)|exact Enter].
Qed.
End QaKs.
Module QaKt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB Qgb.
Import QaX QAn QbL.
Lemma YcIE {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcU s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End QaKt.
Module QaKu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbL QJ QaX QbP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QcC QaW Qc9 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QcC QaW QbL Qc9 QaKp QaKr.
Definition YcIF(p:prog 64):=match p with DecCall k _ f _(Seq a _)=>bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word") &&indexed_set_mark a|_=>false end.
Definition YcIG(p:prog 64):=match p with While _ row=>YcIF row|_=>false end.
Definition YcIH:=match YcI4 with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YcII(p:prog 64):=match p with Seq w _=>YcIG w|_=>false end.
Example indexed_loop_sites:YAU YcIG(Yjw YcIG)Ymt/\ YeM(Yjw YcIG)QG.entry_call=[YcIH;Ytk] /\ unique_route[declaration_tail]YcII YcI4 YcIH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example index_loop_parents:YqB YcIF Ytk.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaKu.
Module Q2n.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaW Qt2 QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QaW QbL Qt2 QP9 QaKr.
Definition YcIJ(p:prog 64):=match p with panLang.Call _ _[Var Local k;_;_;_;_]=>bool_decide(k=strlit "state_mpt") ||bool_decide(k=strlit "mpt")|_=>false end.
Example all_setter_call_classes:forallb(fun p=>indexed_set_mark p||YcIJ p)(YeM(YcEi(strlit "mpt_set"))QG.entry_call)=true/\ YeM indexed_set_mark QG.entry_call=[indexed_set_call].
Proof. vm_compute;split;reflexivity. Qed.
Definition YcIK {F}(start:state 64 F):=forall kind k a b c d s,k=strlit "state_mpt" \/k=strlit "mpt" ->reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->exists h,Ya s k h/\YcHu s h.
End Q2n.
Module QXf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QHO.
Import Parameters.
Import Qlv QaD.
Definition YcIL:=match YP4 with Dec _ _ _(Seq _ tail)=>tail|_=>Skip end.
Lemma YcIM {F}(s t:state 64 F)handle newroot ret:Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->evaluate(YcIL,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ret=ValWord(n2w 0) /\forall a,memory t a=if decide(a=handle)then Word newroot else memory s a.
Proof.
intros Hm Root E.
change(evaluate(Seq(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))_ s t ret eq_refl E)as(mid&Write&End).
destruct(header_store s mid(strlit "m")handle 0(Var Local(strlit "root"))newroot Hm Root Write)as(_&Globals&Cells).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[exact Globals|split;[reflexivity|intro a;change(memory mid a=if decide(a=handle)then Word newroot else memory s a);rewrite Cells,(proj1 WORD_ADD_0);reflexivity]].
Qed.
End QXf.
Module Q3k.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import QU.
Import Parameters.
Import Qax QaKG.
Lemma YcIN {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1).
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdX _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcDn entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
exact Kind.
Qed.
End Q3k.
Module Q3U.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP QAn.
Import lemmas.
Import asm.
Import alignment.
Import QU.
Import Parameters.
Import Q3G Qax.
Lemma YcIO {F}(s t:state 64 F)hp nib nlen child ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 2) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C Hp Nib Nlen Ch Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(YdX _ _(n2w 56)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "child")child).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&ChE);destruct(YcFd entry u hp nib nlen child ret Nd Ni Nl ChE Tail)as(Kind&Field).
exact(conj Kind Field).
Qed.
End Q3U.
Module QaKv.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qa2.
Example key_preserves_workspaces:call_global_check(strlit "mpt_key_scratch")(preserves_key(strlit "mpt_key_scratch")16)(Yh guestFn_mpt_nibble_key)=true/\ call_global_check(strlit "mpt_hash_scratch")(preserves_key(strlit "mpt_hash_scratch")16)(Yh guestFn_mpt_nibble_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaKv.
Module QY9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaB.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QHO.
Import Parameters.
Import Qnj QaB Qgb.
Import QaX QAn QbL.
Import QaM.
Definition YwZ:=match YP4 with Dec _ _ _(Seq arm _)=>arm|_=>panLang.Skip end.
Lemma YcIP {F} k sh f args q(s t:state 64 F)ret:evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(Some(panSem.Return ret),last) /\t=YcU s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End QY9.
Module QaKw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qgb QdL QY9.
Definition Ysw:=match YwZ with If _ _ p=>p|_=>panLang.Skip end.
End QaKw.
Module Qzz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QqW Qxs.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL QqZ.
Inductive trie_block_kind:=hashed_block|leaf_block|extension_block|branch_block.
Definition YcY kind:N:=match kind with hashed_block=>32|leaf_block=>64|extension_block=>56|branch_block=>176 end.
Definition YmN kind:word 64:=n2w(match kind with hashed_block=>0|leaf_block=>1|extension_block=>2|branch_block=>3 end).
Definition Yjr(limit:N)(live:word 64->Prop)(kind:word 64->trie_block_kind):= (forall n,live n ->w2n n+YcY(kind n)<=limit) /\ (forall a b,live a ->live b ->a<>b ->w2n a+YcY(kind a)<=w2n b \/w2n b+YcY(kind b)<=w2n a).
Definition Yf9(kinds:word 64->trie_block_kind)base newkind n:=if decide(n=base)then newkind else kinds n.
Lemma YcIQ live kinds base hi k:Yjr(w2n base)live kinds ->w2n base+YcY k<=hi ->Yjr hi(fun x=>live x \/x=base)(Yf9 kinds base k).
Proof.
intros(Fit&Sep)Room;assert(Old:forall n,live n ->Yf9 kinds base k n=kinds n).
{ intros n In;unfold Yf9;destruct(decide _)as[->|];[|reflexivity].
specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia. }
assert(New:Yf9 kinds base k base=k)by(unfold Yf9;destruct(decide _);congruence).
split.
- intros n[In| ->];[rewrite Old by exact In;specialize(Fit _ In);lia|now rewrite New].
- intros a b[A| ->] [B| ->]Ne;[rewrite !Old by assumption;exact(Sep a b A B Ne)|rewrite Old,New by assumption;left;exact(Fit a A)|rewrite New,Old by assumption;right;exact(Fit b B)|contradiction].
Qed.
Definition Y2V kinds live a:=exists n:word 64,live n/\(a=n \/match kinds n with|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=Qxs.slot_address n i|_=>False end).
Definition YDK(live:word 64->Prop) (kind:trie_block_kind) (m:Yxn)n:=match kind with|extension_block=>YfI live(theWord(m(n+n2w 48)%w)) |branch_block=>forall i,i<16 ->YfI live(YkX m n i)|_=>True end.
Definition Ylb(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=Y2V kinds live;holds:=fun m=>forall n,live n ->theWord(m n)=YmN(kinds n) /\YDK live(kinds n)m n|}.
intros m m' Same Graph n In;destruct(Graph n In)as(Tag&Edges);split;[rewrite Same;[exact Tag|exists n;tauto]|].
destruct(kinds n)eqn:Kind;cbn[YDK]in*;try exact I.
- rewrite Same;[exact Edges|exists n;split;[exact In|right;rewrite Kind;reflexivity]].
- intros i Lt;unfold YkX;rewrite Same;[exact(Edges i Lt)|exists n;split;[exact In|right;rewrite Kind;exists i;auto]].
Defined.
Lemma YcIR limit kinds live m:Yjr limit live kinds ->holds(Ylb kinds live)m ->YcFf limit m live.
Proof.
intros(Fit&_)Graph n In;destruct(Graph n In)as(Tag&Edges);specialize(Fit n In);rewrite Tag.
destruct(kinds n);cbn[YcY YDK]in*;split;[lia| |lia| |lia| |lia|];split;first[discriminate|intros;split;assumption|intros _ Bad;exfalso;apply Bad;reflexivity|intros Bad;exfalso;apply Bad;reflexivity|intros _ _ Bad;exfalso;apply Bad;reflexivity].
Qed.
End Qzz.
Module QaKx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qxs Qaa.
Import Parameters.
Import Qnj Qlv Qgb.
Import QaX QAn QbL Qzz Qlv QfL QaD.
Lemma YcIS k n(a:word 64):w2n n+YcY k<=dimword 64 -> (a=n \/match k with extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16/\a=Qxs.slot_address n i|_=>False end) ->w2n n<=w2n a/\w2n a+8<=w2n n+YcY k.
Proof.
intros Fit[->|Edge];[destruct k;cbn;lia|];destruct k;cbn[YcY]in*;try contradiction.
- subst a;rewrite Yo by lia;lia.
- destruct Edge as(i&Lt& ->);unfold Qxs.slot_address;rewrite Yo by lia;lia.
Qed.
Lemma YcIT limit kinds live n:limit<=dimword 64 ->Yjr limit live kinds ->live n ->kinds n=leaf_block ->YiA(cells(Ylb kinds live))(fun a=>a=(n+n2w 48)%w \/a=(n+n2w 56)%w).
Proof.
intros Lim(Fit&Sep)In K a(b&Is&Edge)W.
pose proof(Fit n In)as Ncap;rewrite K in Ncap;cbn[YcY]in Ncap.
destruct(decide(b=n))as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|[]];destruct W as[Eq|Eq];apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
- pose proof(YcIS(kinds b)b a ltac:(specialize(Fit b Is);lia)Edge)as Range.
destruct(Sep b n Is In Ne)as[Before|After];try rewrite K in After;cbn[YcY]in*;destruct W as[->| ->];rewrite Yo in Range by lia;lia.
Qed.
Definition YcIU:=Seq(panLang.Store(increment(strlit "node")(n2w 48))(Var Local(strlit "vptr"))) (Seq(panLang.Store(increment(strlit "node")(n2w 56))(Var Local(strlit "vlen")))(panLang.Return(Var Local(strlit "node")))).
Theorem YcIV {F}(s t:state 64 F)limit kinds live n ptr len ret:limit<=dimword 64 ->Yjr limit live kinds ->live n ->kinds n=leaf_block ->holds(Ylb kinds live)(memory s) ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YcIU,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\globals t=globals s/\holds(Ylb kinds live)(memory t).
Proof.
intros Lim Blocks In K Own N P L E;unfold YcIU in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q s t ret eq_refl E)as(u&W1&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q u t ret eq_refl Rest)as(v&W2&End)end.
destruct(header_store s u(strlit "node")n 48(Var Local(strlit "vptr"))ptr N P W1)as(Loc1&G1&S1).
assert(Nu:Ya u(strlit "node")n)by(unfold Ya;rewrite Loc1;exact N).
assert(Lu:Ya u(strlit "vlen")len)by(unfold Ya;rewrite Loc1;exact L).
destruct(header_store u v(strlit "node")n 56(Var Local(strlit "vlen"))len Nu Lu W2)as(Loc2&G2&S2).
assert(Nv:Ya v(strlit "node")n)by(unfold Ya;rewrite Loc2;exact Nu).
destruct(Yml v _(Var Local(strlit "node"))n ret Nv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
eapply(Y5F(Ylb kinds live)_(memory s)(memory v));[|exact(YcIT limit kinds live n Lim Blocks In K)|exact Own].
intros a No;rewrite S2,S1;repeat destruct(decide _);intuition congruence.
Qed.
End QaKx.
Module Q1E.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP QuI QqW.
Import Parameters.
Import QqW Qnj Qgb.
Import QaX QAn QbL QuI QEu Qbb QRT Qzz.
Definition YcIW {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ YgK out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcFo h root sec)(memory s) /\Yjr(w2n hp)live kinds/\holds(Ylb kinds live)(memory s) /\YfI live root.
Lemma YcIX {F}(s:state 64 F)h:YcIW s h ->YcI9 s h.
Proof.
intros(hp&out&dst&root&sec&live&kinds&Ptr&Hash&Key&Room&Low&Idx&Above&Handle&Blocks&Graph&Child).
exists hp,out,dst,root,sec,live;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj Handle(conj(YcIR _ _ _ _ Blocks Graph)Child))))))))).
Qed.
End Q1E.
Module QaKy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qan QaP Qgc.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL QEu Qzz QaKx.
Lemma YcIY hp kinds live out:Yjr(w2n hp)live kinds -> (forall n,live n ->YgK out<=w2n n) ->owned_below(Ylb kinds live)hp/\Yy6(Ylb kinds live)Yc1 Yc0 out.
Proof.
intros(Fit&_)Above.
assert(Range:forall a,cells(Ylb kinds live)a ->YgK out<=w2n a/\w2n a+8<=w2n hp).
{ intros a(n&In&Edge);specialize(Fit n In);specialize(Above n In).
destruct(YcIS(kinds n)n a ltac:(pose proof(w2n_lt hp);lia)Edge);lia. }
split;[intros a R;exact(proj2(Range a R))|apply YcFw;intros a R;exact(proj1(Range a R))].
Qed.
End QaKy.
