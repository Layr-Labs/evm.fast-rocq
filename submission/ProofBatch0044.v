From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0017 ProofBatch0018 ProofBatch0014 ProofBatch0019 ProofBatch0020 ProofBatch0041 ProofBatch0013 ProofBatch0022 ProofBatch0006 ProofBatch0024 ProofBatch0015 ProofBatch0028 ProofBatch0034 ProofBatch0023 ProofBatch0011 ProofBatch0030 ProofBatch0043 ProofBatch0039 ProofBatch0001 ProofBatch0005 ProofBatch0004 ProofBatch0037 ProofBatch0010 ProofBatch0036 ProofBatch0021 ProofBatch0026 ProofBatch0002 ProofBatch0008 ProofBatch0029 ProofBatch0012 ProofBatch0009 ProofBatch0027 ProofBatch0042 ProofBatch0025 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0035 ProofBatch0040 ProofBatch0038.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit Require words alignment byte.
From InitE.Baseline Require Submission.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require FunctionalExtensionality.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
Module QaK5.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT Qar QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr QDk QaP QRh.
Import words.
Import Qbv Qa2 Qbr Qea QdT QjK QGQ Qap.
Import alignment.
Import Parameters.
Definition YcCX fs(test:word 64->bool):=List.forallb(fun f:word 64*word 64=>List.forallb(fun off=>test(fst f+n2w off)%w)Yay0&&List.forallb(fun off=>test(snd f+n2w off)%w)Yaxz)fs.
Lemma YcCY fs test:YcCX fs test=true<->YYy fs(fun a=>test a=true).
Proof.
unfold YcCX,YYy,Yay2,Yay1;rewrite List.forallb_forall;split;intros H f In;specialize(H f In).
- apply Bool.andb_true_iff in H as[L R];split;intros off In';[exact(proj1(List.forallb_forall _ _)L off In')|exact(proj1(List.forallb_forall _ _)R off In')].
- apply Bool.andb_true_iff;destruct H as[L R];split;apply List.forallb_forall;assumption.
Qed.
Definition YcCZ(ev rec:word 64)tail:=let below:=w2n rec+104 in(scratchStart<=?w2n ev) && (w2n ev+280<=?scratchEnd) &&aligned 3 ev&&(below<=?w2n ev) &&YcCX tail(fun a=>((w2n a<?w2n ev)||(w2n ev+280<=?w2n a)) && (below<=?w2n a)).
Lemma YcCa ev rec tail:YcCZ ev rec tail=true<->Ykn ev rec tail.
Proof.
unfold YcCZ,Ykn,YH,Yaxv;rewrite !Bool.andb_true_iff,!N.leb_le,YcCY.
unfold YYy,Yay2,Yay1;setoid_rewrite Bool.andb_true_iff;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;tauto.
Qed.
Definition YcCb ev rec tail(base:word 64)cap:= (w2n base+32*cap<?dimword 64) &&YcCX((ev,rec)::tail)(fun a=> (w2n a<?w2n base)||(w2n base+32*cap<=?w2n a)).
Lemma YcCc ev rec tail base cap:YcCb ev rec tail base cap=true<->YbUc ev rec tail base cap.
Proof.
unfold YcCb,YbUc,Ymy;rewrite Bool.andb_true_iff,N.ltb_lt,YcCY;unfold YYy,Yay2,Yay1;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;reflexivity.
Qed.
Definition YcCd(m:QRh.YFK) (scratch:word 64)ev rec tail:=let base:=load_table m ev 8 in let sp:=load_table m ev 16 in let cap:=w2n(load_table m ev 232)in YcCb ev rec tail base cap&&(w2n sp<=?cap)&&(0<?cap)&&(cap<=?1024)&&(w2n scratch<=?w2n rec).
Lemma YcCe {F}(s:state 64 F)ev rec tail hp fp scratch:YaH s hp fp scratch ->YbD hp fp scratch ->YcCd(memory s)scratch ev rec tail=true ->YV5 s ev rec tail.
Proof.
intros(_&Fp&Sp) (_&_&_&Order&_)H;unfold YcCd in H;rewrite !Bool.andb_true_iff,!N.leb_le,N.ltb_lt,YcCc in H.
exists(load_table(memory s)ev 8),(load_table(memory s)ev 16),(load_table(memory s)ev 232).
destruct H as((((R&Bound) &Pos) &Cap) &Place);split;[exact R|split;[apply loaded_word|split;[apply loaded_word|split;[apply loaded_word|split;[exact Bound|split;[lia|]]]]]].
exists fp,scratch;auto.
Qed.
End QaK5.
Module QaK6.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QQ QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr Qao QU QDk QaP Qjj.
Import words.
Import QaK3 Qbg Qay Qao QaK4 Qlw QMo.
Definition YcCf n:=8+Yaa3(N.of_nat n).
Theorem YcCg {F}(s t:state 64 F)tab saved depth r k n:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->check_rollback_run n depth(memory s)tab saved=true ->evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_htab_truncate)s=Some k ->k<=YcCf n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride")One(Ye9 8)(Seq YKU(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t))in Run.
assert(A:forall v,eval s(Ye9 8)=Some v ->forall u o h,evaluate(Seq YKU(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride")v s)=(o,u) ->o<>Some TimeOut ->source_work YA(Seq YKU(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->h<=1+Yaa3(N.of_nat n)+(1+operand_steps(panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply YaIR;intros exit last j;apply(YcCN(set_var(strlit "stride")v s)last tab saved n depth exit j M); [apply Yat;[discriminate|exact T]|apply Yat;[discriminate|exact N]|exact Calc]. }
pose proof(Ypt _ _ _ _ s t r k _ A Run Done Work)as Bound.
change(k<=5+(1+Yaa3(N.of_nat n)+2))in Bound;unfold YcCf;lia.
Qed.
Theorem YcCh {F}(s t:state 64 F)tab saved fuel depth r k n:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->rollback_pass_bound fuel depth(memory s)tab saved=Some n ->evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->source_work YA(Yh guestFn_htab_truncate)s=Some k ->k<=YcCf n.
Proof. intros M T N Calc;apply(YcCg s t tab saved depth r k n M T N).
exact(YcCP _ _ _ _ _ _ _ Calc(Nat.le_refl _)). Qed.
End QaK6.
Module QBl.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy Qgm QeG QbJ Qa2.
Import Parameters.
Definition YcCi {F}(s:state 64 F)depth ev rec tail:=YcCQ s(strlit "ev")=Some ev/\YcCQ s(strlit "cur_cont")=Some rec/\ read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma YcCj {F}(s:state 64 F)ev rec tail:YaC s ev rec tail ->exists d,YcCi s d ev rec tail.
Proof.
intros(E&R&Chain);exists(length((ev,rec)::tail));unfold YcCi,YcCQ;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(YcCS _ _ _ _ Chain _(Nat.le_refl _)).
Qed.
Definition YcCk {F} depth(s:state 64 F)n:=match YBo depth s with Some m=>m<?n|None=>false end.
End QBl.
Module QaK7.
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
Import Qa7f Q6y.
Import alist.
Import Qa7o.
Local Opaque Yi.
Import QaM.
Fixpoint has_buffer(p:prog 64):bool:=YbH6 p||match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_buffer b|Seq a b|If _ a b=>has_buffer a||has_buffer b|_=>false end.
Fixpoint buffer_spine(p:prog 64):bool:=match p with|Dec _ _ _ b=>buffer_spine b|DecCall _ _ _ _ b=>(negb(YbH6 p) ||negb(has_buffer b)) &&buffer_spine b|Seq a b=>negb(has_buffer a) &&buffer_spine b|If _ a b=>negb(has_buffer a||has_buffer b) |While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_buffer b) |_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=let p:=fst(snd(snd d))in(negb(has_buffer p) ||bool_decide(fst d=strlit "_node_rlp_finish")) &&buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma all_spines f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) -> (negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) &&buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) &&buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YcCl {F} (u:state 64 F)p s:caller_path YbH6 YbFZ u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YcCm {F} (post:state 64 F->Prop)p s:=forall u,caller_path YbH6 YbFZ u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_buffer p=false ->YcCm post p s.
Proof. intros Missing u P;pose proof(YcCl u p s P);congruence. Qed.
Lemma YcCn p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn[has_buffer buffer_spine];try reflexivity;repeat match goal with|-context[match ?o with _=>_ end]=>destruct o as[o|] ||destruct o end;intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false|-context[?x]=>rewrite H end;cbn;auto.
Qed.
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
Import Qa7f QG.
Import alist.
Import Qa7o Qaf.
Local Opaque Yi.
Import QaM QaK7 QaJT.
Local Opaque Yi.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yh guestFn__node_rlp_finish)st ->YcCm post(Yh guestFn__node_rlp_finish)st.
Definition spine_fact p s:=buffer_spine p=true/\YcCm post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(YcCn p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_buffer p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite YcAt in D;injection D as _<- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yi ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YN _ _ C _ _ R)as Code;destruct H;cbn[buffer_spine]in Sp.
+split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+apply andb_true_iff in Sp as[_ S];split;[exact S|intros dest Path;apply(Post dest);eapply Yxi;[reflexivity|exact H|exact Path]].
+apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+apply off_spine,Bool.negb_true_iff,Sp.
+apply off_spine;cbn[has_buffer YbH6];apply Bool.negb_true_iff,Sp.
+apply off_spine,Bool.negb_true_iff,Sp.
+apply andb_true_iff in Sp as[Safe S];destruct(YbH6(DecCall key sh f args q))eqn:Marked.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
End Transfers.
End QaK8.
Module QaK9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QqX Q6y Qa7s Qa7o QaM.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path YbH6 YbFZ dest.
Lemma YcCo {F} (dest s:state 64 F):buffer_suffix dest Y8t s ->FLOOKUP(locals dest)YwJ=FLOOKUP(locals s)YwJ.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ YbFZ _|-_=>inversion H;subst end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence||discriminate.
Qed.
End QaK9.
Module QaKA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaM.
Definition YcCp {F}(s:state 64 F)(e:exp 64):option(word 64):=match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.
Lemma YcCq {F}(s:state 64 F)e w:eval s e=Some(ValWord w) ->YcCp s e=Some w.
Proof. intro E;unfold YcCp;rewrite E;reflexivity. Qed.
End QaKA.
Module QaKB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QqX QaM.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=match p with|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end|Seq first tail=>match evaluate(first,s)with(None,u)=>finish_prefix_payload tail u|_=>None end|DecCall _ _ _ _ _=>FLOOKUP(locals s)YwJ|_=>None end.
End QaKB.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ QgM.
Import Parameters.
Definition YcCr:=sourceBase-8.
Definition YcCs(address:N):=1+(heapEnd+39-N.max YcCr address)/40.
Definition YcCt:=Eval vm_compute in YcCs 0.
End QaKC.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ QgM Qnm QcV.
Import Parameters.
Import QoR QbM QaKC QaJR.
Definition YcCu:=4+(4+YnH YoJ YaDx)*YcCt.
Definition YcCv:=Eval vm_compute in(2+(2+(2+(1+(YcAl+(1+(YcCu+2))))))).
Local Opaque YnH.
End QaKD.
Module QaKE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qns QU QJ.
Open Scope N_scope.
Import Qf6 Qa6E QaN.
Import asm.
Local Opaque evaluate.
Import QaC QZH QaFs Qab QaP.
Import FunctionalExtensionality.
Definition YcCw {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->exists n,Ya s(strlit "node")n.
Lemma YcCx {F}:@YcCw F Yqt.
Proof.
intros s t E;let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma YcCy {F} k sh e p:k<>strlit "node" ->@YcCw F p ->@YcCw F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(Yd3 _ _ _ _ _ _ E)as(val&z&_&B&_).
destruct(P _ _ B)as(n&N);exists n;unfold Ya in*;cbn[set_var set_locals locals]in N;rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma YcCz {F}:@YcCw F Ydi.
Proof.
repeat(apply YcCy;[discriminate|]).
intros s t E;destruct(Ypv _ _ _ _ E)as(u&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(v&Choice&Tail).
destruct(YcCx u v Choice)as(n&N);exists n;unfold Ya in*.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(Ybg(strlit "node")p eq_refl s u None Reset I)in N end;exact N.
Qed.
End QaKE.
Module QaKF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qa6D Qns QaM QJ QU.
Open Scope N_scope.
Import QbC.
Definition YcD0 {F}(s:state 64 F):=Ya s(strlit "go")(n2w 0) \/Ya s(strlit "go")(n2w 1).
Definition YcD1(p:prog 64):bool:=match p with|Assign Local key(panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post YcD1[strlit "go"]Ydi=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcD2 {F}(s t:state 64 F):YcD0 s ->evaluate(Ydi,s)=(None,t) ->YcD0 t.
Proof.
intros Old Run;refine(Yb1C Ydi s[strlit "go"]YcD0 _ YcD1 _ Ydi insert_flag_writes s t(reached_root _ _)Run Old).
- intros a b S;unfold YcD0,Ya;rewrite(S _(or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold YcD1 in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];destruct(Yc5 _ _ _ _ E)as(v& [= <-] & ->);unfold YcD0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QaKF.
Module QaKG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qns QU QQ QJ.
Open Scope N_scope.
Import Qf6 Qa6E QgX.
Import asm.
Local Opaque evaluate.
Import QaFk QaC QoM QZH QaFp QaFs QaFq Qab QaP.
Import FunctionalExtensionality.
Import QhC.
Import Parameters.
Lemma YcD3 {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Yqt,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(Ynk _ _ _ _ Guard)in E;destruct(Yd3 _ _ _ _ _ _ E)as(val&fin&Read&_).
destruct(Ya7I false(increment(strlit "node")(n2w 0))s val(proj2 Map)Read)as(addr&A&R).
rewrite(Ybj _ _ _ _ N),(proj1 WORD_ADD_0)in A;injection A as<-;lia.
Qed.
Lemma YcD4 {F}(s t:state 64 F)node:mapped s ->Ya s(strlit "node")node ->evaluate(Ydi,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4(destruct(Yd3 _ _ _ _ _ _ Run)as(?x& ?u& ?Read&Tail&_);clear Run;rename Tail into Run).
destruct(Ypv _ _ _ _ Run)as(v&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(z&Choose&Last).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(YcD3 st z node);[exact Map| |exact Choose]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition YcD5:=heapEnd+24.
Lemma YcD6 {F}(s t:state 64 F)a:mapped s ->Ybv6 s ->evaluate(Ydi,s)=(None,t) ->~inactive(strlit "go")t ->memory t a<>memory s a ->w2n a<YcD5.
Proof.
intros Map Cur Run On Changed;destruct(YbvG s t(proj1 Map)Cur Run)as[Off|(_&node&slot&N&S&Foot)];[contradiction|].
pose proof(YcD4 s t node Map N Run)as Bound.
rewrite Foot in Changed;destruct(bool_decide(Ybv7 slot node a))eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]]_];unfold YcD5,word_add;rewrite w2n_n2w;change(heapEnd)with 33806089704 in*;change(dimword 64)with 18446744073709551616;change(w2n(n2w 8:word 64))with 8||change(w2n(n2w 16:word 64))with 16||change(w2n(n2w 24:word 64))with 24;rewrite N.mod_small by lia;lia.
Qed.
End QaKG.
Module QaKH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QoO QcQ QU QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QZH QaFp QaFs QaFt Qab QaP.
Import FunctionalExtensionality.
Definition YcD7(slot node:word 64):N:=if bool_decide(slot=n2w 0)then w2n node else if bool_decide(node=n2w 0)then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma YcD8 slot node:YcD7 slot node<3*dimword 64.
Proof. unfold YcD7;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma YcD9 m slot node slot' node': (slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) -> (slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->YcD7 slot node=YcD7 slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold YcD7;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0))eqn:S0;destruct(bool_decide(slot'=n2w 0))eqn:S1;destruct(bool_decide(node=n2w 0))eqn:N0;destruct(bool_decide(node'=n2w 0))eqn:N1;repeat match goal with H:bool_decide ?P=true|- _=>apply bool_decide_spec in H|H:bool_decide ?P=false|- _=>let N:=fresh in assert(N:~P)by(intro K;pose proof(proj2(bool_decide_spec P)K);congruence);clear H end;intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot')by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node)by auto;assert(B:m slot=panSem.Word node')by auto;congruence.
Qed.
Definition YcDA {F}(s:state 64 F)k:word 64:=n2w(YMh s k).
Lemma YL4 {F}(s:state 64 F)k w:Ya s(strlit k)w ->YcDA s k=w.
Proof. intro H;unfold YcDA,YMh;rewrite(YxL w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition YcDB {F}(s:state 64 F):=YcD7(YcDA s "slot")(YcDA s "node").
Definition YcDC:=map strlit["level";"result"].
Definition YcDD:=3*dimword 64.
Definition YcDE {F}(s:state 64 F):=YcDB s+YcDD*encode_slots YcDC s.
Definition YcDF:=YcDD*YbvS YcDC.
Lemma YcDG {F}(s:state 64 F):YcDE s<YcDF.
Proof.
unfold YcDE,YcDF,YcDD,YcDB;pose proof(YcD8(YcDA s "slot")(YcDA s "node")).
pose proof(YbvT YcDC s);change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YcDH {F}(s:state 64 F):Ybv6 s ->let p:=YcDA s "slot" in let n:=YcDA s "node" in p<>n2w 0 ->n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros[(p&n&P&N&H)|N];cbv zeta;rewrite(YL4 _ _ _ N).
- rewrite(YL4 _ _ _ P);auto.
- contradiction.
Qed.
Lemma YcDI {F}(s u:state 64 F):Ybv6 s ->Ybv6 u ->memory s=memory u ->YcDE s=YcDE u ->encode_slots(map strlit["node";"slot";"level";"result"])s=encode_slots(map strlit["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold YcDE in Eq.
pose proof(YcD8(YcDA s "slot")(YcDA s "node"))as L.
pose proof(YcD8(YcDA u "slot")(YcDA u "node"))as R.
fold(YcDB s)in L;fold(YcDB u)in R;unfold YcDD in Eq.
change(dimword 64)with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots YcDC s=encode_slots YcDC u)by lia.
assert(Label:YcDB s=YcDB u)by lia.
pose proof(YcDH s S)as Cs;pose proof(YcDH u U)as Cu;rewrite<-Mem in Cu.
destruct(YcD9 _ _ _ _ _ Cs Cu Label)as[Slot Node].
unfold YcDA in Slot,Node;apply(f_equal w2n)in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall(st:state 64 F)key,YMh st key<dimword 64).
{ intros st key;unfold YMh,YvP;destruct(FLOOKUP(locals st)(strlit key))as[[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(YMh s "node"+dimword 64*(YMh s "slot"+dimword 64*encode_slots YcDC s)=YMh u "node"+dimword 64*(YMh u "slot"+dimword 64*encode_slots YcDC u)).
rewrite Slot,Node,Reg;reflexivity.
Qed.
End QaKH.
Module QaKI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qns Qjb QcQ QU QbT QQ QJ Qao.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QoM QZH QaFp QaFs QaFr QaFu QaFt QaFw QaFz Qab QcV Qnm Qay QaP.
Import FunctionalExtensionality.
Import QaG0 QaKF QaKG QaKH.
Definition YcDJ:=map strlit["node";"slot";"level";"result"].
Lemma YcDK {F}(s:state 64 F)xs ys:encode_slots(xs++ys)s=encode_slots xs s+YbvS xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn[List.app encode_slots];rewrite IH.
unfold YbvS;cbn[List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition YZo {F}(entry s:state 64 F):=Ybw5 entry s/\Ya s(strlit "go")(n2w 1).
Lemma YcDL {F}(entry s u:state 64 F):YZo entry s ->YZo entry u ->encode_slots YcDJ s=encode_slots YcDJ u ->Ybw6 s=Ybw6 u ->set_clock(clock s)u=s.
Proof.
intros[S Go] [U Go']Index Env;apply(Ybw7 entry s u S U);[|exact Env].
change(encode_slots(YcDJ++[strlit "go"])s=encode_slots(YcDJ++[strlit "go"])u).
rewrite !YcDK,Index;cbn[encode_slots];rewrite(YxL w2n _ _ _ Go),(YxL w2n _ _ _ Go');reflexivity.
Qed.
Definition YcDM:=1+(1+YcD5)*YcDF.
Definition YcDN:=4+(4+YnH Ydi YaDv)*YcDM.
Local Opaque YcD5 occupied_prefix YbvN YbvS encode_slots Ydi YnH.
Theorem YcDO {F} (s:state 64 F):mapped s ->Ybv6 s ->YbvR Y9A s ->Ya s(strlit "go")(n2w 1) ->QbT.Ybq s(While Yd1 Ydi)YcDN.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:YZo s s)by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(Ybw4 YA Yd1 Ydi(YZo s) (fun st=>occupied_prefix(N.to_nat YcD5)(memory st))YcDE Ybw6 YcDF(YnH Ydi YaDv)Yb13(fun st H=>proj1(proj1 H)) (fun st _=>YcDG st) (fun a b Sa Sb Lab Env=>YcDL s a b Sa Sb(YcDI a b(proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env)Lab)Env))as Bound.
assert(Step:forall st res u,YZo s st ->0<clock st ->evaluate(Ydi,dec_clock st)=(res,u) ->Ykh res=true -> (YZo s u/\occupied_prefix(N.to_nat YcD5)(memory u)<=occupied_prefix(N.to_nat YcD5)(memory st) /\ (occupied_prefix(N.to_nat YcD5)(memory u)=occupied_prefix(N.to_nat YcD5)(memory st) ->Ybw6 u=Ybw6 st)) \/Yam Yd1 u=false).
{ intros st res u[(Map&Link&Slots&Frame)Flag]_ E Repeats.
destruct res as[o|];[destruct o;try discriminate Repeats;exfalso;exact(YbwA _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u))as[Off|Live].
- right;unfold Yam;cbn[Yd1 Yvt eval];unfold inactive,Ya in Off;rewrite Off;reflexivity.
- left;destruct(YbvQ st u(proj1 Map)Link E Live)as[Next Clear].
split.
+split;[|destruct(YcD2(dec_clock st)u(or_intror Flag)E)as[Z|One];[contradiction|exact One]].
split;[exact(YI _ _ _ _ E Map)|split;[exact Next|split;[exact(YbvV Y9A(dec_clock st)u Slots E)|]]].
intros key Out;rewrite(Ybva _ _ E key Out);exact(Frame key Out).
+split;[exact(YbvL _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a))as[Eq|Diff];[exact Eq|].
pose proof(YcD6(dec_clock st)u a Map Link E Live Diff)as Inside.
pose proof(YbvM(N.to_nat YcD5) (memory st) (memory u)Clear(N.to_nat(w2n a)) (YbvO _ _ Inside)ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(Ybvy(dec_clock st)u(proj1 Map)E)as[Stop|Unchanged];[contradiction|].
unfold Ybw6;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold YcDN,YcDM.
change(YA(While Yd1 Ydi))with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap(N.to_nat YcD5)(memory s))as Cap;rewrite N2Nat.id in Cap;exact Cap.
Qed.
End QaKI.
Module QaKJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qns Qjb QU QbT Qa0X QMo QQ QJ Qao.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QZH QaFp QaFs QaFt Qab QcV Qnm Qay QaP.
Import FunctionalExtensionality.
Import QaG0 Qa6Q QaKE QaKI Qa7n QG.
Definition YcDP:=declaration_work Yb2B(1+YcDN+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque YcDN.
Theorem YcDQ {F} (s:state 64 F)node level:mapped s ->Ya s(strlit "node")node ->Ya s(strlit "level")level ->QbT.Ybq s(Yh guestFn__mpt_insert_node)YcDP.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply YWZ.
cbn[Yb2B Yb2A Yb29 after_declarations];intros x[= <-]y[= <-]z[= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:YbvR Y9A entry).
{ intros key K;cbn[Y9A List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first[exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:Ybv6 entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(YaIR(While Yd1 Ydi)_ entry t r k _ _ E NT W).
apply(YcDO entry M Link Scalars);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qbn.
Lemma YcDR {F} (s:state 64 F)iterations:1<=iterations ->mapped s ->(~exists n,Ya s(strlit "node")n) ->QbT.Ybq s(While Yd1 Ydi) (4+(4+YnH Ydi YaDv)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=YnH Ydi YaDv).
assert(B:k<=YA(While Yd1 Ydi)+(YA(While Yd1 Ydi)+price)*1).
{ eapply(Yos YA Yd1 Ydi(fun st j=>st=s/\j=1)price); [|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos B Ok;split;[intros h H;exact(Yb13(dec_clock s)_ _ _ M B Ok H)|].
destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(YbwA _ _ B)|exact(Bad(YcCz(dec_clock s)u B))]. }
change(YA(While Yd1 Ydi))with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent YcDN.
Lemma YcDS {F} (s:state 64 F)level:mapped s ->Ya s(strlit "level")level ->QbT.Ybq s(Yh guestFn__mpt_insert_node)YcDP.
Proof.
intros M L;destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[n N]|Bad].
- exact(YcDQ s n level M N L).
- rewrite insertion_prologue_checked;apply YWZ.
cbn[Yb2B Yb2A Yb29 after_declarations];intros x[= <-]y[= <-]z[= <-].
intros r t k E NT W;eapply YaIR;[|exact E|exact NT|exact W].
apply(YcDR _ YcDM);[unfold YcDM;lia|exact M|];intros(n&N);apply Bad;exists n.
unfold Ya in*;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem YcDT {F} (start:state 64 F):code start=Yi ->YbZ QG.entry_call start(Yh guestFn__mpt_insert_node)YcDP.
Proof.
intros C s r t k Site M;destruct(YbH5 start s C Site)as(n&K&Zero&Bound).
exact(YcDS s(n2w 0)M Zero r t k).
Qed.
End QaKJ.
Module Qid.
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
Import Parameters.
Import alist.
Import QJ QgM Qns.
Import Parameters.
Import QoR QbM Qbx Qm3 QaKD QaKJ.
Definition YcDU:=fold_left YQm Yb11(Yb0u|+ (strlit "_mpt_insert_node",YcDP) |+ (strlit "_mpt_delete_node_body",YcCv)).
Definition YcDV:=Eval vm_compute in match YaI YcDU(strlit "mpt_set")with Some n=>n|None=>0 end.
Lemma YcDW:YaI YcDU(strlit "mpt_set")=Some YcDV.
Proof. vm_compute;reflexivity. Qed.
End Qid.
Module Qie.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem Qh3 Qxv.
Import HostMemory.
Import FrameIterationWork.
Import QkA Qj0 Qxg Qsy QaFN QaFO Qxw QpE QwD QaJa Qh8 Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import QDk Qid.
Definition YcDX:=Ybsj YcDV YcAy Yasl.
Definition YcDY:=Eval vm_compute in match YcDX with Some n=>n|None=>0 end.
Lemma YcDZ:YcDX=Some YcDY.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbrL YbtY YcBM YbtZ Ybsj Ybsn YbrO YbtW.
End Qie.
Module QaKK.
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
Import QbH.
Import asm.
Import Quj QPP QG QCF QnH.
Definition YcDa a f args names:=if bool_decide(f=Yb36 a)then(match a with ScratchMark=>YbM7 args|FrameMark=>false end) ||match args with[e]=>Yb39 a e names|_=>false end else true.
Fixpoint record_sources a names(p:prog 64):bool:=match p with|Seq l r=>record_sources a names l&&record_sources a(Yb3E l names)r|If _ l r=>record_sources a names l&&record_sources a names r|While _ b=>record_sources a(Yb3E b names)b|Dec k _ e b=>record_sources a(Yb3B a k e names)b|DecCall k _ f args b=>YcDa a f args names&&record_sources a(erase_mark k names)b|panLang.Call(Some(_,Some(_, (k,b))))f args=>YcDa a f args names&&record_sources a(erase_mark k names)b|panLang.Call _ f args=>YcDa a f args names|_=>true end.
Definition YcDb a(d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a[] (fst(snd(snd d))).
Example checked_record_sources a:forallb(YcDb a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YcDc {F} a(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->record_sources a[]b=true.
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
Let origin v:=exists p s e,reached root start p s/\Yb3K p e/\Yb38 a e=true/\eval s e=Some v.
End Records.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt Qlc QiZ QCF Quj Qk8 QAR.
Local Opaque guestAst Yi evaluate.
Import QaKK Qow QPP.
Import alignment.
Definition YcDd(sp w:word 64):bool:= (scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).
Lemma YcDe sp w:YcDd sp w=true<->Y0K sp w.
Proof. unfold YcDd,Y0K;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change(2^3)with 8;tauto. Qed.
End QaKL.
Module QaKM.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qaq QBG.
Lemma YcDf p f args:complete_pairs p=true ->YJ p f args ->Ybfm f args=true.
Proof.
destruct p;cbn[YJ];try contradiction;intros Checked[<- <-].
- destruct o as[[dest handler]|];[destruct handler as[[name[key tail]]|]|];cbn[complete_pairs]in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn[complete_pairs]in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.
Lemma YcDg args:Ybfm(strlit "scratch_release")args=true ->args=[Var Local(strlit "mark")].
Proof.
change((match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true ->args=[Var Local(strlit "mark")]).
destruct args as[|e[|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.
Lemma YcDh args:Ybfm(strlit "frame_mem_release")args=false.
Proof. reflexivity. Qed.
End QaKM.
Module Qcy.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QG Qlc QhB QiZ QCF Quj Qk8 QAR QBW QnH QaI.
Local Opaque guestAst Yi evaluate.
Import QaKK Qow QPP QaKA.
Import alignment.
Import QaKL Qa6p.
Import extra.
Import Qai Qcc QaKM QbG.
Definition YcDi {F} tag(s:state 64 F) :=match YcCp s(Yb5u tag),YcCp s(Yb5v tag)with|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) &&YcDd scratch frame|_,_=>true end.
Lemma YcDj {F} tag(s:state 64 F)scratch frame:eval s(Yb5u tag)=Some(ValWord scratch) ->eval s(Yb5v tag)=Some(ValWord frame) ->YcDi tag s=true ->w2n scratch<=scratchEnd/\ aligned 3 scratch/\ Y0K scratch frame.
Proof.
intros S Fm;unfold YcDi;rewrite(YcCq _ _ _ S),(YcCq _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,YcDe.
change(2^3)with 8;tauto.
Qed.
Definition YcDk {F} (start:state 64 F):=forall tag s,reached QG.entry_call start(Ybfp tag)s ->YC QG.entry_call start(clock s+1) ->YB QG.entry_call start(clock s+1) ->YcDi tag s=true.
Lemma YcDl {F} root(start:state 64 F)lo hi:lo<=hi ->YC root start lo ->YB root start lo ->YC root start hi/\ YB root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.
Lemma YcDm {F} (start:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YcDk start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YC QG.entry_call start lower/\YB QG.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+intros ->;refine(Yxd start M B p s args b ls sh w Site _(N.le_0_l _)Enter W);destruct p;exact Here.
+pose proof(YcDf _ _ _ Check Here)as Form.
split.
*intros ->;rewrite YcDh in Form;discriminate.
*intros ->;apply YcDg in Form;subst args.
apply(YbMP QG.entry_call start s p b ls sh w hp fp sp(proj1 M)eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(Yme start st(DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1)M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(YcDl QG.entry_call start(lower+1) (clock s+1)ltac:(lia)Prior Pairs)as[P R].
exact(YcDj tag s scratch frame S Fm(Checked tag s At P R)).
Qed.
Theorem Yfa {F} (start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YcDk start ->YC QG.entry_call start 0/\YB QG.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->YC QG.entry_call start lower/\ YB QG.entry_call start lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- split.
+intros p s f args b ls sh _ At _ _ Low;pose proof(Yas _ _ _ _ At);lia.
+intros tag s scratch frame At Low;pose proof(Yas _ _ _ _ At);lia.
- destruct(IH(fuel-1)ltac:(lia) (lower+1)ltac:(lia))as[Prior Pairs].
exact(YcDm start lower M B Sites Prior Pairs). }
apply(R(clock start+1)0);lia.
Qed.
End Qcy.
Module Q8O.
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
Import QT QN QY QJ Qqb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbI.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).
Theorem YcDn(x:prog 64*state 64 F) :forall t,evaluate x=(target,t) ->exists label e u,reached(fst x)(snd x)(Raise label e)u/\ label=tag/\eval u e=Some err.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);intros t Run;cbn[fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->exists label e v,reached p s(Raise label e)v/\label=tag/\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(YPw _ _ _ _ Edge)z Body)as(label&e&v&R&T&E).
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
End Q8O.
Module QaKN.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QJ QbW Qdg QgE QaH Qow QbG.
Import panSem panProps.
Import QaEv QG Qaf QaM QU.
Local Opaque root_open YQY after_open_site preparation evaluate Yi.
Import words.
Import finite_map.
Import asm.
Import Qak.
Definition YcDo:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:Ybqc=If YcDo Ybqb panLang.Skip.
Proof. reflexivity. Qed.
Lemma YcDp {F} (s t:state 64 F):child_run Ybqc s Ybqb t ->s=t/\ Ya s(strlit "perr")(n2w 1).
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
Theorem YcDq {F} (start s:state 64 F):code start=Yi ->reached QG.entry_call start(Ybfp child_pair)s ->exists en failed,reached QG.entry_call start Ya4 en/\ evaluate(Ya4,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as(A&B&D&E&_).
destruct(YkM _ _ _ _ _ A C Path eq_refl)as(u1&P1&X1).
destruct(YkM _ _ _ _ _ B C P1 eq_refl)as(u2&P2&X2).
destruct(YkM _ _ _ _ _ D C P2 eq_refl)as(u3&P3&X3).
destruct(YkM _ _ _ _ _ E C P3 eq_refl)as(u4&P4&X4).
destruct(YcDp _ _ X2)as[_ Value].
assert(Local:locals u2=locals u3).
{ unfold Ybqc,Yle in X3;inversion X3;subst;reflexivity. }
unfold Ya in Value;rewrite Local in Value.
assert(Decl:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
unfold YLZ in X4;inversion X4;subst.
- match goal with Entry:QJ.entry_call u4 _ _ _ _ _|- _=>destruct Entry as(vs&Args&Look&_)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P4)Decl Look)as Eq;discriminate Eq.
- cbn[set_var set_locals locals]in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:QJ.entry_call u4 _ _ _ _ _|- _=>pose proof Entry as(vs&Args&Look&Time)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P4)Decl Look)as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End QaKN.
Module QaKO.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qaf QJ Qav Qdg Ql1 Q8O QaKN QbG Qow QG.
Theorem YcDr {F} (s t:state 64 F) :code s=Yi ->evaluate(Ya4,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(YcDn(strlit "EvmErr") (ValWord(n2w 1)) (Ya4,s)t Run)as(label&e&u&At& -> &Value).
pose proof(YaR YbRK YbRN closed_preparation_members Ya4 s(Raise(strlit "EvmErr")e)u C preparation_revert_source_check At)as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false)in Excluded.
destruct e;try discriminate Excluded.
cbn[eval]in Value;injection Value as ->;discriminate Excluded.
Qed.
Theorem YcDs {F} (start s:state 64 F) :code start=Yi ->~reached QG.entry_call start(Ybfp child_pair)s.
Proof.
intros C Path;destruct(YcDq start s C Path)as(en&failed&At&Run).
exact(YcDr en failed(YN _ _ C _ _ At)Run).
Qed.
End QaKO.
Module Qb6.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QG QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QG QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy QpE QwD Qgr QDk QaP.
Import words.
Import Qa3 QCy QeG Qa2.
Import Parameters.
Import QDk QCy QAR QaKO Qcy Qai QbG Qow.
Definition Yhl {F} (start:state 64 F):=forall tag s,tag<>child_pair ->reached QG.entry_call start(Ybfp tag)s ->YC QG.entry_call start(clock s+1) ->YB QG.entry_call start(clock s+1) ->YcDi tag s=true.
Lemma Yfb {F} (start:state 64 F):panSem.code start=Yi ->Yhl start ->YcDk start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate)At Prior Saved).
- exact(Live Yb5t s ltac:(discriminate)At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate)At Prior Saved).
- exfalso;exact(YcDs start s C At).
Qed.
End Qb6.
Module QaKP.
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
Import QT QU QN Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX.
Import Parameters.
Import alist.
Import Qaa QJ QU Qa7T QgM QMY.
Import Parameters.
Import QaDa QaQ Ql0.
Import extra.
Definition YcDt(q:word 64) (limit:N) :heap_assertion.
Proof.
refine {|cells:=fun a=>a=(q+n2w 8)%w \/a=(q+n2w 16)%w \/a=(q+n2w 32)%w;holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node/\ ((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/ (m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit/\ exists slot,m(q+n2w 32)%w=panSem.Word slot/\ w2n slot<16)) |}.
intros m m' Same(node&Value&Shape);exists node.
rewrite(Same _(or_introl eq_refl)),(Same _(or_intror(or_introl eq_refl))), (Same _(or_intror(or_intror eq_refl)));auto.
Defined.
Local Lemma YcDu {F}(s:state 64 F)q tag w:Ya s YbB q ->memory s(q+n2w 16)%w=panSem.Word tag ->eval s YbA2=Some(ValWord w) ->w=(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold YbA2 in G.
set(e:=panLang.Load One(increment YbB(n2w 16)))in G.
cbn[eval]in G;fold e in G.
destruct(eval s e)as[v|]eqn:R;[|discriminate].
rewrite(YUa _ _ _ _ _ T Cell R)in G.
cbn[word_cmp ValWord]in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.
Local Lemma YcDv {F}(s:state 64 F)q node slot a:Ya s YbB q ->Ya s(strlit "fnode")node ->memory s(q+n2w 32)%w=panSem.Word slot ->eval s Yb9v=Some(ValWord a) ->a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold Yb9v in A;cbn[eval extra.OPT_MMAP]in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot)as[v|]eqn:R;[|discriminate].
rewrite(YUa _ _ _ _ _ T Cell R)in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a))in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.
Theorem YcDw {F}(s:state 64 F)q node res fp limit:Ya s YbB q ->Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->memory s(q+n2w 8)%w=panSem.Word node ->holds(YcDt q limit)(memory s) ->limit<=w2n fp ->Ybj0 s fp.
Proof.
intros T Nn R Cell(nd&Stored&Cases)Bound;rewrite Cell in Stored;injection Stored as<-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp)as Fit.
destruct Cases as[(Tag&Room)|(Tag&Room&slot&S&Small)];rewrite(YcDu _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite Yq by lia;lia.
- change(forall a,eval s Yb9v=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(YcDv _ _ _ _ _ T Nn S A),Yq by lia;lia.
Qed.
End QaKP.
Module QyG.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS QgX.
Import Parameters.
Import alist.
Import QJ QU QgM.
Import Parameters.
Import QaQ.
Import extra.
Import QaKP Qa7 QLZ.
Definition YcDx {F}(s:state 64 F) (extension:bool)limit:=exists node,Ya s(strlit "node")node/\ if extension then w2n node+56<=limit/\ exists seg len,Ya s(strlit "seg")seg/\ Ya s(strlit "sl")len else w2n node+176<=limit/\ exists idx,Ya s(strlit "idx")idx/\ w2n idx<16.
Lemma YcDy {F} ext(s t:state 64 F)q parent limit:Ya s(Yb96 ext)q ->Ya s YbB parent ->YcDx s ext limit ->evaluate(Yb8t(Yb96 ext),s)=(None,t) ->holds(YcDt q limit)(memory t).
Proof.
intros Q T(node&Nn&Inputs)E;exists node.
destruct ext.
- destruct Inputs as(Room&seg&len&S&L).
destruct(Yb92 _ _ _ _ _ _ _ Q T Nn S L E)as(_&_&_&Mem).
split;[|left;split;[|exact Room]];rewrite Mem,YXF;try reflexivity;repeat constructor.
- destruct Inputs as(Room&idx&Iw&Cap).
destruct(Yb93 _ _ _ _ _ _ Q T Nn Iw E)as(_&_&_&Mem).
split;[|right;split;[|split;[exact Room|exists idx;split;[|exact Cap]]]];rewrite Mem,YXF;try reflexivity;repeat constructor.
Qed.
End QyG.
Module QQQ.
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
Import QT QU QN Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS QgX.
Import Parameters.
Import alist.
Import Qaa QaC QJ QU QgM.
Import Parameters.
Import QaQ.
Import extra.
Import QaKP Qa7 QyG QkU.
Definition YcDz m limit fs:=List.Forall(fun q:word 64=>w2n q+40<=dimword 64/\ holds(YcDt q limit)m)fs.
Lemma YcE0 m m' limit fs low:deletion_stack m low fs ->YcDz m limit fs -> (forall a,low<=w2n a ->m' a=m a) ->YcDz m' limit fs.
Proof.
revert low;induction fs as[|q fs IH];intros low Chain Layout High;[constructor|].
destruct Chain as(Bound&Nz&Parent&Tail).
inversion Layout as[|? ? [Fit View]Views];subst;constructor.
- split;[exact Fit|].
eapply(Y7K _(fun a=>w2n a<low)m m');[| |exact View].
+intros a Outside;apply High;lia.
+intros a Read;change(a=(q+n2w 8)%w \/a=(q+n2w 16)%w \/a=(q+n2w 32)%w)in Read.
destruct Read as[Eq|[Eq|Eq]];subst a;rewrite Yq by lia;lia.
- apply(IH _ Tail Views);intros;apply High;lia.
Qed.
Lemma YcE1 {F} ext(s t:state 64 F)sp fp fs limit:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbB(YAV fs) ->deletion_stack(memory s)(w2n sp)fs ->YcDz(memory s)limit fs ->YcDx s ext limit ->evaluate(YuC ext,s)=(None,t) ->exists q,Ya t YbB q/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\ w2n q+40<=w2n sp/\ deletion_stack(memory t)(w2n q)(q::fs) /\ YcDz(memory t)limit(q::fs).
Proof.
intros C Sp Fp Range Top Stack Layout Inputs E.
assert(Fields:push_locals s ext).
{ destruct Inputs as(node&Nn&All);split;[now exists node|].
destruct ext;[exact(proj2 All)|destruct All as(_&idx&Id&_);now exists idx]. }
destruct(Yb98 ext s t sp fp fs C Sp Fp Range Top Stack Fields E)as(q&T&G&Above&Room&Chain&High).
exists q;split;[exact T|split;[exact G|split;[exact Above|split;[exact Room|split;[exact Chain|]]]]].
constructor;[split;[pose proof(w2n_lt sp);lia|]|exact(YcE0 _ _ _ _ _ Stack Layout High)].
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&Args&L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YAx in L;injection Args as<-.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Ge&Fit& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(ptr:=Yp9(n2w 40)sp)in*.
assert(Q:Ya entry(Yb96 ext)ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Yb96 ext<>key ->Ya s key w ->Ya entry key w)by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(Par:Ya entry YbB(YAV fs))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Fresh:YcDx entry ext limit).
{ destruct Inputs as(node&Nn&All);exists node;split;[apply Other;[destruct ext;discriminate|exact Nn]|].
destruct ext;[destruct All as(B&seg&len&S&Ls);split;[exact B|exists seg,len;split]|destruct All as(B&idx&Id&Cap);split;[exact B|exists idx;split;[|exact Cap]]]; (apply Other;[discriminate|assumption]). }
pose proof(YcDy ext entry u ptr _ limit Q Par Fresh Fill)as View.
assert(New:Ya u YbB ptr).
{ destruct(Yb97 ext entry u ptr _ Q Par)as(ws& (_&New&_) &_).
- destruct Fresh as(node&Nn&All);split;[now exists node|];destruct ext;[exact(proj2 All)|destruct All as(_&idx&Id&_);now exists idx].
- exact Fill.
- exact New. }
assert(T':Ya(YcX s u(Yb96 ext))YbB ptr)by(apply YcJ;[destruct ext;discriminate|exact New]).
unfold Ya in T,T';rewrite T' in T;injection T as<-;exact View.
Qed.
End QQQ.
Module QRf.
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
Import QT QU QN Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7O.
Import Parameters.
Import alist.
Import QJ QU QaZ QgM QMY.
Import Parameters.
Import QaQ.
Import extra.
Import QbX.
Lemma YcE2 {F} (s t:state 64 F)f args params body:FLOOKUP(code s)(strlit f)=Some(params,(body,One)) ->evaluate(Yb9y f args,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros D E;unfold Yb9y in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
unfold lookup_code in E;rewrite D in E;destruct(_&&_)%bool in E;[|discriminate].
destruct(clock s=?0)in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(bool_decide(shape_of v=One))eqn:S;[|discriminate].
apply bool_decide_spec in S;destruct(YfI v S)as(w& ->).
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
exists w;unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcE3 {F}(s t:state 64 F):code s=Yi ->evaluate(Yb8p,s)=(None,t) ->exists w,Ya t(strlit "res")w.
Proof.
intros C E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YbA2)as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
destruct(negb _).
- eapply YcE2;[|exact E];rewrite C;vm_compute;reflexivity.
- destruct(Ya5 _ _ _ _ E)as(mid&Store&Call).
eapply YcE2;[|exact Call];rewrite(evaluate_code_invariant _ _ _ _ Store),C;vm_compute;reflexivity.
Qed.
End QRf.
Module QaKQ.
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
Import QT QU QN QbC Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ QgS Qa7O QgX.
Import Parameters.
Import alist.
Import QaC QJ QU QaN QbC QaZ QgM Qnm QQ.
Import Parameters.
Import QaDa QaQ Ql0.
Import extra.
Import QaKP QQQ QRf.
Theorem YcE4 {F}(s t:state 64 F)q fs hp fp sp low limit res:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n fp<=low ->limit<=w2n fp ->Ya s YbB q ->Ya s(strlit "res")res ->deletion_stack(memory s)low(q::fs) ->YcDz(memory s)limit(q::fs) ->evaluate(YoJ,s)=(None,t) ->exists next rv,YaH t next fp sp/\YbD next fp sp/\ Ya t YbB(YAV fs) /\Ya t(strlit "res")rv/\ deletion_stack(memory t)(w2n q+40)fs/\YcDz(memory t)limit fs.
Proof.
intros M P O Low Ceiling T R Chain Layout Run.
inversion Layout as[|? ? [Fit(node&Cell&Contents)]Remaining];subst.
rewrite Yb8s in Run;destruct(Yd3 _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
pose proof(YUa s q 8 node v T Cell Read)as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s)in*.
assert(Env:Ya entry YbB q/\Ya entry(strlit "fnode")node/\Ya entry(strlit "res")res).
{ unfold entry,Ya,YbB in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Env as(Te&Nd&Re).
assert(Slots:Ybj0 entry fp).
{ eapply(YcDw entry q node res fp limit Te Nd Re Cell);[now exists node|exact Ceiling]. }
destruct(Ya5 _ _ _ _ Body)as(mid&Finish&Pop).
destruct(Ybj1 entry mid hp fp sp M P O Slots Finish)as(next&Rise&Ptr&Ord&High).
assert(Tm:Ya mid YbB q).
{ unfold Ya;rewrite(Ybg YbB Yb8p eq_refl _ _ _ Finish I);exact Te. }
assert(Links:deletion_stack(memory mid)low(q::fs)).
{ apply(Yb94(memory s)_ _ _ Chain);intros a H;apply High;lia. }
destruct(Yb99 mid u low q fs Tm Links Pop)as(Next&Tail).
destruct(YcE3 entry mid(proj1 M)Finish)as(rv&Result).
destruct(Yc5 _ _ _ _ Pop)as(x&ReadPop& ->).
exists next,rv;split;[exact Ptr|split;[exact Ord|split;[apply YcJ;[discriminate|exact Next]|]]].
split.
- apply YcJ;[discriminate|];unfold Ya,YbB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Result.
- split;[exact Tail|].
destruct Chain as(Bound&Nz&Parent&Rest).
apply(YcE0(memory s) (memory mid)limit fs(w2n q+40)Rest Remaining).
intros a H;apply High;lia.
Qed.
End QaKQ.
Module QQT.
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
Import QT QU QN Qbe QcQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qar QQ QgS QgX.
Import Parameters.
Import alist.
Import QJ QU QcQ QgM Qjb Qnm QcV Qbn Qrh Qns QQ Qao QoO.
Import Parameters.
Import QaDc QaKC QaQ.
Import extra.
Import QaKQ QQQ QaDb Qay Qao.
Definition YcE5 {F}(s:state 64 F)fs limit:=exists hp fp sp low res,YaH s hp fp sp/\YbD hp fp sp/\ w2n fp<=low/\limit<=w2n fp/\Ya s YbB(YAV fs) /\Ya s(strlit "res")res/\ deletion_stack(memory s)low fs/\YcDz(memory s)limit fs.
Theorem YcE6 {F}(s t:state 64 F)fs limit r k:mapped s ->YcE5 s fs limit ->evaluate(While Yig YoJ,s)=(r,t) ->r<>Some TimeOut ->source_work YA(While Yig YoJ)s=Some k ->k<=4+(4+YnH YoJ YaDx)*YcCt.
Proof.
intros M Start E NT W.
assert(Cap:possible_pops fs<=YcCt).
{ destruct Start as(hp&fp&sp&low&rv&P&O&Low&Ceiling&T&R&Stack&Layout).
pose proof(Ybj7 _ _ _ Stack)as Count.
change(possible_pops fs<=1+(heapEnd+39-YcCr)/40).
destruct O as(_&_&B&_).
assert(YcCr<=low)by(change(2952790016<=w2n fp)in B;change(2701131768<=low);lia).
assert(D:(heapEnd+39-low)/40<=(heapEnd+39-YcCr)/40)by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>mapped st/\exists frames,YcE5 st frames limit/\n=possible_pops frames).
set(price:=YnH YoJ YaDx).
assert(B:k<=YA(While Yig YoJ)+(YA(While Yig YoJ)+price)*possible_pops fs).
{ eapply(Yos YA Yig YoJ inv price); [|exact(conj M(ex_intro _ fs(conj Start eq_refl)))|exact E|exact NT|exact W].
intros st n v out u(Ms&frames&Ready& ->)G Nz Clock Run Good.
destruct Ready as(hp&fp&sp&low&rv&P&O&Low&Ceiling&Top&Result&Stack&Layout).
destruct frames as[|q tail].
- unfold Yig,Yvt in G;cbn[eval]in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as<-;contradiction.
- split;[intros h H;exact(Yb15(dec_clock st)out u h Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail))by(cbn[possible_pops];destruct(_<? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(Yb1l YoJ eq_refl F _ _ Run)].
pose proof(Ybj2(dec_clock st)u Ms Run)as Dom.
change(Ya st YbB q)in Top;change(YMh st "top"<heapEnd)in Dom;unfold YMh in Dom;fold YbB in Dom;rewrite(YxL w2n _ _ _ Top)in Dom.
destruct(YcE4(dec_clock st)u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)as(next&val&Ptr&Ord&Next&Res&Rest&Layout').
exists(possible_pops tail);split;[cbn[possible_pops];apply N.ltb_lt in Dom;rewrite Dom;lia|].
split;[exact(YI _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q&_);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(YA(While Yig YoJ))with 4 in B;unfold price in B;nia.
Qed.
End QQT.
Module QKS.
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
Import QQ.
Import Parameters.
Import alist.
Import QmU QJ QgM Qjb Qnm Qns QQ.
Import Parameters.
Import Qay QoR QaJQ Qir Qu6 QbT QbM Qlv Qbx Qa6P Qpq Qbq Qm3 QG QaJR QaP QQT QaKD Qid QaKJ.
Definition YcE7 {F} root(start:state 64 F):=forall s mid,reached root start(Yh guestFn__mpt_delete_node_body)s ->mapped s ->evaluate(While Yd1 YiF,delete_start s)=(None,mid) ->Yam Yig mid=true ->exists fs,YcE5 mid fs scratchStart.
Theorem YcE8 {F}root(start:state 64 F):YcE7 root start ->YbZ root start(Yh guestFn__mpt_delete_node_body)YcCv.
Proof.
intros Descent s r t k At M.
assert(B:Ybq s(Yh guestFn__mpt_delete_node_body) (2+(2+(2+(1+(YcAl+(1+(YcCu+2)))))))).
{ do 3(apply YaPX;intros ? [= <-]_).
change(Ybq(delete_start s) (Seq(While Yd1 YiF) (Seq(While Yig YoJ)(panLang.Return(named "res")))) (1+(YcAl+(1+(YcCu+2))))).
apply Yxw.
- intros o u h;exact(YcAk(delete_start s)o u h M).
- intros mid Down.
apply Yxw.
+intros o u h;destruct(Yam Yig mid)eqn:Guard.
*destruct(Descent s mid At M Down Guard)as(fs&Ready).
exact(YcE6 mid u fs scratchStart o h(YI _ _ _ _ Down M)Ready).
*intros Run NT Work;rewrite YaO in Work;cbn[work_layer]in Work;rewrite Guard in Work;injection Work as<-.
unfold YcCu;apply N.le_add_r.
+intros u _ o z h _ _ W;rewrite YaO in W;cbn[work_layer]in W;injection W as<-;reflexivity. }
exact(B r t k).
Qed.
Theorem YcE9 {F}(s:state 64 F):mapped s ->YcE7 QG.entry_call s ->YbZ QG.entry_call s(Yh guestFn_mpt_set)YcDV.
Proof.
intros M Slots;pose proof(proj1 M)as C;set(root:=QG.entry_call).
pose proof(YXE root s _ _ _ _ _ _(Yb12 root s)Yb24(YcDT s C))as Ins.
pose proof(YXE root s _ _ _ _ _ _ Ins Yb25(YcE8 root s Slots))as Both.
pose proof(Yp4 YQm(fun m=>Yhi root s(YaI m)) (Yary root s)Yb11 _ Both)as Env.
exact(Env _ _ _ _ _ Yb27 YcDW).
Qed.
End QKS.
Module QaKR.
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
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import QaCq.
Import QI2.
Import list.
Import QOv QaCq.
Lemma YcEA {F} (s t:state 64 F)killed p size off:code s=Yi ->Ya s(strlit "node")killed ->evaluate(Y0c,s)=(None,t) ->w2n killed+32<dimword 64 ->w2n p+size<dimword 64 ->off+8<=size -> (killed=p \/Ybez killed 32 p size) -> (off=0 \/32<=off) ->memory t(p+n2w off)%w=memory s(p+n2w off)%w.
Proof.
intros C Node Run K P O Sep Fld;rewrite(proj2(Ybiw s t killed C Node Run)).
destruct(decide _)as[Inside|];[|reflexivity]. exfalso;unfold Ybez in Sep.
destruct Inside as[Eq|[Eq|[Eq|[]]]];apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;destruct Sep as[->|Apart];lia.
Qed.
End QaKR.
Module QaKS.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt Qsr.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import QaCq.
Import list.
Import QaCq.
Definition YcEB {F} (s:state 64 F) (live:word64->Prop) (node hp st pad:word64):=let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in let ptr:=byte_align value in sourceBase<=w2n node/\aligned 3 node/\w2n node+176<=w2n hp/\w2n hp<=w2n Yy/\ aligned 3 st/\aligned 3 pad/\after_workspace st pad node/\memory s node=panSem.Word(n2w 3) /\ w2n vlen<=heapEnd/\ ((n2w 0<+vlen)%w=true ->memaddrs s ptr/\w2n ptr+8<=w2n hp/\after_workspace st pad ptr/\Ybez ptr 8 node 176) /\ (forall i,i<16 ->Ylm(memory s)node i<>n2w 0 ->live(Ylm(memory s)node i)) /\ (forall c,live c ->w2n c+32<=w2n hp/\after_workspace st pad c/\Ybez c 32 node 176/\ ordinaryDomain(c+n2w 16)%w/\w2n(theWord(memory s(c+n2w 16)%w))<=heapEnd/\ ((n2w 0<+vlen)%w=true ->Ybez ptr 8 c 32)) /\ (forall c d,live c ->live d ->c=d \/Ybez c 32 d 32).
Theorem YcEC {F} (s:state 64 F)live node hp st pad:mapped s ->YcEB s live node hp st pad ->YbKn s node hp st pad.
Proof.
intros M(Base&Al&Size&Lim&As&Ap&WS&Tag&VL&Value&Members&Obj&Apart).
apply(Ybf0 s node hp st pad M Base Al Size Lim As Ap WS Tag VL Value).
- intros i I Non;destruct(Obj _(Members i I Non))as(CS&CW&CA&_);auto.
- intros i I Need;pose proof(Members i I(proj1 Need))as Live.
destruct(Obj _ Live)as(_&_&_&Dom&SizeC&ValueC).
split;[exact Dom|split;[exact SizeC|split;[intros j J N;apply Apart;[exact Live|apply Members;assumption]|exact ValueC]]].
Qed.
End QaKS.
Module QaKT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QaC QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QwA Qvp Qsr.
Definition YcED:list(word64*field_source):= [(n2w 0,field_literal(n2w 1));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0)); (n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "vptr"));(n2w 56,field_local(strlit "vlen"))].
Lemma YcEE {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAL guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 1) /\ memory t(base+n2w 48)%w=panSem.Word ptr/\memory t(base+n2w 56)%w=panSem.Word len.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcED ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL5(strlit "nd")YcED s t base ret Base V Run)as W.
unfold Ya in*.
split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|split];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcED YbL3 field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Theorem YcEF {F} (s t:state 64 F)hp nib nlen ptr len ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->w2n len<=heapEnd -> ((n2w 0<+len)%w=true ->memaddrs s(byte_align ptr) /\ w2n(byte_align ptr)+8<=w2n hp) ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YbIi t(Yac hp(n2w 64))hp.
Proof.
intros Map H Lim Nib Nlen Ptr Len Size Data Run.
assert(Sc:YAw(List.map strlit["nib";"nlen";"vptr";"vlen"])s).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Y5G s t hp ret(proj1 Map)H Lim Sc Run)as(Ret&End&_);split;[exact Ret|].
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(Yd8 _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcEE entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
assert(V:forall off f,In(off,f)YcED ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL6(strlit "nd")YcED entry u hp ret Nd V Tail)as Valid.
assert(A48:memaddrs entry(hp+n2w 48)%w)by(apply(Valid _(field_local(strlit "vptr")));cbn;tauto).
assert(A56:memaddrs entry(hp+n2w 56)%w)by(apply(Valid _(field_local(strlit "vlen")));cbn;tauto).
pose proof(evaluate_invariants _ _ _ _ Tail)as(EntryDomain&_).
destruct(YbKm u ptr len)as(vf&First).
{ intros Pos;change(memaddrs u=memaddrs s)in Domain;rewrite Domain;exact(proj1(Data Pos)). }
exists ptr,len,vf;cbn[YcX set_locals];change(memaddrs u=memaddrs s)in Domain;repeat split;try assumption;try(rewrite Domain;assumption).
- change(memaddrs u(hp+n2w 48)%w);now rewrite EntryDomain.
- change(memaddrs u(hp+n2w 56)%w);now rewrite EntryDomain.
- intro Pos;pose proof(proj2(Data Pos));lia.
Qed.
End QaKT.
Module QaKU.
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
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt QwA QaKT.
Lemma leaf_tail_cache {F} (s t:state 64 F)base nib nlen ptr len ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YaAL guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)YcED ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL5(strlit "nd")YcED s t base ret Base V Run)as W.
unfold Ya in*.
match goal with|-memory t ?a=_=>specialize(W a);cbn[YcED YbL3 field_value]in W;rewrite Nib,Nlen,Ptr,Len in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YcEG {F} (s t:state 64 F)hp nib nlen ptr len ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memaddrs t(hp+n2w 16)%w.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite(proj1 Map),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(Yd8 _ _(n2w 64)_)in Alloc;[|exact(proj1 Map)|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite H in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);pose proof(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as Cache.
assert(V:forall off f,In(off,f)YcED ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as[Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL6(strlit "nd")YcED entry u hp ret Nd V Tail)as Valid.
assert(D16:memaddrs entry(hp+n2w 16)%w)by(apply(Valid _(field_literal(n2w 0)));cbn;tauto).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as D;split;[exact Cache|change(memaddrs u(hp+n2w 16)%w);now rewrite D].
Qed.
End QaKU.
Module QaKV.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import QyY.
Import list.
Import QyY.
Definition YcEH br key:exp 64:=Op Add[Var Local br;panLang.Const(n2w 32);Panop Mul[LoadByte(Var Local key);panLang.Const(n2w 8)]].
Lemma YcEI {F} (s:state 64 F)br key node(src:word64)i:Ya s br node ->Ya s key src ->eval s(LoadByte(panLang.Const src))=Some(ValWord(n2w i)) ->eval s(YcEH br key)=Some(ValWord(slot_address node i)).
Proof.
intros B K Byte;assert(R:eval s(LoadByte(Var Local key))=Some(ValWord(n2w i)))by(cbn[eval]in Byte|-*;rewrite K;exact Byte).
unfold YcEH;cbn[eval extra.OPT_MMAP]in R|-*;rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YcEJ {F} (s t:state 64 F) (k:word64):memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align k)=memory s(byte_align k) ->eval t(LoadByte(panLang.Const k))=eval s(LoadByte(panLang.Const k)).
Proof. intros D BE W;cbn[eval ValWord];unfold mem_load_byte;rewrite D,BE,W;reflexivity. Qed.
End QaKV.
Module QaKW.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QaKV.
Definition YcEK k l v vl:list(exp 64):=[Op Add[Var Local k;panLang.Const(n2w 1)];Op Sub[Var Local l;panLang.Const(n2w 1)];Var Local v;Var Local vl].
Definition YcEL lf k l v vl:=DecCall lf One(strlit "node_new_leaf")(YcEK k l v vl) (panLang.Store(YcEH(strlit "br")k)(Var Local lf)).
End QaKW.
Module QaKX.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition YcEM key ptr len:prog 64:=Seq(panLang.Store(increment key(n2w 160))(Var Local ptr))(panLang.Store(increment key(n2w 168))(Var Local len)).
End QaKX.
Module QaKY.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QaKS.
Import QaKW QaKX Qan.
Definition YZx lf k l v vl:=If(Cmp Equal(Var Local l)(panLang.Const(n2w 0))) (YcEM(strlit "br")v vl)(YcEL lf k l v vl).
Definition fresh_split_pool {F} (s:state 64 F)node hp:=exists live,YcEB s live node hp YcZ YcY/\forall c,live c ->w2n node+176<=w2n c.
End QaKY.
Module Q9k.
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
Import QdH QaP Qa1 Qab.
Import byte alignment.
Import QvV Qbe QAT Qdo QaA.
Lemma YcEN {F} full d p size dst:nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->2*size<=dimword 64 ->forall x(s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->Ya s(strlit "out")dst ->YzC s dst(2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->exists y,y<=size<y+d/\cursor t(strlit "i")(strlit "n")y size/\Ya t(strlit "out")dst/\YzC t dst(2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember(size-x)as rem;revert x Heqrem.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x ->s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Y2T _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done];[|injection E as<-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Y40 p Ordinary _ _ _ B);destruct r;contradiction||discriminate E. }
destruct Cur as(I&Narg).
assert(P:YzC u dst(2*(x+d)))by(apply(YbpF d 0 p Shape(dec_clock s)u dst x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(YhI _ _ _ Step(dec_clock s)_ I)as I';rewrite B,word_add_n2w in I'.
pose proof(YhI _ _ _ Out(dec_clock s)_ D)as D';rewrite B,(proj1 WORD_ADD_0)in D'.
pose proof(YhI _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B,(proj1 WORD_ADD_0)in N'.
exact(IH(size-(x+d))ltac:(lia)(x+d)eq_refl u t Go(conj I' N')D' P E).
Qed.
Theorem YcEO {F} (s t:state 64 F)dst n ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->2*w2n n<=dimword 64 ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YzC t dst(2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&final& [= <-] &Run& ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
destruct(YdO _ _ _ _ _(fun a b w=>YaG9 _ YaG6 a b w eq_refl)Run)as(u&Wide&Tail).
destruct(YdO _ _ _ _ _(fun a b w=>YaG9 _ YaGG a b w eq_refl)Tail)as(z&Narrow&Ret).
assert(DS:Ya start(strlit "out")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n))by(unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(YcEN true 4 YaG6(w2n n)dst(proj1 YbpE)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(discriminate)Fits Cap 0 start u ltac:(lia)Cur DS ltac:(intros j J;lia)Wide)as(x&Bound&C&Du&Data).
destruct(YcEN false 1 YaGG(w2n n)dst(proj2 YbpE)eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(auto)ltac:(lia)Cap x u z(proj1 Bound)C Du Data Narrow)as(y&Stop&_&_&Full).
assert(Eq:y=w2n n)by lia;subst y;pose proof(Yqg _ _ _ Ret)as ->;exact Full.
Qed.
Theorem YcEP {F} (s t:state 64 F)dst n ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YzC t dst(2*w2n n).
Proof. intros D N Fit Bound Run;exact(YcEO s t dst n ret D N Fit ltac:(lia)Run). Qed.
End Q9k.
Module QaKZ.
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
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QdS Qa5k Qa5l Qa11.
Lemma YcEQ {F} (s z:state 64 F)base pc ls sh value:code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+176<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->Yauz z base 22.
Proof.
intros C L A room clear;unfold lookup_code in L;rewrite C,Y0m in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
intros j J;refine(YavA 176 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A room clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcER {F} (s t:state 64 F)base value:code s=Yi ->FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->aligned 3 base ->evaluate(Yh guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->memory t base=panSem.Word(n2w 3) /\forall j,0<j<22 ->memory t(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C H safe aligned_base E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ptr&u&v&args&L&init&fields& ->).
cbn[extra.OPT_MMAP eval]in args;injection args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ init)as Cu.
apply(Yd8 _ _(n2w 176)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p&start&reserve&ceiling& -> &mem&glob);change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p))in start;rewrite H in start;injection start as<-.
pose proof(reserve safe)as size_bound;change(w2n(n2w 176:word 64))with 176 in size_bound.
assert(room:w2n base+176<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(nd:=set_var _ _ _)in fields;destruct(YrT _ _ _ _ _ _ fields)as(vs&pc&ls&sh&ret&z&args&L&clear&tail).
cbn[extra.OPT_MMAP eval]in args;unfold nd in args;cbn[set_var set_locals locals]in args;rewrite FLOOKUP_UPDATE in args;injection args as<-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(YcEQ nd z base pc ls sh ret Cn L aligned_base room clear)as Zero.
set(after:=set_locals(locals nd)z)in tail.
assert(W:Ya after(strlit "nd")base)by(unfold Ya,after,nd;cbn[set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(fs:=[(n2w 0:word64,field_literal(n2w 3))]).
assert(V:forall off f,In(off,f)fs ->exists v,field_value after f=Some(Val v))by(intros off f[Pair|[]];injection Pair as E1 E2;subst off f;eexists;reflexivity).
pose proof(YbL5(strlit "nd")fs after v base value W V tail)as Read.
cbn[fs YbL3 field_value]in Read;rewrite(proj1 WORD_ADD_0)in Read.
split.
- specialize(Read base);destruct(decide(base=base));[now injection Read|contradiction].
- intros j J;specialize(Read(base+n2w(8*j))%w);destruct(decide _)as[Eq|Ne].
+apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
+change(memory after(base+n2w(8*j))%w)with(memory z(base+n2w(8*j))%w)in Read;rewrite(Zero j ltac:(lia))in Read;now injection Read.
Qed.
End QaKZ.
Module QaKa.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import ProtectedGlobal.
Definition split_body:=Yh guestFn__create_branch_from_two_leaves.
End QaKa.
Module QIh.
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
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAT Q9k.
Definition YzV {F} (s:state 64 F) (key len:word64)(floor:N):=w2n key+w2n len<=floor/\YzC s key(w2n len).
Lemma YcES {F} (s:state 64 F)key len floor off:floor<dimword 64 ->YzV s key len floor ->off<=w2n len ->YzV s(key+n2w off)%w(n2w(w2n len-off))floor.
Proof.
intros Bound(Fit&Bytes)Off;unfold YzV;rewrite w2n_n2w,N.mod_small by lia;rewrite Yq by lia.
split;[lia|intros i I;replace((key+n2w off)+n2w i)%w with(key+n2w(off+i))%w;[apply Bytes;lia|rewrite<-word_add_n2w;word_ring]].
Qed.
Theorem YcET {F} (s t:state 64 F)dst n floor ret:Ya s(strlit "out")dst ->Ya s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(Yh guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->YzV t dst(n2w(2*w2n n))floor.
Proof.
intros D N Fit Cap Lim Run;unfold YzV;rewrite w2n_n2w,N.mod_small by lia.
split;[exact Cap|exact(YcEP s t dst n ret D N Fit ltac:(lia)Run)].
Qed.
End QIh.
Module QaKb.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAT QIh Qbe.
Definition YcEU src len dest:prog 64:=panLang.Call(Some(None,None))(strlit "key_to_nibbles")[src;len;dest].
Lemma YcEV {F} (s t:state 64 F)src size dest n dst floor:code s=Yi ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(YcEU src size dest,s)=(None,t) ->YzV t dst(n2w(2*w2n n))floor/\globals t=globals s/\locals t=locals s.
Proof.
intros C N D Fit Room Limit Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as<-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst/\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out&Count);split;[exact(YcET entry z dst n floor ret Out Count Fit Room Limit Body)|].
exact(conj(proj1(YaGK entry z dst n ret Out Count Fit ltac:(lia)Body))eq_refl).
Qed.
End QaKb.
Module QOx.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAT QIh Qbe Qad QaB QaKb.
Definition YcEW hashed:exp 64:=if hashed:bool then panLang.Const(n2w 32)else Var Local(strlit "klen").
Definition YcEX hashed:exp 64:=if hashed:bool then panLang.Const(n2w 64)else Panop Mul[panLang.Const(n2w 2);Var Local(strlit "klen")].
Definition YcEY hashed key src:prog 64:=DecCall key One(strlit "alloc")[YcEX hashed] (Seq(YcEU src(YcEW hashed)(Var Local key)) (panLang.Return(panLang.RStruct[Var Local key;YcEX hashed]))).
Definition key_words hashed(n:word64):=if hashed:bool then 32 else w2n n.
Lemma YcEZ {F} (s:state 64 F)hashed n:Ya s(strlit "klen")n ->eval s(YcEW hashed)=Some(ValWord(n2w(key_words hashed n))) /\eval s(YcEX hashed)=Some(ValWord(n2w(2*key_words hashed n))).
Proof.
intros L;destruct hashed;[split;reflexivity|]. cbn[key_words YcEW YcEX eval extra.OPT_MMAP];rewrite n2w_w2n,L.
split;[reflexivity|cbn[ValWord andb list.EVERY forallb List.map pan_op option_map option.OPTION_BIND];rewrite L;change(Some(ValWord(n2w 2*n)%w)=Some(ValWord(n2w(2*w2n n))));rewrite<-word_mul_n2w,n2w_w2n;reflexivity].
Qed.
Definition YcEa {F} (s:state 64 F)hp(bytes:N) (ret:panSem.v 64):=let n:=n2w bytes:word64 in let next:=Yac hp n in ret=panSem.RStruct[ValWord hp;ValWord n] /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord next) /\ w2n next<=w2n Yy/\YzV s hp n(w2n next).
Theorem YcEb {F} (s t:state 64 F)hp n hashed key src ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->evaluate(YcEY hashed key src,s)=(Some(panSem.Return ret),t) ->YcEa t hp(2*key_words hashed n)ret.
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in*;set(bytes:=2*count)in*.
destruct(YcEZ s hashed n L)as(_&Size);destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u&Args&Look&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as<-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yey in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(Yd8 _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&Room&Cap& -> &_&G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp/\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&Le);destruct(YcEZ entry hashed n Le)as(Count&_).
destruct(YaG(YcEU src(YcEW hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y&Call&End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
destruct(YcEV entry y src _(Var Local key)(n2w count)hp(w2n(Yac hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as(Slice&Gl&Loc).
assert(YK:Ya y key hp)by(unfold Ya;rewrite Loc;exact K).
assert(YL:Ya y(strlit "klen")n)by(unfold Ya;rewrite Loc;exact Le).
destruct(YcEZ y hashed n YL)as(_&Bytes).
rewrite evaluate_eqn in End;cbn[evaluate_body eval extra.OPT_MMAP]in End;rewrite YK,Bytes in End.
cbn[option.OPTION_BIND]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
unfold YcEa;fold count bytes;split;[reflexivity|split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w bytes))));rewrite Gl;change(globals entry)with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|split;[exact Cap|rewrite W in Slice;exact Slice]]].
Qed.
End QOx.
Module QPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaC QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import QaN.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qa4.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAT Qbe Qad QaB.
Import QOx ProtectedGlobal Qa4.
Definition YcEc:=match Yh guestFn_mpt_nibble_key with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition YcEd:prog 64:=panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "key");Var Local(strlit "klen");Var Global(strlit "mpt_hash_scratch")].
Definition YcEe:=YcEY true(strlit "nb")(Var Global(strlit "mpt_hash_scratch")).
Definition YcEf:=YcEY false(strlit "nb2")(Var Local(strlit "key")).
Example key_conversion_cases:Yh guestFn_mpt_nibble_key=Seq(If YcEc(Seq YcEd YcEe)panLang.Skip)YcEf.
Proof. reflexivity. Qed.
Lemma YcEg {F} (s t:state 64 F)mode k src:evaluate(YcEY mode k src,s)<>(None,t).
Proof.
intro Run;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&_&_&Tail&_).
destruct(Ya5 _ _ _ _ Tail)as(y&Call&R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval y _)as[w|];[destruct(_<=?_)|];discriminate.
Qed.
Example key_hash_preserves_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)YcEd=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcEh {F} (s t:state 64 F)hp n ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->exists hashed,w2n hp+2*key_words hashed n<=w2n(Yac hp(n2w(2*key_words hashed n))) /\ YcEa t hp(2*key_words hashed n)ret/\exists cond,eval s YcEc=Some(ValWord cond) /\hashed=negb(bool_decide(cond=n2w 0)).
Proof.
intros Code Hp Lim N Fit Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YcEc)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq YcEd YcEe,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya5 _ _ _ _ Secure)as(z&Hash&Rest);exfalso;exact(YcEg z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaG YcEd _ s t ret eq_refl Secure)as(z&Hash&Enc).
pose proof(YbU _ _(YbM _ 16)YcEd key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybg _ YcEd eq_refl s z None Hash Logic.I);exact N).
pose proof(YcEb z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Data.
exists true;split;[destruct Data as(_&_&_&A&_);exact A|split;[exact Data|exists cond;auto]].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YcEb s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Data.
exists false;split;[destruct Data as(_&_&_&A&_);cbn[key_words]in A;rewrite w2n_n2w,(N.mod_small(2*w2n n))in A by lia;exact A|split;[exact Data|exists cond;auto]].
Qed.
End QPA.
Module Qyu.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import Parameters.
Import alist.
Import QJ QU QgM.
Import Parameters.
Import QaQ.
Import extra.
Import Qa7 QyG QAT QVU.
Definition YcEi:exp 64:=LoadByte(Op Add[Var Local(strlit "key");Var Local(strlit "level")]).
Definition YcEj:=Dec(strlit "idx")One YcEi(YuC false).
Fixpoint index_declarations(p:prog 64):list(prog 64):=match p with|Dec k _ _ b=>if bool_decide(k=strlit "idx")then p::index_declarations b else index_declarations b|Seq a b|If _ a b=>index_declarations a++index_declarations b|While _ b|DecCall _ _ _ _ b=>index_declarations b|_=>[]end.
Lemma YcEk {F}(s:state 64 F)key level count node limit v:Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "node")node ->YzC s key count ->w2n level<count ->w2n node+176<=limit ->eval s YcEi=Some v ->YcDx(set_var(strlit "idx")v s)false limit.
Proof.
intros K L Nn Bytes Index Room Read.
destruct(Ybp6 s _(Bytes _ Index))as(i&Small&Scalar).
rewrite(n2w_w2n level)in Scalar.
unfold YcEi in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,L in Read.
change(eval s(LoadByte(panLang.Const(key+(level+n2w 0))%w))=Some v)in Read.
rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as<-.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn|].
split;[exact Room|exists(n2w i);split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite w2n_n2w,N.mod_small;[exact Small|change(i<18446744073709551616);lia].
Qed.
End Qyu.
Module QQe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import asm.
Import Qa6H QgS.
Definition YcEl:=Cmp Lower(Var Local(strlit "pl"))(Var Local(strlit "sl")):exp 64.
Definition YcEm:=If YcEl(Assign Local(strlit "res")(Var Local(strlit "node")))(YuC true).
Definition YcEn:=DecCall(strlit "pl")One(strlit "common_prefix_length")Yb1P YcEm.
Definition YcEo(p:prog 64):=match p with DecCall k _ f[panLang.Const w] (Seq(panLang.Store _(Var Local src))_)=>bool_decide(k=strlit "fr") &&bool_decide(f=strlit "scratch_alloc") &&bool_decide(w=n2w 40) &&bool_decide(src=strlit "top")|_=>false end.
Example delete_extension_route:unique_route[binding_tail;conditional_no]YcEo YcEn(YuC true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcEp {F}(start s:state 64 F)key level len seg sl:code start=Yi ->reached QG.entry_call start(YuC true)s ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->w2n level<=w2n len ->w2n level+w2n sl<=w2n len.
Proof.
intros C At K Le L Seg Sl Cap.
destruct(YeX _ _ _ _ _ _ delete_extension_route C At)as(st&Site&Path).
pose proof(YN _ _ C _ _ Site)as Cs.
destruct Path as(q&u& [= <-] &B&q2&fin& [= <-] &Cond&_& <-).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ delete_extension_route Cs B)as(pc&ls&rt&val&z&Enter&Exec& ->).
inversion Cond;subst.
match goal with G:eval _ YcEl=Some(ValWord ?b),H:(if negb _ then _ else _)=_|- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
unfold Ya in K,Le,L,Seg,Sl;cbn[set_var set_locals locals]in K,Le,L,Seg,Sl;rewrite FLOOKUP_UPDATE in K,Le,L,Seg,Sl.
destruct(Yb1Q st z pc ls rt val seg sl key level len Cs Seg Sl K Le L Enter Exec)as(pl& -> &Wsl&Wlen).
rewrite word_sub_w2n in Wlen by(apply WORD_LS;lia).
change(Ya st(strlit "sl")sl)in Sl.
match goal with G:eval _ YcEl=_|- _=>rename G into Guard end.
unfold YcEl in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite !FLOOKUP_UPDATE in Guard.
change((match FLOOKUP(locals st)(strlit "sl")with Some(panSem.Val(panSem.Word y))=>Some(ValWord(if(pl<+y)%w then n2w 1 else n2w 0))|_=>None end)=Some(ValWord w))in Guard.
rewrite Sl in Guard;change(Some(ValWord(if(pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord w))in Guard;rewrite word_lo_w2n in Guard;destruct(N.ltb_spec(w2n pl)(w2n sl));[injection Guard as<-;discriminate Side|lia].
Qed.
End QQe.
Module Qyw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qyu QaW QcT Quu QAT.
Definition YcEq(p:prog 64):=match p with Dec k _(LoadByte _) (DecCall fr _ f _ _)=>bool_decide(k=strlit "idx") &&bool_decide(fr=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Definition YcEr:=Eval vm_compute in hd panLang.Skip(Ye1(YjT YcEq)QG.entry_call).
Example delete_terminal_route:unique_route[conditional_no]YcEq YcEr YcEj.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcEs {F}(start s:state 64 F)level len:code start=Yi ->reached QG.entry_call start YcEj s ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->w2n level<=w2n len ->w2n level<w2n len.
Proof.
intros C At Lv Kl Cap;destruct(YeX _ _ _ _ _ _ delete_terminal_route C At)as(st&Site&q&u& [= <-] &Edge&_& <-).
inversion Edge;subst.
match goal with H:(if negb(bool_decide(?b=n2w 0))then _ else _)=_|- _=>destruct(negb(bool_decide(b=n2w 0)))eqn:Side in H;[discriminate H|]end.
pose proof(Yb1Y _ _ _ _ _ Lv Kl)as G.
match goal with H:eval _(Cmp _ _ _)=Some(ValWord _) |- _=>rewrite G in H;destruct(bool_decide(level=len))eqn:Same;[injection H as<-;discriminate Side|]end.
assert(level<>len)by(intro Eq;subst;rewrite bool_decide_eq_true_2 in Same by reflexivity;discriminate).
assert(w2n level<>w2n len)by(intro Eq;apply H;rewrite<-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity).
lia.
Qed.
End Qyw.
Module QKc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QaZ QgS QLZ QaC QaN QbC Qdo QU.
Definition YcEt {F}(p:prog 64):=forall(s t:state 64 F)level sl,Ya s(strlit "level")level ->Ya s(strlit "sl")sl ->evaluate(p,s)=(None,t) ->Ya t(strlit "level")(level+sl)%w.
Lemma YcEu {F} p q:framed(strlit "level")p=true ->framed(strlit "sl")p=true -> @YcEt F q ->@YcEt F(Seq p q).
Proof.
intros Fl Fs Next s t level sl L S E;destruct(Ya5 _ _ _ _ E)as(mid&First&Tail).
apply(Next mid t level sl);[unfold Ya;rewrite(Ybg _ _ Fl _ _ _ First I);exact L|unfold Ya;rewrite(Ybg _ _ Fs _ _ _ First I);exact S|exact Tail].
Qed.
Lemma YcEv {F}:@YcEt F(Yb8t(Yb96 true)).
Proof.
let p:=eval hnf in(Yb8t(Yb96 true))in change(@YcEt F p).
repeat first[apply YcEu;[reflexivity|reflexivity|]].
intros s t level sl L S E;destruct(Ya5 _ _ _ _ E)as(mid&Step&End).
destruct(Yc5 _ _ _ _ Step)as(v&Read& ->).
cbn[eval OPT_MMAP]in Read;rewrite L,S in Read.
change(Some(ValWord(level+(sl+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
unfold Ya;lazymatch type of End with evaluate(?p,_)=_=>rewrite(Ybg(strlit "level")p eq_refl _ _ _ End I)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcEw {F}:@YcEt F(YuC true).
Proof.
intros s t level sl L S E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u&_&_&_&Run& ->).
apply YcJ;[discriminate|].
lazymatch type of Run with evaluate(_,?en)=_=>apply(YcEv en u level sl)end;try exact Run;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem YcEx {F}(s t:state 64 F)level:Ya s(strlit "level")level ->evaluate(YuC false,s)=(None,t) ->Ya t(strlit "level")(level+n2w 1)%w.
Proof.
intros L E;pose proof(YhI(strlit "level")(YuC false)1 eq_refl s level L)as Step.
now rewrite E in Step.
Qed.
End QKc.
Module QQn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qxe Qbg QaC Qk6.
Definition YcEy {F}(start:state 64 F)keys(p:prog 64):=forall s t key len level,reached QG.entry_call start p s ->Qxe.word_locals keys s ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->evaluate(p,s)=(None,t) ->exists j,Ya t(strlit "level")j/\w2n j<=w2n len.
Lemma YcEz {F}(start:state 64 F)keys p:framed(strlit "level")p=true ->YcEy start keys p.
Proof. intros Ok s t key len level At Words K L Lv B E;exists level;split;[unfold Ya;rewrite(Ybg _ _ Ok _ _ _ E I);exact Lv|exact B]. Qed.
Lemma cursor_seq {F}(start:state 64 F)keys a b:forallb(fun k=>framed k a)(strlit "key"::strlit "klen"::keys)=true ->YcEy start keys a ->YcEy start keys b ->YcEy start keys(Seq a b).
Proof.
intros Fr A B s t key len level At W K L Lv Room E;cbn[forallb]in Fr;apply Bool.andb_true_iff in Fr as(Fk&Fr);apply Bool.andb_true_iff in Fr as(Fl&Fw).
destruct(Ya5 _ _ _ _ E)as(u&First&Last).
destruct(A s u key len level(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))W K L Lv Room First)as(j&J&Cap).
eapply(B u t key len j);[eapply reached_child;[exact At|apply seq_right_run;exact First]| | | |exact J|exact Cap|exact Last].
- intros k In;destruct(W k In)as(v&V);exists v;unfold Ya;rewrite(Ybg k a(proj1(List.forallb_forall _ _)Fw k In)_ _ _ First I);exact V.
- unfold Ya;rewrite(Ybg _ _ Fk _ _ _ First I);exact K.
- unfold Ya;rewrite(Ybg _ _ Fl _ _ _ First I);exact L.
Qed.
Lemma YcF0 {F}(start:state 64 F)keys g a b:YcEy start keys a ->YcEy start keys b ->YcEy start keys(If g a b).
Proof.
intros A B s t key len level At W K L Lv Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as Ch;destruct(negb _); [exact(A _ _ _ _ _ Ch W K L Lv Room E)|exact(B _ _ _ _ _ Ch W K L Lv Room E)].
Qed.
Definition YcF1 k:=k<>strlit "key" /\k<>strlit "klen" /\k<>strlit "level".
Lemma YcF2 {F}(start:state 64 F)keys k e p:YcF1 k -> (forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YcEy start(k::keys)p ->YcEy start keys(Dec k One e p).
Proof.
intros(Dk&Dl&Dj)Scalar Next s t key len level At W K L Lv Cap E.
destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&u&Read&Ch&Run& ->).
destruct(Scalar s v Read)as(w& ->).
destruct(Next _ _ key len level Ch(YbDI keys s k w W) (Yat _ _ _ _ _ Dk K)(Yat _ _ _ _ _ Dl L)(Yat _ _ _ _ _ Dj Lv)Cap Run)as(j&J&Bound).
exists j;split;[exact(YcJ s u k _ _ Dj J)|exact Bound].
Qed.
Lemma YcF3 {F}(start:state 64 F)keys k f args p:YcF1 k ->YcEy start(k::keys)p ->YcEy start keys(DecCall k One f args p).
Proof.
intros(Dk&Dl&Dj)Next s t key len level At W K L Lv Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Test;[|discriminate E];apply Bool.andb_true_iff in Test as(Sh&Rt);apply bool_decide_spec in Sh,Rt.
destruct(evaluate(p,_))as[o u]eqn:Tail;injection E as -> <-.
assert(Enter:QJ.entry_call s f args pc ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run Sh Rt))as Ch.
destruct(YfI _ Sh)as(w& ->);set(saved:=set_locals(locals s)z)in*.
destruct(Next _ _ key len level Ch(YbDI keys saved k w W) (Yat saved _ _ _ _ Dk K)(Yat saved _ _ _ _ Dl L)(Yat saved _ _ _ _ Dj Lv)Cap Tail)as(j&J&Bound).
exists j;split;[exact(YcJ s u k _ _ Dj J)|exact Bound].
Qed.
End QQn.
Module Qvb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QB7 Qhw QsH QaM QJ QN QU QT Qam QaK Qap Qa7 Qaa QaO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcF4 {F} (caller:state 64 F):=caller_path Y5p YapW caller.
Lemma YcF5 {F} fields(caller s:state 64 F)rec(child:word 64):FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child -> (forall off key,List.In(off,key)fields ->off<104/\exists w,Ya s key w) ->YcF4 caller(fill_resume fields)s ->globals caller=globals s/\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
revert s;induction fields as[|[off key]fields IH];intros s Rec Sep Keys P.
- pose proof(Yb4n Y5p YapW caller s eq_refl P)as ->;auto.
- destruct(Yb4m Y5p YapW caller s(Store(YfP(strlit "cur_cont")off) (Var Local key)) (fill_resume fields)eq_refl P)as(u&Put&Tail).
destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YbT s u _(Var Local key)_ w(YdQ _ _ _ _ Rec)W Put)as(_&_&Other).
destruct(Ybr _ _ _ _ Put)as(L&G).
destruct(IH u ltac:(rewrite G;exact Rec)Sep ltac:(intros i k I;destruct(Keys i k(or_intror I))as[B[v V]];split;[exact B|exists v;unfold Ya;rewrite L;exact V])Tail)as[Global Mem].
split;[exact(eq_trans Global G)|intros a Hi;rewrite Mem by exact Hi;apply Other].
intro Eq;subst a;rewrite Yq in Hi by(pose proof(w2n_lt child);lia);lia.
Qed.
Lemma YcF6 {F} (caller s:state 64 F)q:YcF4 caller(Seq panLang.Skip q)s ->YcF4 caller q s.
Proof.
intro P;destruct(Yb4m Y5p YapW caller s panLang.Skip q eq_refl P)as(u&E&Rest).
rewrite evaluate_eqn in E;injection E as<-;exact Rest.
Qed.
Lemma YcF7 {F} (caller s:state 64 F)k sh f args q:YcF4 caller(DecCall k sh f args q)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\ YcF4 caller q(set_var k v(set_locals(locals s)mid)).
Proof. intros P;inversion P;subst;try discriminate;eauto 10. Qed.
Lemma return_state {F} (s t:state 64 F)e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)in|- *;[destruct(_<=?_)|];congruence. Qed.
Lemma YcF8 {F} (caller s:state 64 F)rec(child:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->Yiz s(strlit "csnap"::YfL) ->YcF4 caller YnP s ->globals caller=globals s/\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
intros C Rec Sep Keys P.
pose proof(YcF6 caller s _(YcF6 caller s _ P))as Snap.
destruct(YcF7 caller s(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YII)Snap)as(pc&ls&rt&v&mid& (vs&Args&Look&Clock) &Run&Sh&Path).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as<- <- <-.
pose proof(return_state _ _ _ _ Run)as End;subst mid.
destruct v as[[w]|fs|ty fs];try discriminate Sh.
match type of Path with YcF4 _ _ ?st=>set(u:=st)in*end.
refine(YcF5 YII caller u rec child Rec Sep _ Path).
intros off key In;cbn[YII List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|-exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfL List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qvb.
Module QvA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QPA QIh Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition setter_body:=Yh guestFn_mpt_set.
Definition Y49:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0)].
Definition YzH:prog 64:=panLang.Call(Some(Some(Local,strlit "root"),None))(strlit "_mpt_delete_node")Y49.
Definition YcF9 f(p:prog 64):=match p with panLang.Call _ n _=>bool_decide(n=f)|_=>false end.
Definition YcFA:=[binding_tail;declaration_tail;seq_first;conditional_yes].
Example delete_arm_origin:unique_route YcFA(YcF9(strlit "_mpt_delete_node"))setter_body YzH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcFB {F}(s:state 64 F):=exists hp n,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy/\ Ya s(strlit "klen")n/\2*w2n n+4<dimword 64.
Definition YcFC {F}(s:state 64 F):=exists key len floor,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) /\YzV s key len floor/\floor<=w2n Yy.
Theorem YcFD {F}(start s:state 64 F):code start=Yi ->(forall st,reached QG.entry_call start setter_body st ->YcFB st) ->reached QG.entry_call start YzH s ->YcFC s.
Proof.
intros C Input At.
destruct(YeX _ _ _ _ _ _ delete_arm_origin C At)as(st&Site&Path).
destruct(Input st Site)as(hp&n&Hp&Lim&K&Fit).
pose proof(YN _ _ C _ _ Site)as Cs.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &Decl&p3&st3& [= <-] &SeqEdge&p4&st4& [= <-] &Cond&_& <-).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ delete_arm_origin Cs Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m"))as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcEh entry z hp n val Cs Hp Lim En Fit Exec)as(mode&_&Eq&_).
destruct Eq as(-> &_&Cap&Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:try match goal with H: (if ?b then _ else _)=_|- _=>destruct b in H;[|discriminate H]end.
all:eexists;eexists;eexists;split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End QvA.
Module QNL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcT Qdk QaW Qav Qaq.
Definition invokes_name f(p:prog 64):=match p with panLang.Call _ n _|DecCall _ _ n _ _=>bool_decide(n=f)|_=>false end.
Definition YcFE marker f site:=YBi marker Ymx(fun n=>bool_decide(n=f)) /\ excludes_site(Yiw marker Ymx)(fun _=>true)QG.entry_call=true/\ marker QG.entry_call=false/\Ye1(invokes_name f)QG.entry_call=[site].
Lemma YcFF {F} marker f site body(start en:state 64 F):YcFE marker f site ->marker body=true ->code start=Yi ->reached QG.entry_call start body en ->exists caller args ls rt,reached QG.entry_call start site caller/\ YJ site f args/\QJ.entry_call caller f args body ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros((D&Parents) &Allowed&Off&Sites)Mark C At.
destruct(Ygm _ _ _ D Parents QG.entry_call start en body C Allowed Off At Mark)as(p&s&Seen&_& [Bad|(n&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc7 _ _ _ _ _ C Seen Inv)as Only;rewrite Sites in Only;destruct Only as[<-|[]];eauto 8.
Qed.
Definition Y9R:=Yh guestFn__mpt_delete_node.
Definition YcFG:=match Y9R with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition YcFH:=[binding_tail;declaration_tail;declaration_tail;seq_first].
Definition YcFI:=YLk YcFH(invokes_name(strlit "_mpt_delete_node_body")).
Definition YcFJ(p:prog 64):=match p with Dec a _ _(Dec b _ _(Dec c _ _(Seq(While _ _)_)))=>bool_decide(a=strlit "top") &&bool_decide(b=strlit "res") &&bool_decide(c=strlit "go")|_=>false end.
Definition YcFK:=match Yh guestFn_mpt_set with DecCall _ _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Example wrapper_single_call:YcFE YcFI(strlit "_mpt_delete_node")YcFK.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_single_call:YcFE YcFJ(strlit "_mpt_delete_node_body")YcFG.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_call_route:unique_route YcFH(invokes_name(strlit "_mpt_delete_node_body"))Y9R YcFG.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QNL.
Module Qpt.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QIh Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qvb QvA QNL.
Definition YcFL {F}(s:state 64 F):=exists key len floor,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")(n2w 0) /\YzV s key len floor/\floor<=w2n Yy.
Definition YPB:=List.map(fun k=>(strlit k,One))["node";"key";"klen";"level"].
Example delete_wrapper_decl:FLOOKUP Yi(strlit "_mpt_delete_node")=Some(YPB,(Y9R,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcFM {F}(s:state 64 F)ls rt:code s=Yi ->YcFC s ->QJ.entry_call s(strlit "_mpt_delete_node")Y49 Y9R ls rt ->YcFL(set_locals ls(dec_clock s)).
Proof.
intros C(key&len&floor&Pair&Slice) (vs&Args&Look&Tick).
cbn[Y49 OPT_MMAP eval]in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root"))as[v|];[|discriminate Args].
change(Some[v;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.
Theorem YcFN {F}(start en:state 64 F):code start=Yi -> (forall s,reached QG.entry_call start YzH s ->YcFC s) ->reached QG.entry_call start Y9R en ->YcFL en.
Proof.
intros C Enc At;destruct(YcFF _ _ _ Y9R start en wrapper_single_call eq_refl C At)as(s&args&ls&rt&Site& (_&A) &Enter& ->).
change(Y49=args)in A;subst args.
exact(YcFM s ls rt(YN _ _ C _ _ Site)(Enc s Site)Enter).
Qed.
Lemma YcFO {F}(s t:state 64 F):code s=Yi ->YcFL s ->follows_route YcFH Y9R s YcFG t ->YcFL t.
Proof.
intros C(key&len&floor&K&L&Le&Slice)Path.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &D1&p3&st3& [= <-] &D2&p4&st4& [= <-] &SeqEdge&_& <-).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:exists key,len,floor;split;[|split;[|split]];try exact Slice;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qpt.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB QeZ Qfn Qy7 Qdq QmJ.
Definition tx_rows:list record_table:=[Build_record_table 8 20 24 32;Build_record_table 16 20 24 32;Build_record_table 24 52 56 32;Build_record_table 32 20 24 8;Build_record_table 40 52 56 8;Build_record_table 48 32 32 8;Build_record_table 56 20 24 8;Build_record_table 64 52 56 8].
Definition YcFP:prog 64:=Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))).
Definition YcFQ:=match tx_rows with[]=>YcFP|r::rs=>YboR(strlit "ts")r(fold_right(YboL(strlit "ts"))YcFP rs)end.
Example tx_initializer_shape:YbDs=Seq(panLang.Store(YRF(strlit "ts")(n2w 0))(Var Global(strlit "bs")))YcFQ.
Proof. reflexivity. Qed.
Lemma YcFR {F}:@YboM F(strlit "ts")72[]YcFP.
Proof.
intros s t base hp ret M Ts Ptr Al Low Base Limit Run.
destruct(YaG(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))_ s t ret eq_refl Run)as(u&A&B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _<-.
exists hp;split;[change(FLOOKUP((globals s)|+(strlit "journal_n",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord hp));rewrite FLOOKUP_UPDATE;exact Ptr|].
split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]].
Qed.
Theorem YcFS {F}:@YboM F(strlit "ts")72 tx_rows YcFQ.
Proof.
assert(C:plan_fields_ok 72 tx_rows=true)by(vm_compute;reflexivity).
unfold tx_rows,YcFQ;cbv iota beta zeta.
apply YboT;[now left|vm_compute;reflexivity|exact(YjB 72 tx_rows C)|exact(proj1(proj2(proj2(YboU _ _ _ C))))|].
apply YboV;[now left|vm_compute;reflexivity|apply YcFR].
Qed.
End Qa0.
Module QaKc.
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
Import QN QT Qax QQ QaQ Qad Qbt QiF Qef QaO Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qcq QaT QaB Qam QeZ Qag Qfn Qy7 Qdq Qa0 QmJ QaO.
Import Parameters.
Theorem YcFT {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->sourceBase<=w2n hp<=w2n Yy ->evaluate(Yh guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\exists stop,Yn t stop/\aligned 3 stop/\w2n hp+72<=w2n stop<=w2n Yy/\ records_in_order t hp(Yac hp(n2w 72))stop tx_rows.
Proof.
intros M Ptr[Low Fit]E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first YbDs,s)=(Some(panSem.Return ret),t))in E.
destruct(YaG first YbDs s t ret eq_refl E)as(u&Allocate&Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)])as[[pc[ls sh]]|]eqn:L;[|discriminate Allocate];destruct(clock s=?0)in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _)in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _)in Allocate;[injection Allocate as<-|discriminate Allocate].
rewrite(proj1 M)in L;destruct(Yed _ _ _ _ _ _ _ _ Yey L)as(w&Args&Arg& ->).
injection Args as<-.
destruct(Yd8(set_locals ls(dec_clock s))z(n2w 72)v(proj1 M)Arg Call)as(base&At&Room&Limit& -> &Mem&Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At.
unfold Yn in Ptr;rewrite Ptr in At;injection At as<-;specialize(Room Fit).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Mb:mapped bound)by exact(YI _(set_locals ls(dec_clock s))_ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp))by(unfold bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Heap:Yn bound(Yac hp(n2w 72))).
{ unfold Yn,bound;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 72))));rewrite Glob,FLOOKUP_UPDATE;reflexivity. }
assert(A:aligned 3(Yac hp(n2w 72)))by apply aligned_align.
change(w2n(n2w 72:word 64))with 72 in Room.
assert(Binding:FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp)).
{ rewrite(Yao(strlit "ts")YVF(YboO _(or_introl eq_refl)) (YbDs,bound) (proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Finish);exact Ts. }
split;[exact Binding|].
rewrite tx_initializer_shape in Finish.
destruct(Yc4 _ _ _ _ _ _ Finish)as(mid&Store&Tail).
destruct(Ybr _ _ _ _ Store)as(_&G).
unfold Yn in Heap.
destruct(YcFS mid t hp(Yac hp(n2w 72))ret(YI _ _ _ _ Store Mb)ltac:(rewrite G;exact Ts)ltac:(unfold Yn;rewrite G;exact Heap)A ltac:(lia)Room Limit Tail)as(stop&H&Al&End&Rows&_).
exists stop;split;[exact H|split;[exact Al|split;[lia|exact Rows]]].
Qed.
  End QaKc.
Module QMe.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc Qaq QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qaq Qav QQm.
Import alignment.
Import QaT QvA Qdk QcT Qa7l.
Definition setter_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key")|_=>false end.
Example setter_writers_exclusion:forallb(YaD setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_init_exclusion:forallb(YaD setter_site Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcFU {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->setter_site p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR setter_site Ykd setter_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel setter_site setter_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Example setter_call_origins:YBi(QaX.YLk YcFA(YcF9(strlit "_mpt_delete_node")))Ymx(fun f=>bool_decide(f=strlit "mpt_set")).
Proof. vm_compute;split;reflexivity. Qed.
Example setters_are_statements:forallb(YaD(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcFV {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->YcFB st.
Proof.
intros M Base Site;destruct(YcFU start st setter_body M Base eq_refl Site)as(hp&Hp&Low&High&Al).
destruct setter_call_origins as(D&Parents).
destruct(Ygm _ _ _ D Parents QG.entry_call start st setter_body(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&Seen&_& [Bad|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(YaR _ _ setters_are_statements QG.entry_call start p u(proj1 M)eq_refl Seen)as No.
destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->].
- match type of Seen with reached _ _(panLang.Call ?kind _ ?args)_=>destruct(YbGw start u kind args setter_body ls rt(proj1 M)Seen Enter)as(n&K&Bound)end.
exists hp,n;split;[exact Hp|split;[exact High|split;[exact K|change(2*w2n n+4<18446744073709551616);lia]]].
- discriminate No.
Qed.
Theorem YcFW {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YzH s ->YcFC s.
Proof. intros M B;apply(YcFD start s(proj1 M));intros;now apply(YcFV start). Qed.
End QMe.
Module QpD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaq QNL Qpt QMe QQ.
Import Parameters.
Lemma YcFX {F}(s:state 64 F)args ls rt:YJ YcFG(strlit "_mpt_delete_node_body")args ->code s=Yi ->YcFL s ->QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yh guestFn__mpt_delete_node_body)ls rt ->YcFL(set_locals ls(dec_clock s)).
Proof.
intros(_& <-)C(key&len&floor&K&L&Lv&Slice) (vs&Args&Look&Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
destruct(FLOOKUP(locals s)(strlit "node"))as[node|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists key,len,floor;unfold Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.
Theorem YcFY {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->YcFL en.
Proof.
intros M Base At.
destruct(YcFF _ _ _(Yh guestFn__mpt_delete_node_body)start en body_single_call eq_refl(proj1 M)At)as(s&args&ls&rt&Site&Call&Enter& ->).
destruct(YeX _ _ _ _ _ _ body_call_route(proj1 M)Site)as(w&Wrapper&Route).
pose proof(YcFN start w(proj1 M) (fun s=>YcFW start s M Base)Wrapper)as Key.
exact(YcFX _ _ _ _ Call(YN _ _(proj1 M)_ _ Site) (YcFO _ _(YN _ _(proj1 M)_ _ Wrapper)Key Route)Enter).
Qed.
End QpD.
Module QQP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbg QaC QgS Qyu QQe Qyw QKc.
Import lemmas.
Import QdH Qnm Qdd Qaa QQn Qlv QoR.
Import Parameters.
Lemma YcFZ {F}(start:state 64 F)keys:code start=Yi ->List.In(strlit "seg")keys ->List.In(strlit "sl")keys ->YcEy start keys(YuC true).
Proof.
intros C Is Il s t key len level At W K L Lv Cap E;destruct(W _ Is)as(seg&S);destruct(W _ Il)as(sl&Sl).
pose proof(YcEp start s key level len seg sl C At K Lv L S Sl Cap)as Fits.
exists(level+sl)%w;split;[exact(YcEw s t level sl Lv Sl E)|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[exact Fits|pose proof(w2n_lt len);lia].
Qed.
Lemma YcFa {F}(start:state 64 F)keys:code start=Yi ->YcEy start keys YcEj.
Proof.
intros C s t key len level At W K L Lv Cap E.
pose proof(YcEs start s level len C At Lv L Cap)as Fit.
destruct(Yd3 _ _ _ _ _ _ E)as(v&u&Read&Run& ->).
exists(level+n2w 1)%w;split.
- apply(YcJ s u(strlit "idx")(strlit "level")_ ltac:(discriminate));exact(YcEx _ u level(Yat s(strlit "idx")v(strlit "level")level ltac:(discriminate)Lv)Run).
- rewrite Yq by(pose proof(w2n_lt len);lia);lia.
Qed.
Theorem YcFb {F}(start:state 64 F):code start=Yi ->YcEy start[]YiF.
Proof.
intros C;unfold YiF,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[apply YcEz;reflexivity|apply YcFZ;[exact C|cbn;tauto|cbn;tauto] |apply YcFa;exact C|apply cursor_seq;[reflexivity| |] |apply YcF0|apply YcF2;[unfold YcF1;repeat split;discriminate|intros;eapply YgT;eassumption|] |apply YcF3;[unfold YcF1;repeat split;discriminate|]].
Qed.
End QQP.
Module QaKd.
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
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Fixpoint allocation_prefix(xs:list(mlstring*N))(tail:prog 64):prog 64:=match xs with[]=>tail|(key,n)::more=>Seq(Ymm key n)(allocation_prefix more tail)end.
Fixpoint allocation_result(xs:list(mlstring*N))(hp:word 64)(gs:fmap varname(v 64)):word 64*fmap varname(v 64):=match xs with[]=>(hp,gs) |(key,n)::more=>let next:=Yac hp(n2w n)in allocation_result more next((gs|+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp))end.
Definition YcFc(x:mlstring*N):=negb(bool_decide(fst x=strlit "heap_ptr")) && (snd x<? dimword 64).
Theorem YcFd {F} xs tail(s t:state 64 F)hp ret:List.forallb YcFc xs=true ->code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(allocation_prefix xs tail,s)=(Some(panSem.Return ret),t) ->let '(last,gs):=allocation_result xs hp(globals s)in exists u,globals u=gs/\Yn u last/\w2n hp<=w2n last<=w2n Yy/\code u=Yi/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction xs as[|[key n]xs IH];intros s hp Valid C H Hi E.
- cbn[allocation_result];exists s;repeat apply conj;assumption||reflexivity.
- cbn[List.forallb]in Valid;apply andb_true_iff in Valid as(A&More).
unfold YcFc in A;apply andb_true_iff in A as(K&Nn);apply Bool.negb_true_iff in K;apply N.ltb_lt in Nn.
assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst key;discriminate K);change(n<dimword 64)in Nn.
destruct(YaG(Ymm key n) (allocation_prefix xs tail)s t ret eq_refl E)as(b&Alloc&Rest).
destruct(Ytu s b key n hp C H Hi Nn Alloc)as(Room&High&Al&G).
set(next:=Yac hp(n2w n))in*.
assert(Hb:Yn b next).
{ unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
pose proof(IH b next More(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Hb High Rest)as Suf.
cbn[allocation_result];fold next;rewrite<-G;destruct(allocation_result xs next(globals b))as[last gs].
destruct Suf as(u&Gu&Ptr&Range&Code&End);exists u;repeat apply conj;assumption||lia.
Qed.
End QaKd.
Module QaKe.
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
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKd Qa4.
Definition YcFe:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32);(strlit "mpt_nib_scratch",64)].
Definition YcFf:=match Yh guestFn_mpt_init with Seq _(Seq _(Seq _(Seq _(Seq _ p))))=>p|_=>panLang.Skip end.
Definition YcFg:=Ymm(strlit "mpt_hash_scratch")40.
Definition YcFh:=Ymm(strlit "mpt_key_scratch")16.
Example mpt_init_phrases:Yh guestFn_mpt_init=allocation_prefix YcFe(Seq YcFg(Seq YcFh YcFf)).
Proof. reflexivity. Qed.
Theorem YcFi {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists out last,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\Yn t last/\ w2n hp<=w2n out/\w2n out+40<=w2n last<=w2n Yy.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcFd YcFe _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcFe hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaG YcFg _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ytu u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yac out(n2w 40))in*.
assert(Hb:Yn b after_hash)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaG YcFh _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ytu b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFf=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbU k _(YbM k 6)_ Q z t _ Cz End). }
exists out,(Yac after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yn;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaKe.
Module QkH.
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
Import QaKe QJ Qag QmQ Qav Qqp Qdc Qce QaS QbH Qaq Qak ProtectedGlobal QaM QaA.
Definition YD5:=discard "mpt_init" [].
Definition YGr:=match YGs with Seq _(Seq _ p)=>p|_=>panLang.Skip end.
Definition YsS(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "mpt_init")).
Definition YcFj(f:funname):=negb(bool_decide(f=strlit "main")).
Definition YcFk(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init")|_=>false end.
Example mpt_scratch_checks:List.forallb(entry_ok(strlit "mpt_hash_scratch")YsS)(functions guestAst)=true/\ keeps_key(strlit "mpt_hash_scratch")YsS YGr=true/\ List.forallb(YaD YcFk YcFj)(functions guestAst)=true/\ excludes_site YcFk YcFj YGr=true/\ check_marks[]YGr=true/\Yg8 YGr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcFl {F}(s t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YD5,s)=(None,t) ->exists out,w2n hp<=w2n out/\forall observer,List.forallb(YaD observer writer_family)(functions guestAst)=true ->forall p u,reached YGr t p u ->observer p=true ->FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\YaJ(w2n out+40)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YcFi(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out&last&Out&Last&Lo&End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_scratch_checks as(Closed&Safe&Ex&Pure&Marks&Writes).
split;[rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(Yom YGr _(w2n out+40)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaR _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End QkH.
Module Qd4.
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
Import QJ Qag QmQ Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QJ5.
Definition YcFm(p:prog 64):=transaction_array_mark p||match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_host_input")||bool_decide(f=strlit "nodedb_build")|_=>false end.
Definition YI1(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit["mem_init";"sha256_init";"keccak_init";"ssz_init";"alloc";"trap_with";"mpt_init";"memzero";"memcpy";"keccak256";"keccak_absorb_block";"keccak_f1600"]).
Example witness_observer_checked:List.forallb(YaD YcFm YI1)(functions guestAst)=true/\ List.forallb(YaD YcFm writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcFn {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcFm YI1 a=true ->YcFm p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 witness_observer_checked)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Definition YcC {F}(start:state 64 F):=List.fold_left(fun s p=>snd(evaluate(p,s)))[YgO;YnI;Yn3;mpt_ssz_start;YD5] (set_locals FEMPTY(dec_clock start)).
Theorem YcFo {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcFm p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcFn YgO _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcFn YnI _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcFn Yn3 _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcFn mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcFn YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFl d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcFm(proj2 witness_observer_checked)p u T5 Mark)as(Val&Span).
exists out;split;[|auto].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qd4.
Module QQY.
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
Import QT QN QcB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 QMe Qan QcB.
Example setter_scratch_checks:List.forallb(YaD setter_site YI1)(functions guestAst)=true/\ List.forallb(YaD setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcFp {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site setter_site YI1 a=true ->setter_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 setter_scratch_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcFq {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached QG.entry_call start p u ->Yb5 u YcZ YcY YG/\exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcFp YgO _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcFp YnI _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcFp Yn3 _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcFp mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcFp YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFl d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable setter_site(proj2 setter_scratch_checks)p u T5 Mark)as(Val&Span).
split;[exact(YbLQ entry a b c M0 Base Mem Sha Sponge p u T3)|exists out;split;[|auto]].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QQY.
Module QQ1.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Import alignment.
Import QaQ.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAT Qbe Qad QaB QOx QaKb Qvb.
Lemma YcFr {F} (s t:state 64 F)src size dest n dst floor:code s=Yi ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->evaluate(YcEU src size dest,s)=(None,t) ->Yeh s t(w2n dst)(2*w2n n).
Proof.
intros C N D Fit Room Limit Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&ret&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,D in Args;destruct(eval s src)as[v|]eqn:Read;[injection Args as<-|discriminate].
assert(Decl:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in Body end.
assert(Keys:Ya entry(strlit "out")dst/\Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out&Count);exact(proj2(YaGK entry z dst n ret Out Count Fit ltac:(lia)Body)).
Qed.
Theorem YcFs {F} (s t:state 64 F)hp n hashed key src ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->evaluate(YcEY hashed key src,s)=(Some(panSem.Return ret),t) ->Yeh s t(w2n hp)(2*key_words hashed n).
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n)in*;set(bytes:=2*count)in*.
destruct(YcEZ s hashed n L)as(_&Size);destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u&Args&Look&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Size in Args;injection Args as<-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh)))in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Yey in Look. destruct(_&&_)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(Yd8 _ _(n2w bytes)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&Room&Cap& -> &AllocMem&G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Keys:Ya entry key hp/\Ya entry(strlit "klen")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(K&Le);destruct(YcEZ entry hashed n Le)as(Count&_).
destruct(YaG(YcEU src(YcEW hashed)(Var Local key))_ entry u ret eq_refl Tail)as(y&Call&End).
assert(W:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
pose proof(YcFr entry y src _(Var Local key)(n2w count)hp(w2n(Yac hp(n2w bytes))) (eq_trans Cz C)Count K ltac:(rewrite W;unfold bytes in Bound;lia)ltac:(rewrite W;exact Room) (w2n_lt _)Call)as DiffMem.
apply return_state in End;subst u;intros a Outside;change(memory y a=memory s a);rewrite DiffMem.
- change(memory z a=memory s a);rewrite AllocMem;reflexivity.
- rewrite W;exact Outside.
Qed.
End QQ1.
Module QQ2.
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
Import QaN.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qa4.
Import QaM Qwt.
Import alignment.
Import QaQ Qfe.
Import HostMemory.
Import SourceSemantics.
Import list.
Import QAT Qbe Qad QaB.
Import ProtectedGlobal Qa4.
Import QPA QQ1 QaQ QVE QgF QcB Qfe.
Theorem YcFt {F}(s t:state 64 F)hp n ret st pad frontier out frame:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "klen")n ->2*w2n n+4<dimword 64 ->Yb5 s st pad frontier ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->w2n out+32<=dimword 64 ->(forall a,cells frame a ->w2n a+8<=w2n hp) ->YzR frame st pad out ->holds frame(memory s) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Code Hp Lim N Fit(St&Pad&As&Ap&Rst&Rpad)Output Room Protect HashOK Own Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YcEc)as[[[cond]| | ]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0)))eqn:Mode.
- destruct(evaluate(Seq YcEd YcEe,s))as[[r|]u]eqn:Secure.
2:{ destruct(Ya5 _ _ _ _ Secure)as(z&Hash&Rest);exfalso;exact(YcEg z u _ _ _ Rest). }
injection Run as -> ->;destruct(YaG YcEd _ s t ret eq_refl Secure)as(z&Hash&Enc).
pose proof(YbU _ _(YbM _ 16)YcEd key_hash_preserves_heap s z None Code Hash)as GH.
assert(K:Ya z(strlit "klen")n)by(unfold Ya;rewrite(Ybg _ YcEd eq_refl s z None Hash Logic.I);exact N).
assert(OwnZ:holds frame(memory z)).
{ apply(Ybng s z(Var Local(strlit "key"))(Var Local(strlit "klen"))(Var Global(strlit "mpt_hash_scratch"))st pad out n Code St Pad Output N As Ap ltac:(pose proof(w2n_lt pad);lia)ltac:(pose proof(w2n_lt frontier);lia)Room Hash);assumption. }
pose proof(YcFs z t hp n true(strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp)Lim K ltac:(discriminate)ltac:(vm_compute;reflexivity)Enc)as Diff.
apply(YbIs z t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact OwnZ].
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
pose proof(YcFs s t hp n false(strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate)Fit Run)as Diff.
apply(YbIs s t _ _ Diff frame);[intros a In(? & ?);specialize(Protect a In);lia|exact Own].
Qed.
End QQ2.
Module Q84.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT QlV.
Import lemmas.
Import asm.
Import alignment.
Import Qaa.
Definition YNd(key:word 64)(count:N):footprint:=fun a=>exists i,i<count/\a=byte_align(key+n2w i)%w.
Definition YcFu(domain:word 64->Prop)(endian:bool)(key:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=YNd key count;holds:=fun m=>forall i,i<count ->exists w,mem_load_byte m domain endian(key+n2w i)%w=Some w/\w2n w<16|}.
intros m m' Same Bytes i In;destruct(Bytes i In)as(w&Word&Small).
exists w;split;[unfold mem_load_byte;rewrite(Same _(ex_intro _ i(conj In eq_refl)));exact Word|exact Small].
Defined.
Theorem YcFv {F}(s t:state 64 F)p out key len floor writes:evaluate(p,s)=(out,t) ->YzV s key len floor ->Ywz writes(memory s)(memory t) ->YiR(YNd key(w2n len))writes ->YzV t key len floor.
Proof.
intros E(Fit&Bytes)Stores Sep;split;[exact Fit|].
pose proof(Y7K(YcFu(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Stores Sep Bytes)as Framed.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
intros i In;destruct(Framed i In)as(w&Word&Small);exists w;split;[unfold Yio;rewrite Dom,Be;exact Word|exact Small].
Qed.
Lemma YcFw(key len:word 64)floor a:w2n key+w2n len<=floor ->floor<dimword 64 ->YNd key(w2n len)a ->w2n a<floor.
Proof.
intros Fit Cap(i&B& ->);unfold byte_align;rewrite w2n_align;change(w2n(key+n2w i)%w/8*8<floor).
rewrite Yq by lia;pose proof(N.mul_div_le(w2n key+i)8 ltac:(lia));nia.
Qed.
End Q84.
Module QQB.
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
Import QT QU QN Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS QgX.
Import Parameters.
Import alist.
Import Qaa QaC QJ QU QgM.
Import Parameters.
Import QaQ.
Import extra.
Import Qa7 QkU Q84 QIh.
Theorem YcFx {F} ext(s t:state 64 F)fp sp parent:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->push_locals s ext ->evaluate(YuC ext,s)=(None,t) ->Ywz(fun a=>w2n fp<=w2n a)(memory s)(memory t).
Proof.
intros C Sp Fp Range Top Fields E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YAx in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yp9(n2w 40)sp)in*;specialize(Room Range);change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(Yb96 ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,Yb96 ext<>key ->Ya s key w ->Ya entry key w)by(intros key w Diff W;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W).
assert(Par:Ya entry YbB parent)by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]Fs];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct Fs as(seg&len&S&L);exists seg,len;split|destruct Fs as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(Yb97 ext entry u q parent Q Par Inputs Fill)as(ws& (_&_&_&Effect) &Off).
intros a Below;change(memory u a=memory s a);rewrite Effect.
assert(Old:memory entry a=memory s a)by(change(memory z a=memory s a);rewrite Mem;reflexivity).
clear Effect;rewrite Old;generalize(memory s a);induction Off as[|[i w]rest Bound Others IH];intros old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|];[|reflexivity].
subst a;cbn[fst]in Bound;rewrite Yq in Below by(pose proof(w2n_lt sp);lia);lia.
Qed.
Theorem YcFy {F} ext(s t:state 64 F)fp sp parent key len floor:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->push_locals s ext ->evaluate(YuC ext,s)=(None,t) ->floor<=w2n fp ->YzV s key len floor ->YzV t key len floor.
Proof.
intros C Sp Fp Order Top Inputs E Ceiling Slice.
eapply(YcFv s t _ _ key len floor _ E Slice(YcFx ext s t fp sp parent C Sp Fp Order Top Inputs E)).
intros a Read;pose proof(YcFw key len floor a(proj1 Slice)ltac:(pose proof(w2n_lt fp);lia)Read);lia.
Qed.
End QQB.
Module QaKf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QgX QkU QaC QU QQB QgS QLZ QyY Qsr QbC QaZ QaN.
Definition YcFz:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]).
Lemma YcG0 {F}(s:state 64 F)node idx v:Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->eval s YcFz=Some v ->v=ValWord(Ylm(memory s)node(w2n idx)).
Proof.
intros Nn Ix;set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(QyY.slot_address node(w2n idx)))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Nn,Ix.
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(QyY.slot_address node(w2n idx)))).
rewrite(proj1 WORD_ADD_0);replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(Ylm(memory s)node(w2n idx)));cbn[eval];rewrite A;unfold Ylm.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YcG1 {F}(s t:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(Yb8t(strlit "fr2"),s)=(None,t) ->Ya t(strlit "node")(Ylm(memory t)node(w2n idx)).
Proof.
intros Q Par Nn Ix Run.
destruct(Yb8u s q _ _ s t(Yb8y s q parent node idx Q Par Nn Ix)eq_refl Run)as(u&Loc&_&_&Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya5 _ _ _ _ Tail)as(m&Top&More);destruct(Ya5 _ _ _ _ More)as(z&AssignNode&Rest).
destruct(Yc5 _ _ _ _ Top)as(top&ReadTop& ->).
destruct(Yc5 _ _ _ _ AssignNode)as(v&Read& ->).
assert(N':Ya(set_var YbB top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
assert(I':Ya(set_var YbB top u)(strlit "idx")idx)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "idx")=Some(ValWord idx));rewrite Loc;exact Ix).
pose proof(YcG0 _ _ _ _ N' I' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(Yb8z p eq_refl st t Rest)as Obs;unfold Ya;rewrite(Ybg(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcG2 {F}(s t:state 64 F)node idx parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->w2n node+176<=w2n fp ->evaluate(YuC false,s)=(None,t) ->Ya t(strlit "node")(Ylm(memory s)node(w2n idx)).
Proof.
intros C Sp Fp Order Top Nn Ix I16 Room E.
assert(Fields:QgS.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YcFx false s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(QyY.slot_address node(w2n idx))<w2n fp).
{ unfold QyY.slot_address;rewrite Yq by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:Ylm(memory t)node(w2n idx)=Ylm(memory s)node(w2n idx))by(unfold Ylm;rewrite Frame by lia;reflexivity).
rewrite<-Cell.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YAx in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Space& -> &Mem&Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply YcJ;[discriminate|].
eapply(YcG1 entry u(Yp9(n2w 40)p)parent node idx);[| | | |exact Fill];unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Ix].
Qed.
End QaKf.
Module Q57.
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
Import Qap Qbe QaZ Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qwt.
Definition YcG3:list(word64*field_source):= [(n2w 0,field_literal(n2w 2));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0)); (n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "child"))].
Lemma YcG4 {F} (s t:state 64 F)base nib nlen child ret:Ya s(strlit "nd")base ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "child")child ->evaluate(YaAL guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->memory t base=panSem.Word(n2w 2) /\ memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)YcG3 ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as[H|H];try contradiction;injection H as E1 E2;subst off f;cbn[field_value];eauto;eexists;eassumption||reflexivity. }
pose proof(YbL5(strlit "nd")YcG3 s t base ret Base V Run)as W.
unfold Ya in*.
split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcG3 YbL3 field_value]in W;rewrite Nib,Nlen,Ch in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Import alignment.
Import SourceSemantics.
End Q57.
Module Q0W.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import QaT.
Definition YcG5(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")|_=>false end.
Example node_alloc_writers_exclusion:forallb(YaD YcG5 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example node_alloc_init_exclusion:forallb(YaD YcG5 Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YN3 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YcG5 p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR YcG5 Ykd node_alloc_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel YcG5 node_alloc_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End Q0W.
Module Qr9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QgX QU QQB QgS QyY Qsr QaKf.
Import Parameters.
Definition YfX(live:word 64->Prop)(x:word 64):=x=n2w 0 \/live x.
Definition YcG6(limit:N)(m:word 64->word_lab 64)(live:word 64->Prop):=forall node,live node ->let tag:=theWord(m node)in w2n node+32<=limit/\ (tag=n2w 2 ->w2n node+56<=limit/\YfX live(theWord(m(node+n2w 48)%w))) /\ (tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->w2n node+176<=limit/\ forall i,i<16 ->YfX live(Ylm m node i)).
Definition YcG7:=YcG6 scratchStart.
Lemma YcG8 m live lo hi:lo<=hi ->YcG6 lo m live ->YcG6 hi m live.
Proof.
intros Le Old node In;destruct(Old _ In)as(Header&Ext&Branch);split;[lia|split].
- intro Tag;destruct(Ext Tag)as(R&Ch);split;[lia|exact Ch].
- intros A B C;destruct(Branch A B C)as(R&Ch);split;[lia|exact Ch].
Qed.
Definition YcG9(m m':word 64->word_lab 64):=forall a,w2n a<scratchStart ->m' a=m a \/m' a=panSem.Word(n2w 0).
Lemma YcGA(m m':word 64->word_lab 64)live a:YcG9 m m' ->w2n a<scratchStart ->YfX live(theWord(m a)) ->YfX live(theWord(m' a)).
Proof. intros Changes Low Valid;destruct(Changes a Low)as[->| ->];[exact Valid|left;reflexivity]. Qed.
Lemma YcGB m m' live:YcG9 m m' ->YcG7 m live ->YcG7 m' live.
Proof.
intros Ch Old node In;destruct(Old node In)as(Room&Ext&Branch);split;[exact Room|].
destruct(Ch node ltac:(lia))as[Tag|Zero].
- rewrite Tag;split.
+intro E;destruct(Ext E)as(B&Child);split;[exact B|].
apply(YcGA m m' _ _ Ch);[assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia|exact Child].
+intros N0 N1 N2;destruct(Branch N0 N1 N2)as(B&Kids);split;[exact B|intros i I16].
unfold Ylm;apply(YcGA m m' _ _ Ch);[|exact(Kids i I16)].
unfold QyY.slot_address;assert(To:scratchStart<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite Zero;cbn[theWord];split;[discriminate|intro Bad;contradiction].
Qed.
Theorem YcGC {F}(s t:state 64 F)live node idx parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->w2n idx<16 ->YcG7(memory s)live ->live node ->let tag:=theWord(memory s node)in tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->evaluate(YuC false,s)=(None,t) ->YcG7(memory t)live/\ exists child,Ya t(strlit "node")child/\YfX live child.
Proof.
intros C Sp Fp(Base&Order)Top Nn Ix I16 Closed Live tag N0 N1 N2 Run.
destruct(Closed node Live)as(_&_&Branch);destruct(Branch N0 N1 N2)as(Room&Children).
assert(Fields:QgS.push_locals s false)by(split;[exists node|exists idx];assumption).
pose proof(YcFx false s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply YcGB;[|exact Closed]|exists(Ylm(memory s)node(w2n idx));split].
- intros a Low;left;apply Frame;lia.
- exact(YcG2 s t node idx parent sp fp C Sp Fp Order Top Nn Ix I16 ltac:(lia)Run).
- exact(Children _ I16).
Qed.
End Qr9.
Module Q6l.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import Parameters.
Import Qr9.
Lemma YcGD live(fresh x:word 64):YfX live x ->YfX(fun a=>live a \/a=fresh)x.
Proof. unfold YfX;tauto. Qed.
End Q6l.
Module Qwp.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import QU QaZ.
Import Parameters.
Import Qax Qwt QaQ.
Definition YcGE:list(word64*field_source):=[(n2w 0,field_local(strlit "root_node"));(n2w 8,field_local(strlit "secured"))].
Definition YcGF(base root secured:word64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=base \/a=(base+n2w 8)%w;holds:=fun m=>m base=panSem.Word root/\m(base+n2w 8)%w=panSem.Word secured|}.
intros m m' Same(R&S);rewrite(Same _(or_introl eq_refl)),(Same _(or_intror eq_refl));auto.
Defined.
Lemma YcGG {F}(s t:state 64 F)base root sec ret:Ya s(strlit "m")base ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->evaluate(YaAL guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->holds(YcGF base root sec)(memory t).
Proof.
intros M R S Run.
assert(V:forall off f,List.In(off,f)YcGE ->exists v,field_value s f=Some(Val v)).
{ intros off f[H|[H|[]]];injection H as<- <-;cbn[field_value];eexists;eassumption. }
pose proof(YbL5(strlit "m")YcGE s t base ret M V Run)as W.
unfold Ya in R,S;split;[rewrite<-(proj1 WORD_ADD_0 base)at 1|];match goal with|-memory t ?a=_=>specialize(W a);cbn[YcGE YbL3 field_value]in W;rewrite R,S in W;repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq]end;now injection W end.
Qed.
Theorem YcGH {F}(s t:state 64 F)base root sec ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->Ya s(strlit "root_node")root ->Ya s(strlit "secured")sec ->evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->Y5q s t base 16 ret/\holds(YcGF base root sec)(memory t).
Proof.
intros C Hp Lim Root Sec Run;split.
- apply(YaAK(strlit "m")[strlit "root_node";strlit "secured"]16(YaAL guestFn_mpt_new)); [cbn;intuition discriminate|vm_compute;reflexivity|reflexivity|exact C|exact Hp|exact Lim|intros k[<-|[<-|[]]];eexists;eassumption|exact Run].
- destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(Yd8 _ _(n2w 16)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 16:word64)))(strlit "n")=Some(ValWord(n2w 16:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(ptr&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
apply(YcGG entry u base root sec ret);[| | |exact Tail];unfold entry,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qwp.
Module QyZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QyY Qsr.
Import Parameters.
Import Qr9 Qwt QaQ.
Definition YcGI(base:word 64)(live:word 64->Prop)(a:word 64):=w2n a+8<=w2n base/\exists node,live node/\(a=node \/a=(node+n2w 48)%w \/exists i,i<16/\a=QyY.slot_address node i).
Definition YcGJ(base:word 64)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YcGI base live;holds:=fun m=>YcG6(w2n base)m live|}.
intros m m' Same Closed node In;destruct(Closed node In)as(Room&Ext&Branch).
assert(Tag:m' node=m node)by(apply Same;split;[lia|exists node;tauto]).
rewrite Tag;split;[exact Room|split].
- intro Kind;destruct(Ext Kind)as(Fit&Child);split;[exact Fit|].
assert(S:m'(node+n2w 48)%w=m(node+n2w 48)%w).
{ apply Same;split;[rewrite Yq by(pose proof(w2n_lt base);lia);lia|exists node;tauto]. } now rewrite S.
- intros N0 N1 N2;destruct(Branch N0 N1 N2)as(Fit&Children);split;[exact Fit|intros i I16].
unfold Ylm;rewrite Same;[exact(Children i I16)|split].
+unfold QyY.slot_address;rewrite Yq by(pose proof(w2n_lt base);lia);lia.
+exists node;split;[exact In|right;right;exists i;auto].
Defined.
End QyZ.
Module QKX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA.
Definition YQ2:=match setter_body with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcGK:=match YQ2 with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Lemma YcGL {F}(s:state 64 F)v:eval s YcGK=Some v ->exists handle root,Ya s(strlit "m")handle/\memory s handle=Word root/\v=ValWord root.
Proof.
cbn[YcGK YQ2 setter_body Yh guestFn_mpt_set body eval OPT_MMAP].
destruct(FLOOKUP(locals s)(strlit "m"))as[[[m]| |]|]eqn:M;try discriminate.
change((if classical_dec(memaddrs s(m+(n2w 0+n2w 0))%w)then Some(Val(memory s(m+(n2w 0+n2w 0))%w))else None)=Some v ->exists handle root,Ya s(strlit "m")handle/\memory s handle=Word root/\v=ValWord root).
rewrite !(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate;destruct(memory s m)as[root]eqn:R.
intros[= <-];exists m,root;unfold Ya;auto.
Qed.
Lemma YcGM {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start YzH s ->exists before handle root,reached QG.entry_call start YQ2 before/\ Ya before(strlit "m")handle/\memory before handle=Word root/\memory s=memory before/\Ya s(strlit "root")root.
Proof.
intros C At;assert(Route:unique_route[declaration_tail;seq_first;conditional_yes](YcF9(strlit "_mpt_delete_node"))YQ2 YzH)by(exact(proj2 delete_arm_origin)).
destruct(YeX _ _ _ _ _ _ Route C At)as(st&Seen&p&st1& [= <-] &Decl&p2&st2& [= <-] &SeqEdge&p3&st3& [= <-] &Cond&_& <-).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:match goal with Read:eval ?before(panLang.Load _ _)=Some ?v|- _=>destruct(YcGL before v Read)as(handle&root&Handle&Rd& ->)end.
all:eexists;exists handle,root;split;[exact Seen|split;[exact Handle|split;[exact Rd|split;[reflexivity|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QKX.
Module QGF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QaQ QgF Qfe Qwp QyZ Qr9 QyY Qaa.
Import Parameters.
Definition Yg2(out:word 64):=N.max(w2n YG)(w2n out+40).
Lemma YcGN frame out: (forall a,cells frame a ->Yg2 out<=w2n a) ->YzR frame YcZ YcY out.
Proof.
intros Above;unfold YzR,YiR,Yok;repeat split;intros a Read[Touch _];specialize(Above a Read);unfold Yg2 in Above;change(w2n YG)with 2701132496 in Above;change(w2n YcZ)with 2701132160 in*;change(w2n YcY)with 2701132360 in*;lia.
Qed.
Lemma YcGO handle root sec hp out:w2n handle+16<=w2n hp ->Yg2 out<=w2n handle ->owned_below(YcGF handle root sec)hp/\YzR(YcGF handle root sec)YcZ YcY out.
Proof.
intros Fit Low;pose proof(w2n_lt hp)as Cap;split.
- intros a[->| ->];[lia|rewrite Yq by lia;lia].
- apply YcGN;intros a[->| ->];[lia|rewrite Yq by lia;lia].
Qed.
Lemma YcGP {F}(s:state 64 F)hp live out:w2n hp<=w2n Yy ->YcG6(w2n hp)(memory s)live -> (forall n,live n ->Yg2 out<=w2n n) ->owned_below(YcGJ hp live)hp/\YzR(YcGJ hp live)YcZ YcY out.
Proof.
intros Lim Closed Above;split;[intros a[B _];exact B|apply YcGN].
intros a(End&node&In& [->|[->|(i&I& ->)]]);specialize(Above node In);try exact Above;destruct(Closed node In)as(Header&_);assert(Cap:w2n Yy+176<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- unfold QyY.slot_address;rewrite Yq by lia;lia.
Qed.
End QGF.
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
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR Qpt.
Import Parameters.
Import QoR Qaq QvA QNL Qpt Qvb QMe QKX.
Lemma YcGQ {F}(s:state 64 F)ls rt root:code s=Yi ->YcFC s ->Ya s(strlit "root")root ->QJ.entry_call s(strlit "_mpt_delete_node")Y49 Y9R ls rt ->Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros C(key&len&floor&Pair&Slice)Root(vs&Args&Look&Tick).
cbn[Y49 OPT_MMAP eval]in Args;rewrite Pair in Args.
rewrite Root in Args.
change(Some[ValWord root;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YcGR {F}(s t:state 64 F)root:code s=Yi ->Ya s(strlit "node")root ->follows_route YcFH Y9R s YcFG t ->memory t=memory s/\Ya t(strlit "node")root.
Proof.
intros C Root Path.
destruct Path as(p1&st1& [= <-] &Bind&p2&st2& [= <-] &D1&p3&st3& [= <-] &D2&p4&st4& [= <-] &SeqEdge&_& <-).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z))in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:split;[reflexivity|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Root].
Qed.
Lemma YcGS {F}(s:state 64 F)args ls rt root:YJ YcFG(strlit "_mpt_delete_node_body")args ->code s=Yi ->YcFL s ->Ya s(strlit "node")root ->QJ.entry_call s(strlit "_mpt_delete_node_body")args(Yh guestFn__mpt_delete_node_body)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros(_& <-)C(key&len&floor&K&L&Lv&Slice)Root(vs&Args&Look&Tick).
cbn[OPT_MMAP eval]in Args;rewrite K,L,Lv in Args.
rewrite Root in Args.
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_mpt_delete_node_body")=Some(YPB,(Yh guestFn__mpt_delete_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[YPB set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem YcGT {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->exists before handle root,reached QG.entry_call start YQ2 before/\ Ya before(strlit "m")handle/\memory before handle=Word root/\memory en=memory before/\Ya en(strlit "node")root.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(YcFF _ _ _(Yh guestFn__mpt_delete_node_body)start en body_single_call eq_refl C At)as(s&args&ls&rt&Site&Call&Enter& ->).
destruct(YeX _ _ _ _ _ _ body_call_route C Site)as(w&Wrapper&Route).
pose proof(YN _ _ C _ _ Wrapper)as Cw.
pose proof(YcFN start w C(fun st=>YcFW start st M Base)Wrapper)as Key.
destruct(YcFF _ _ _ Y9R start w wrapper_single_call eq_refl C Wrapper)as(st&ar&ls0&rt0&Del& (_&A) &Pass& ->).
change(Y49=ar)in A;subst ar.
destruct(YcGM start st C Del)as(before&handle&root&Seen&H&Cell&Mem&R).
pose proof(YcGQ st ls0 rt0 root(YN _ _ C _ _ Del)(YcFW start st M Base Del)R Pass)as W.
destruct(YcGR _ _ root Cw W Route)as(Ms&Nn).
exists before,handle,root;split;[exact Seen|split;[exact H|split;[exact Cell|split]]].
- change(memory s=memory before);rewrite Ms;exact Mem.
- exact(YcGS _ _ _ _ root Call(YN _ _ C _ _ Site)(YcFO _ _ Cw Key Route)Nn Enter).
Qed.
End QaKg.
Module Qwi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QMe QQY QQ2 Qan QaQ Qwp Qr9 QKX.
Import Parameters.
Import QGF QaKg.
Definition YcGU {F}(s:state 64 F):=exists hp handle root sec live out,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\Ya s(strlit "m")handle/\ FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ w2n handle+16<=w2n hp/\Yg2 out<=w2n handle/\ (forall n,live n ->Yg2 out<=w2n n) /\holds(YcGF handle root sec)(memory s) /\ YcG6(w2n hp)(memory s)live/\YfX live root.
Definition YcGV:=YLk[declaration_tail;seq_first;conditional_yes](YcF9(strlit "_mpt_delete_node")).
Example setter_binding_path:unique_route[binding_tail]YcGV setter_body YQ2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcGW {F}(start before:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcGU st) ->reached QG.entry_call start YQ2 before ->exists handle root live,Ya before(strlit "m")handle/\memory before handle=Word root/\ YcG7(memory before)live/\YfX live root.
Proof.
intros M B Input At;destruct(YeX _ _ _ _ _ _ setter_binding_path(proj1 M)At)as(st&Site&p&u& [= <-] &Edge&_& <-).
destruct(Input st Site)as(hp&handle&root&sec&live&out&Hp&Hm&Out&Room&Low&Nodes&Handle&Closed&Valid).
destruct(YcFV start st M B Site)as(h&n&Ptr&Lim&K&Fit);rewrite Hp in Ptr;injection Ptr as<-.
destruct(YcFq start st setter_body M B eq_refl Site)as(Layout&o&_&Output&x&X&Span).
rewrite Out in Output;injection Output as<-;rewrite Hp in X;injection X as<-.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YcFt entry z hp n val YcZ YcY YG out)as Transfer.
destruct(YcGO handle root sec hp out Room Low)as(Fh&Ph).
destruct(YcGP st hp live out Lim Closed Nodes)as(Ft&Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec)as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Closed Exec)as TreeZ.
exists handle,root,live;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
split;[exact(proj1 HandZ)|split;[apply(YcG8 _ _(w2n hp)scratchStart Lim TreeZ)|exact Valid]].
Qed.
Theorem YcGX {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcGU st) ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)en ->exists root live,Ya en(strlit "node")root/\YcG7(memory en)live/\YfX live root.
Proof.
intros M B Input At;destruct(YcGT start en M B At)as(st&h&root&Site&H&Cell&Mem&Node).
destruct(YcGW start st M B Input Site)as(handle&r&live&H0&Cell0&Closed&Valid).
unfold Ya in H0;rewrite H in H0;injection H0 as<-;rewrite Cell in Cell0;injection Cell0 as<-.
exists root,live;rewrite Mem;auto.
Qed.
End Qwi.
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
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import Qaa QgX QkU QaC QU QQB QgS QLZ QbC QaZ QaN.
Definition YcGY:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]).
Lemma YcGZ {F}(s:state 64 F)node v:Ya s(strlit "node")node ->eval s YcGY=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w)).
Proof.
intro Nn;unfold YcGY;cbn[eval extra.OPT_MMAP];rewrite Nn.
change((if classical_dec(memaddrs s(node+(n2w 48+n2w 0))%w)then Some(Val(memory s(node+(n2w 48+n2w 0))%w))else None)=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w))).
rewrite(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma YcGa {F}(s t:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Yb8t(strlit "fr"),s)=(None,t) ->Ya t(strlit "node")(theWord(memory t(node+n2w 48)%w)).
Proof.
intros Q Par Nn Seg Len Run.
destruct(Yb8u s q _ _ s t(Yb8x s q parent node seg len Q Par Nn Seg Len)eq_refl Run)as(u&Loc&_&_&Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t))in Tail end.
destruct(Ya5 _ _ _ _ Tail)as(m&Top&More);destruct(Ya5 _ _ _ _ More)as(z&AssignNode&Rest).
destruct(Yc5 _ _ _ _ Top)as(top&ReadTop& ->).
destruct(Yc5 _ _ _ _ AssignNode)as(v&Read& ->).
assert(N':Ya(set_var YbB top u)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
pose proof(YcGZ _ _ _ N' Read)as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(Yb8z p eq_refl st t Rest)as Obs;unfold Ya;rewrite(Ybg(strlit "node")p eq_refl _ _ _ Rest I)end.
rewrite(proj1 Obs);cbn[set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YcGb {F}(s t:state 64 F)node seg len parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->w2n node+56<=w2n fp ->evaluate(YuC true,s)=(None,t) ->Ya t(strlit "node")(theWord(memory s(node+n2w 48)%w)).
Proof.
intros C Sp Fp Order Top Nn Seg Len Room E.
assert(Fields:QgS.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YcFx true s t fp sp parent C Sp Fp Order Top Fields E)as Frame.
assert(Below:w2n(node+n2w 48)%w<w2n fp).
{ rewrite Yq by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:theWord(memory t(node+n2w 48)%w)=theWord(memory s(node+n2w 48)%w))by(rewrite Frame by lia;reflexivity).
rewrite<-Cell.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YAx in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Space& -> &Mem&Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply YcJ;[discriminate|].
eapply(YcGa entry u(Yp9(n2w 40)p)parent node seg len);[| | | | |exact Fill];unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Seg|exact Len].
Qed.
End QaKh.
Module QaKi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT QVU QlV.
Import lemmas.
Import asm.
Import alignment.
Import byte.
Import QOv QI2.
Lemma YcGc(addr:word 64)big:get_byte addr(n2w 0)big=n2w 0.
Proof.
unfold get_byte,byte_index;change(dimindex 64/8)with 8.
assert(B:w2n addr mod 8<8)by(apply N.mod_lt;lia).
remember(w2n addr mod 8)as j;assert(E:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
destruct E as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];destruct big;reflexivity.
Qed.
Theorem YcGd {F}(s t:state 64 F)p out key len floor:evaluate(p,s)=(out,t) ->(forall a,memory t a=memory s a \/memory t a=Word(n2w 0)) ->YzV s key len floor ->YzV t key len floor.
Proof.
intros E Change(Fit&Bytes);split;[exact Fit|];intros i In.
destruct(Bytes i In)as(w&Read&Small).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&End&_).
unfold Ybp4,Yio,mem_load_byte in*;rewrite Dom,End.
set(addr:=(key+n2w i)%w)in*;destruct(Change(byte_align addr))as[->| ->].
- exists w;auto.
- destruct(memory s(byte_align addr));destruct(classical_dec _)eqn:Check;try discriminate Read.
rewrite YcGc;exists(n2w 0);split;[reflexivity|vm_compute;reflexivity].
Qed.
Theorem YcGe {F}(s t:state 64 F)node key len floor:code s=Yi ->Ya s(strlit "node")node ->evaluate(Y0c,s)=(None,t) ->YzV s key len floor ->YzV t key len floor.
Proof.
intros C Nn E Slice;destruct(Ybiw _ _ _ C Nn E)as(_&Effect).
apply(YcGd s t _ _ key len floor E);[intro a;rewrite Effect;destruct(decide _);auto|exact Slice].
Qed.
End QaKi.
Module QRg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import QgX QU QQB QgS QOv QI2.
Import Parameters.
Import Qr9 QaKh.
Theorem YcGf {F}(s t:state 64 F)live node:code s=Yi ->Ya s(strlit "node")node ->evaluate(Y0c,s)=(None,t) ->YcG7(memory s)live ->YcG7(memory t)live.
Proof.
intros C Nn Run Closed;eapply YcGB;[|exact Closed].
destruct(Ybiw _ _ _ C Nn Run)as(_&Changes);intros a Low;rewrite Changes;destruct(decide _);auto.
Qed.
Theorem YcGg {F}(s t:state 64 F)live node seg len parent sp fp:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->YcG7(memory s)live ->live node ->theWord(memory s node)=n2w 2 ->evaluate(YuC true,s)=(None,t) ->YcG7(memory t)live/\ exists child,Ya t(strlit "node")child/\YfX live child.
Proof.
intros C Sp Fp(Base&Order)Top Nn Seg Len Closed Live Tag Run.
destruct(Closed node Live)as(_&Ext&_);destruct(Ext Tag)as(Room&Child).
assert(Fields:QgS.push_locals s true)by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(YcFx true s t fp sp parent C Sp Fp Order Top Fields Run)as Frame.
split;[eapply YcGB;[|exact Closed]|exists(theWord(memory s(node+n2w 48)%w));split].
- intros a Low;left;apply Frame;lia.
- exact(YcGb s t node seg len parent sp fp C Sp Fp Order Top Nn Seg Len ltac:(lia)Run).
- exact Child.
Qed.
End QRg.
Module QyC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qlv QoR QpD Qjb.
Import Parameters.
Import QQP QoR QcT QaW Qdk QaI Qlv.
Definition YOM:=While Yd1 YiF.
Definition YcGh:=match Yh guestFn__mpt_delete_node_body with Dec _ _ _(Dec _ _ _(Dec _ _ _ p))=>p|_=>panLang.Skip end.
Definition YcGi(p:prog 64):=match p with Seq(Assign Local k _) (If _(Assign Local r _) (Dec name _ _ _))=>bool_decide(k=strlit "go") &&bool_decide(r=strlit "res") &&bool_decide(name=strlit "k")|_=>false end.
Definition YcGj(p:prog 64):=match p with While _ b=>YcGi b|_=>false end.
Definition YcGk(p:prog 64):=match p with Seq a _=>YcGj a|_=>false end.
Example erase_loop_origins:YBi YcGj(YjT YcGj)Ymx/\ Ye1(YjT YcGj)QG.entry_call=[YcGh;YOM] /\ unique_route[declaration_tail;declaration_tail;declaration_tail]YcGk(Yh guestFn__mpt_delete_node_body)YcGh.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcGl {F}(s:state 64 F):=exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<=w2n len.
Theorem YcGm {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YOM s ->YcGl s.
Proof.
intros M Base Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Ygm _ _ _ D P QG.entry_call start s YOM(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct(YcFY start en M Base Entry)as(key&len&floor&K&L&Lv&_).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists key,len,(n2w 0);unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact K|split;[exact L|split;[exact Lv|apply N.le_0_l]]].
- inversion Edge;subst.
assert(Run:evaluate(YiF,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 YiF eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Time.
destruct(IH(clock start-clock before)ltac:(lia)before At eq_refl)as(key&len&level&K&L&Lv&Bound).
assert(Row:reached QG.entry_call start YiF(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
destruct(YcFb start(proj1 M) (dec_clock before)s key len level Row ltac:(intros j H;contradiction)K L Lv Bound Run)as(j&J&Cap).
exists key,len,j;split;[unfold Ya;rewrite(Ybg(strlit "key")YiF eq_refl _ _ _ Run I);exact K|].
split;[unfold Ya;rewrite(Ybg(strlit "klen")YiF eq_refl _ _ _ Run I);exact L|exact(conj J Cap)].
Qed.
End QyC.
Module QRi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QaC QQ QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QQQ QQT QoR Qar QgS QgX QaC QaN QyG.
Import ProtectedGlobal Qa4 QkU.
Import alignment.
Definition YcGn {F}(s:state 64 F)fs:=exists hp fp sp res,YaH s hp fp sp/\YbD hp fp sp/\Ya s YbB(YAV fs) /\Ya s(strlit "res")res/\ deletion_stack(memory s)(w2n sp)fs/\YcDz(memory s)scratchStart fs.
Lemma YcGo {F}(s:state 64 F)fs:YcGn s fs ->YcE5 s fs scratchStart.
Proof.
intros(hp&fp&sp&res&P&O&T&R&Chain&Layout);exists hp,fp,sp,(w2n sp),res.
split;[exact P|split;[exact O|]];destruct O as(_&_&Lo&Ord&_);auto 8.
Qed.
Lemma YcGp {F}(s:state 64 F):YZ s ->YcGn(delete_start s)[].
Proof.
intros(hp&fp&sp&P&O);exists hp,fp,sp,(n2w 0);split;[exact P|split;[exact O|]].
split;[reflexivity|split;[reflexivity|split;[exact Logic.I|constructor]]].
Qed.
Lemma YcGq {F} ext(s t:state 64 F)sp q:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) ->evaluate(YuC ext,s)=(None,t) ->aligned 3 q.
Proof.
intros C Sp Final Run;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&z&u& [= <-] &Look&Alloc&Fill& ->).
unfold lookup_code in Look;rewrite C,YAx in Look;destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&Fr&Above&Room& -> &Mem&G).
lazymatch type of Fill with evaluate(?b,?entry)=_=>pose proof(YbU _ _(YbM(strlit "scratch_ptr")0)b ltac:(destruct ext;reflexivity)entry u None(eq_trans Cz C)Fill)as Same end.
change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite Same in Final;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q))in Final.
rewrite G,FLOOKUP_UPDATE in Final;injection Final as<-.
unfold Yp9;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
Qed.
Lemma YcGr {F} ext(s t:state 64 F)fs:mapped s ->YcGn s fs ->YcDx s ext scratchStart ->evaluate(YuC ext,s)=(None,t) ->exists q,YcGn t(q::fs).
Proof.
intros M(hp&fp&sp&res&P&O&Top&Res&Chain&Layout)Input Run.
assert(A:YZ s)by(exists hp,fp,sp;auto).
destruct P as(Hp&Fp&Sp);pose proof O as(_&_&Lower&Order&_).
assert(Positive:0<w2n fp)by(change(2952790016<=w2n fp)in Lower;lia).
destruct(YcE1 ext s t sp fp fs scratchStart(proj1 M)Sp Fp ltac:(lia)Top Chain Layout Input Run)as(q&T&G&B&Room&Ch&La).
assert(Al:aligned 3 q)by(eapply(YcGq ext s t sp q(proj1 M)Sp);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Run]).
assert(NewOrder:YbD hp fp q).
{ destruct O as(Lo&Hi&Floor&Le&Cap&Ah&Af&As);unfold YbD;repeat split;try assumption;lia. }
exists q,hp,fp,q,res;split;[unfold YaH;rewrite G,!FLOOKUP_UPDATE;auto|split;[exact NewOrder|split;[exact T|split;[|exact(conj Ch La)]]]].
unfold Ya;rewrite(Ybg(strlit "res")(YuC ext)ltac:(destruct ext;reflexivity)_ _ _ Run I);exact Res.
Qed.
End QRi.
Module QaKj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QQQ QoR Qar QgX QaO QRi QNK QgS QRf QRb QI2 QOv QaK QgM.
Lemma YcGs {F}(s t:state 64 F)fs:YcGn s fs ->globals t=globals s ->FLOOKUP(locals t)YbB=FLOOKUP(locals s)YbB ->FLOOKUP(locals t)(strlit "res")=FLOOKUP(locals s)(strlit "res") -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YcGn t fs.
Proof.
intros(hp&fp&sp&res&P&O&Top&Res&Ch&La)Gl T R High.
pose proof O as(_&_&Floor&Ord&_);exists hp,fp,sp,res;split;[unfold YaH;rewrite Gl;exact P|split;[exact O|]].
unfold Ya;rewrite T,R;split;[exact Top|split;[exact Res|split]].
- apply(Yb94 _ _ _ _ Ch);intros;apply High;lia.
- apply(YcE0 _ _ _ _ _ Ch La);intros;apply High;lia.
Qed.
Lemma YcGt {F}(s t:state 64 F)fs node:code s=Yi ->Ya s(strlit "node")node ->w2n node+32<=scratchStart ->YcGn s fs ->evaluate(Y0c,s)=(None,t) ->YcGn t fs.
Proof.
intros C Nn Room Stack Run;destruct(Ybiu s t node C Nn Run)as(Loc&_).
destruct(Ybiw s t node C Nn Run)as(Gl&Effect).
apply(YcGs s t fs Stack Gl);try now rewrite Loc.
intros a High;rewrite Effect;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];subst a;rewrite Yq in High by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Lemma YcGu {F}(s t:state 64 F)fs addr rhs a w:YcGn s fs ->eval s addr=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n a<scratchStart ->evaluate(panLang.Store addr rhs,s)=(None,t) ->YcGn t fs.
Proof.
intros Stack A V Low Run;destruct(YbT s t addr rhs a w A V Run)as(_&_&Other).
destruct(Ybr _ _ _ _ Run)as(L&G).
apply(YcGs s t fs Stack G);[rewrite L;reflexivity|rewrite L;reflexivity|intros x High;apply Other;intro Eq;subst;lia].
Qed.
Theorem YcGv {F}(s t:state 64 F)fs:mapped s ->YcGn s fs ->evaluate(Ybj3,s)=(None,t) ->YcGn t fs.
Proof.
intros M(hp&fp&sp&res&P&O&T&R&Ch&La)E.
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Result:exists w,Ya t(strlit "res")w)by(eapply YcE2;[rewrite(proj1 M);exact D|exact E]).
destruct Result as(w&W).
destruct(YqI _ _ _ _ _ E)as(args&pc&ls&sh&v&z&Args&Look&Run& ->).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YbiL entry z hp fp sp v M P O Run)as(next&Rise&P' &O' &High).
exists next,fp,sp,w;split;[exact P'|split;[exact O'|split;[|split;[exact W|split]]]].
- unfold Ya;cbn[set_var set_kvar set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- change(deletion_stack(memory z)(w2n sp)fs);apply(Yb94 _ _ _ _ Ch);intros;apply High;destruct O as(_&_&_&Ord&_);lia.
- change(YcDz(memory z)scratchStart fs);apply(YcE0 _ _ _ _ _ Ch La);intros;apply High;destruct O as(_&_&_&Ord&_);lia.
Qed.
End QaKj.
Module QaKk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qxe QaC Qk6 QQ.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QaN QRi QgM QaKj Qs0 Qk6 Qxe QJ QaZ QaP QdH.
Definition YcGw {F} root(start:state 64 F)keys p:=forall s t fs,reached root start p s ->mapped s ->word_locals keys s ->YcGn s fs ->evaluate(p,s)=(None,t) ->exists gs,YcGn t gs.
Lemma YcGx {F}(s:state 64 F)fs k v:k<>YbB ->k<>strlit "res" ->YcGn s fs ->YcGn(set_var k v s)fs.
Proof.
intros A B Stack;apply(YcGs s _ fs Stack);try reflexivity;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YcGy {F}(s t:state 64 F)fs k:k<>YbB ->k<>strlit "res" ->YcGn t fs ->YcGn(YcX s t k)fs.
Proof.
intros A B Stack;apply(YcGs t _ fs Stack);try reflexivity;unfold YcX;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma YcGz {F} root(start:state 64 F)keys a b:forallb(fun k=>QaN.framed k a)keys=true ->YcGw root start keys a ->YcGw root start keys b ->YcGw root start keys(Seq a b).
Proof.
intros Fr A B s t fs At M W Stack Run;destruct(Ya5 _ _ _ _ Run)as(u&First&Next).
destruct(A s u fs(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))M W Stack First)as(gs&St).
eapply(B u t gs);[eapply reached_child;[exact At|apply seq_right_run,First]|exact(YI _ _ _ _ First M)| |exact St|exact Next].
intros k In;destruct(W k In)as(w&H);exists w;unfold Ya;rewrite(Ybg _ _(proj1(List.forallb_forall _ _)Fr k In)_ _ _ First I);exact H.
Qed.
Lemma YcH0 {F} root(start:state 64 F)keys g a b:YcGw root start keys a ->YcGw root start keys b ->YcGw root start keys(If g a b).
Proof.
intros A B s t fs At M W St E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G))as R;destruct(negb _);[exact(A _ _ _ R M W St E)|exact(B _ _ _ R M W St E)].
Qed.
Lemma layout_decl {F} root(start:state 64 F)keys k sh e q:k<>YbB ->k<>strlit "res" -> (forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->YcGw root start(k::keys)q ->YcGw root start keys(Dec k sh e q).
Proof.
intros Ne Nr Word Tail s t fs At M Keys St E;destruct(YwI _ _ _ _ _ _ _ _ At E)as(v&z&Read&R&Run& ->).
destruct(Word s v Read)as(w& ->);destruct(Tail _ _ fs R M(YbDI _ _ _ _ Keys)(YcGx _ fs _ _ Ne Nr St)Run)as(gs&Next).
exists gs;now apply YcGy.
Qed.
Lemma YcH1 {F} root(start:state 64 F)keys k f args q:k<>YbB ->k<>strlit "res" ->YaEs f=true ->YcGw root start(k::keys)q ->YcGw root start keys(DecCall k One f args q).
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
destruct(YfI _ S)as[w ->].
rewrite(proj1 M)in L;pose proof(YPG f Allowed vs pc ls rt L(set_locals ls(dec_clock s))z _(proj1 M)Run)as Obs.
set(saved:=set_locals(locals s)z).
assert(Chain:YcGn saved fs)by(apply(YcGs s saved fs Stack);[exact(f_equal snd Obs)|reflexivity|reflexivity|intros;exact(f_equal(fun m=>fst m a)Obs)]).
destruct(Tail _ _ fs Cont(YI _ _ _ _ Run M) (YbDI _ _ _ _ W) (YcGx saved fs _ _ Ne Nr Chain)Body)as(gs&Next).
exists gs;now apply YcGy.
Qed.
End QaKk.
Module QRQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qxe QgS QQd.
Import lemmas.
Import Qlv Qs0 QoR.
Import Parameters.
Import QoR Qlv QaQ Qaa.
Import Parameters.
Import QgX QaN QyG QRi QgS QI2 QgM QaKj Qs0 Qaj Qxe QJ QaZ QaP Qnm QdH Qdd QbC QaKk Qlv QoR QQd.
Definition YcH2 {F} root(start:state 64 F):= (forall ext s,reached root start(YuC ext)s ->YcDx s ext scratchStart) /\ (forall s node,reached root start Y0c s ->Ya s(strlit "node")node ->w2n node+32<=scratchStart) /\ (forall off s node,List.In off[160;168] ->reached root start(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)))s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart).
Lemma YcH3 {F} root(start:state 64 F)keys p:YmY YaEs p=true ->QaN.framed YbB p=true ->QaN.framed(strlit "res")p=true ->YcGw root start keys p.
Proof.
intros Check T R s t fs At M W St E;pose proof(YgH _(@YPG F)_ Check _ _ _(proj1 M)E)as Obs.
exists fs;apply(YcGs s t fs St);[exact(f_equal snd Obs)|exact(Ybg _ _ T _ _ _ E I)|exact(Ybg _ _ R _ _ _ E I)|intros a _;exact(f_equal(fun m=>fst m a)Obs)].
Qed.
Lemma YcH4 {F} root(start:state 64 F)keys e: (forall(s:state 64 F)v,word_locals keys s ->eval s e=Some v ->exists w,v=ValWord w) ->YcGw root start keys(Assign Local(strlit "res")e).
Proof.
intros Word s t fs At M W(hp&fp&sp&res&P&O&Top&R&Ch&La)E.
destruct(Yc5 _ _ _ _ E)as(v&Read& ->);destruct(Word s v W Read)as(w& ->).
exists fs,hp,fp,sp,w;split;[exact P|split;[exact O|split;[|split;[|exact(conj Ch La)]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Top|reflexivity].
Qed.
Lemma YcH5 {F} root(start:state 64 F)keys off:List.In off[160;168] ->List.In(strlit "node")keys ->YcH2 root start ->YcGw root start keys(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0))).
Proof.
intros Field Key(_&_&Bounds)s t fs At M W St E;destruct(W _ Key)as(node&Nn).
pose proof(Bounds off s node Field At Nn)as Room;exists fs.
apply(YcGu s t fs _(Const(n2w 0)) (node+n2w off)%w(n2w 0)St(Ybj _ _ _ _ Nn)eq_refl);[|exact E].
destruct Field as[<-|[<-|[]]];rewrite Yq by(assert(scratchStart<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
Theorem YcH6 {F}root(start:state 64 F):YcH2 root start ->YcGw root start[strlit "node"]YiF.
Proof.
intros Bound;unfold YiF,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[lazymatch goal with|-YcGw _ _ _(DecCall _ _(strlit "scratch_alloc")_ _)=>intros s t fs At M W St E;first[destruct(YcGr true s t fs M St(proj1 Bound true s At)E)as(q&New)|destruct(YcGr false s t fs M St(proj1 Bound false s At)E)as(q&New)];exists(q::fs);exact New end|lazymatch goal with|-YcGw _ _ _(panLang.Call _(strlit "node_invalidate")_)=>intros s t fs At M W St E;destruct(W(strlit "node")ltac:(cbn;tauto))as(node&Nn);exists fs;apply(YcGt s t fs node(proj1 M)Nn(proj1(proj2 Bound)s node At Nn)St E)end|lazymatch goal with|-YcGw _ _ _(panLang.Call _(strlit "_collapse_branch")_)=>intros s t fs At M W St E;exists fs;exact(YcGv s t fs M St E)end|apply(YcH5 _ _ _ 160);[cbn;tauto|cbn;tauto|exact Bound] |apply(YcH5 _ _ _ 168);[cbn;tauto|cbn;tauto|exact Bound] |apply YcH3;[vm_compute;reflexivity|reflexivity|reflexivity] |apply YcH4;intros s v W Read;first[injection Read as<-;eexists;reflexivity|destruct(W(strlit "node")ltac:(cbn;tauto))as(w&Word);change(FLOOKUP(locals s)(strlit "node")=Some v)in Read;rewrite Word in Read;injection Read as<-;eexists;reflexivity] |apply YcGz;[reflexivity| |] |apply YcH0|apply layout_decl;[discriminate|discriminate|intros;first[eapply YgT;eassumption|eapply Ybj4;eassumption]|] |apply YcH1;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
End QRQ.
Module QaKl.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc QNL Qcy Qb6.
Example delete_body_excludes_writers:forallb(YaD YcFJ Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_body_excludes_initializers:forallb(YaD YcFJ Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcH7 {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->YcFJ p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
apply(Yld YcFJ s u p lower delete_body_excludes_writers delete_body_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YcH8 {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->YZ s.
Proof.
intros M B Sites At;destruct(Yfa _ M B(Yfb _(proj1 M)Sites))as(Standalone&Pairs).
eapply(YcH7 start s(Yh guestFn__mpt_delete_node_body)0 M B Standalone Pairs eq_refl At);apply N.le_0_l.
Qed.
End QaKl.
Module QLm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QQd.
Import lemmas.
Import Qlv Qd0 QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QRi QgM QQd QJ QaP QdH Qd0 QRQ QKS Qlv QbX QoR QaKl Qb6.
Theorem YcH9 {F}root(start:state 64 F)g s t:YcH2 root start ->reached root start(While g YiF)s ->mapped s -> (exists fs,YcGn s fs) ->evaluate(While g YiF,s)=(None,t) ->exists fs,YcGn t fs.
Proof.
intros Bound;revert t;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At M Chain E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On;[|injection E as<-;exact Chain].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start YiF(dec_clock s))by(exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))).
destruct(evaluate(YiF,dec_clock s))as[[v|]u]eqn:Run.
- pose proof(YfU YiF eq_refl _ _ _ Run)as Ord;destruct v;try contradiction;discriminate E.
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
destruct(Ybj5 _ _ Run)as(node&Nn);destruct Chain as(fs&Stack).
assert(Next:exists gs,YcGn u gs).
{ eapply(YcH6 root start Bound _ _ fs Visit M);[intros k[<-|[]];exists node;exact Nn|exact Stack|exact Run]. }
exact(IH(clock u)L u eq_refl t(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl))) (YI _ _ _ _ Run M)Next E).
Qed.
Definition YcHA {F}(start:state 64 F):=forall s,reached QG.entry_call start(Yh guestFn__mpt_delete_node_body)s ->YcH2(While Yd1 YiF)(delete_start s).
Theorem YcHB {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->YcHA start ->YcE7 QG.entry_call start.
Proof.
intros M B P Sites s mid At Ms Run Active.
pose proof(YcH8 start s M B P At)as A.
destruct(YcH9 _ _ Yd1(delete_start s)mid(Sites _ At)(reached_root _ _)Ms(ex_intro _[] (YcGp s A))Run)as(fs&St).
exists fs;apply YcGo,St.
Qed.
End QLm.
Module QSg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qlv Quu QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QI2 QgM Qlv QaX Quu Qsg QbC.
Import asm.
Definition kind_guard:=Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 0)):exp 64.
Definition YcHC:=If kind_guard(panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)])panLang.Skip.
Lemma YcHD {F}(s t:state 64 F)tag:code s=Yi ->Ya s(strlit "k")tag ->evaluate(YcHC,s)=(None,t) ->tag<>n2w 0/\t=s.
Proof.
intros C K Run;assert(Q:eval s kind_guard=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(unfold kind_guard;cbn[eval];rewrite K;reflexivity).
unfold YcHC in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Q in Run.
destruct(bool_decide(tag=n2w 0))eqn:B;cbn[bool_decide negb]in Run.
- exfalso;exact(Y5S _ _ _ _ C Run I).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;split;[intro E;subst;discriminate B|reflexivity].
Qed.
Definition YbpU:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second].
Definition YcHE:=match YiF with Seq _(If _ _(Dec _ _ _(Seq _(Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition YcHF(p:prog 64):=match p with If(Cmp asm.Equal(Var Local k)(panLang.Const _))(Seq(Assign Local r(Var Local n))_) (If _ _ _) =>bool_decide(k=strlit "k") &&bool_decide(r=strlit "res") &&bool_decide(n=strlit "node")|_=>false end.
Example YbpW:unique_route YbpU YcHF YiF YcHE.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcHG {F}a b(s t:state 64 F):a<>b ->child_run(Seq a b)s b t ->evaluate(a,s)=(None,t).
Proof. intros Ne Edge;inversion Edge;subst;congruence||assumption. Qed.
Lemma YcHH {F}g a b(s t:state 64 F):a<>b ->child_run(If g a b)s b t ->t=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros Ne Edge;inversion Edge;subst;split;[reflexivity|].
match goal with E:(if negb(bool_decide(?w=n2w 0))then _ else _)=_|- _=>destruct(bool_decide(w=n2w 0))eqn:B in E;[apply bool_decide_spec in B;subst;assumption|cbn in E;contradiction]end.
Qed.
Definition YcHI {F}(s:state 64 F)tag:=set_var(strlit "k")(ValWord tag)(set_var(strlit "go")(ValWord(n2w 0))s).
Theorem YcHJ {F}(s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->follows_route YbpU YiF s YcHE t ->let tag:=theWord(memory s node)in node<>n2w 0/\tag<>n2w 0/\evaluate(Y0c,YcHI s tag)=(None,t).
Proof.
intros C Nn Path tag;destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &E4&p5&u5& [= <-] &E5&_& <-).
apply YcHG in E1;[|discriminate];destruct(Yc5 _ _ _ _ E1)as(v& [= <-] & ->).
apply YcHH in E2;[|discriminate];destruct E2 as(-> &Non).
assert(Ne:node<>n2w 0).
{ intro Z;subst node;cbn[eval]in Non.
change(FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 0))s))(strlit "node")=Some(ValWord(n2w 0)))in Nn;rewrite Nn in Non;discriminate. }
apply YcHG in E4;[|discriminate];apply YcHG in E5;[|discriminate].
inversion E3;subst.
set(before:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(N0:Ya before(strlit "node")node)by exact Nn.
assert(Cell:memory before(node+n2w 0)%w=Word tag).
{ rewrite(proj1 WORD_ADD_0);change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity. }
pose proof(YxK before node 0 tag val N0 Cell H5)as ->.
change(evaluate(YcHC,YcHI s tag)=(None,u4))in E4.
destruct(YcHD(YcHI s tag)u4 tag C ltac:(reflexivity)E4)as(Nonzero& ->);auto.
Qed.
End QSg.
Module QSG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ Qr9.
Import Parameters.
Import Qr9 QoR QI2 QOv QgM QSg QaKi QRg.
Lemma YcHK {F}(s:state 64 F)tag k w:k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya(YcHI s tag)k w.
Proof. intros A B W;unfold YcHI,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact W. Qed.
Theorem YcHL {F}(s t:state 64 F)live node key len floor:code s=Yi ->Ya s(strlit "node")node ->YfX live node ->YcG7(memory s)live ->YzV s key len floor ->follows_route YbpU YiF s YcHE t ->let tag:=theWord(memory s node)in live node/\tag<>n2w 0/\Ya t(strlit "node")node/\Ya t(strlit "k")tag/\ theWord(memory t node)=tag/\YcG7(memory t)live/\YzV t key len floor/\globals t=globals s/\ (forall k w,k<>strlit "k" ->k<>strlit "go" ->Ya s k w ->Ya t k w).
Proof.
intros C Nn Live Closed Slice Path tag;destruct(YcHJ _ _ _ C Nn Path)as(Non&Good&Run).
set(pre:=YcHI s tag)in*.
assert(Node:Ya pre(strlit "node")node)by exact Nn.
destruct(Ybiu pre t node C Node Run)as(Loc&_).
destruct(Ybiw pre t node C Node Run)as(Gl&Changes).
assert(Same:memory t node=memory pre node).
{ rewrite Changes;destruct(decide _)as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];rewrite<-(proj1 WORD_ADD_0 node)in Eq at 2;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
destruct Live as[Z|Live];[contradiction|];split;[exact Live|split;[exact Good|split;[unfold Ya;rewrite Loc;exact Node|split;[unfold Ya;rewrite Loc;reflexivity|]]]].
split;[rewrite Same;reflexivity|split;[exact(YcGf pre t live node C Node Run Closed)|split;[exact(YcGe pre t node key len floor C Node Run Slice)|split;[exact Gl|]]]].
intros k w A B W;unfold Ya;rewrite Loc;exact(YcHK s tag k w A B W).
Qed.
End QSG.
Module QSz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX QbN QbW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ Qyu Qyw.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QyC.
Fixpoint branch_framed(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&branch_framed key rest b|declaration_tail::rest,Dec k _ _ b=>negb(bool_decide(key=k)) &&branch_framed key rest b|conditional_no::rest,If _ _ b=>branch_framed key rest b|_,_=>false end.
Lemma YcHM {F} ds p goal key(s t:state 64 F):branch_framed key ds p=true ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Safe Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
destruct d,p;try discriminate Safe;injection Child as<-;try(apply andb_true_iff in Safe as(Keep&Safe));rewrite(IH _ _ Safe Steps);inversion Edge;subst;try reflexivity.
+eapply(Ybg _ _ Keep);[eassumption|exact Logic.I].
+cbn[set_var set_locals locals];apply Y4u;exact Keep.
Qed.
Definition YcHN:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second;conditional_no;conditional_no;conditional_no].
Example reached_branch_path:Yq5 YcGi YOM/\unique_route YcHN YcEq YiF YcEj.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcHO {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcEj s ->exists key len level,Ya s(strlit "key")key/\Ya s(strlit "klen")len/\Ya s(strlit "level")level/\w2n level<w2n len.
Proof.
intros M B Site;destruct reached_branch_path as(Parent&Route).
destruct(YeX _ _ _ _ _ _ Route(proj1 M)Site)as(row&Seen&Path).
destruct(YkM _ _ _ _ _ Parent(proj1 M)Seen eq_refl)as(head&Loop&Edge).
destruct(YcGm start head M B Loop)as(key&len&lev&K&L&Lv&Cap).
assert(Same:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(K':Ya s(strlit "key")key)by(unfold Ya;rewrite(YcHM YcHN YiF YcEj(strlit "key")_ _ eq_refl Path),Same;exact K).
assert(L':Ya s(strlit "klen")len)by(unfold Ya;rewrite(YcHM YcHN YiF YcEj(strlit "klen")_ _ eq_refl Path),Same;exact L).
assert(V':Ya s(strlit "level")lev)by(unfold Ya;rewrite(YcHM YcHN YiF YcEj(strlit "level")_ _ eq_refl Path),Same;exact Lv).
exists key,len,lev;repeat split;try assumption;exact(YcEs start s lev len(proj1 M)Site V' L' Cap).
Qed.
End QSz.
Module QSJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS Qyu.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ Qr9.
Import Parameters.
Import Qr9 QoR QyG QgS QgM.
Import QSG QSg QSz Qyu QyG QaX QAT Qlv.
Definition YcHP {F}(s:state 64 F):=exists live node key len floor,Ya s(strlit "node")node/\YfX live node/\YcG7(memory s)live/\ Ya s(strlit "key")key/\Ya s(strlit "klen")len/\YzV s key len floor/\floor<=scratchStart.
Lemma YcHQ {F}(s t:state 64 F)rest target:follows_route(YbpU++rest)YiF s target t ->exists u,follows_route YbpU YiF s YcHE u/\follows_route rest YcHE u target t.
Proof.
intros(p&u& [= <-] &A&p2&u2& [= <-] &B&p3&u3& [= <-] &C&p4&u4& [= <-] &D&p5&u5& [= <-] &E&Tail).
exists u5;split;[|exact Tail];do 5(eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
Lemma YcHR {F}(s t:state 64 F)a b tag i:Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s b t ->a<>b ->tag<>n2w i/\t=s.
Proof.
intros K Edge Diff;destruct(YcHH _ _ _ _ _ Diff Edge)as(-> &Test);split;[|reflexivity].
intro Eq;subst tag;cbn[eval]in Test;rewrite K in Test;cbn[ValWord asm.word_cmp]in Test;rewrite bool_decide_eq_true_2 in Test by reflexivity;discriminate.
Qed.
Example branch_push_from_index:unique_route[declaration_tail] (fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end)YcEj(YuC false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcHS {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall s,reached QG.entry_call start YiF s ->YcHP s) ->reached QG.entry_call start(YuC false)st ->YcDx st false scratchStart.
Proof.
intros M Start Inputs At;destruct(YeX _ _ _ _ _ _ branch_push_from_index(proj1 M)At)as(idx&Site&p&en& [= <-] &Decl&_& <-).
destruct(YeX _ _ _ _ _ _(proj2 reached_branch_path) (proj1 M)Site)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling).
destruct(YcHQ row idx[conditional_no;conditional_no;conditional_no]YcEj Path)as(d&Prefix&Tail).
destruct(YcHL row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
destruct(YcHR _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcHR _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcHH in E3;[|discriminate];destruct E3 as(-> &_).
destruct(Tree node Member)as(_&_&Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room&_).
destruct(YcHO start d M Start Site)as(k&n&lv&Ks&Ls&Level&Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as<-;rewrite Len in Ls;injection Ls as<-.
inversion Decl;subst;eapply(YcEk _ key lv(w2n len)node scratchStart);[exact Key|exact Level|exact Nd|exact(proj2 KeySlice)|exact Strict|exact Room|eassumption].
Qed.
End QSJ.
Module QSV.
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
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR QcT QaW Qdk Qlv QaQ.
Import Parameters.
Import QyC QoR QI2 QgM.
Import QSg QSz QaX QAT Qlv QSJ QcT Qav QaW QbX Qdk QyC.
Definition YcHT(p:prog 64):=match p with panLang.Call(Some(None,None))f[Var Local k]=>bool_decide(f=strlit "node_invalidate") &&bool_decide(k=strlit "node")|_=>false end.
Definition YcHU(p:prog 64):=match p with Seq a b=>YcHT a&&YcHF b|_=>false end.
Definition YcHV(p:prog 64):=YjT YcHT p&&negb(YcHU p).
Definition YcHW(f:funname):=List.existsb(fun n=>bool_decide(f=n))(List.map strlit["_collapse_branch";"alloc";"common_prefix_length";"memcpy";"memeq";"min";"mpt_fail";"nibbles_concat";"node_invalidate";"node_new_ext";"node_new_leaf";"scratch_alloc";"trap_with"]).
Example descent_callee_exclusion:forallb(YaD YcHV YcHW)(functions guestAst)=true/\ excludes_site YcHV YcHW YOM=true.
Proof. vm_compute;split;reflexivity. Qed.
Example invalidate_origins:YBi YcHT(YjT YcHT)Ymx/\ Ye1 YcHU QG.entry_call=[Seq Y0c YcHE].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YcHX:=[seq_second;conditional_no;declaration_tail;seq_second].
Example invalidate_parent_route:unique_route YcHX YcHU YiF(Seq Y0c YcHE).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcHY {F}(start head st:state 64 F)node:code start=Yi ->reached QG.entry_call start YOM head -> (forall row,reached QG.entry_call start YiF row ->YcHP row) ->reached YOM head Y0c st ->Ya st(strlit "node")node ->w2n node+32<=scratchStart.
Proof.
intros C Loop Inputs Site Nn;pose proof(YN _ _ C _ _ Loop)as Ch.
destruct invalidate_origins as((D&P) &Only).
destruct(Ygm _ _ _ D P YOM head st Y0c Ch eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(YaR _ _(proj1 descent_callee_exclusion)YOM head p before Ch(proj2 descent_callee_exclusion)At)as No.
unfold YcHV in No;rewrite Marked in No;destruct(YcHU p)eqn:Which;[|discriminate No].
assert(Global:reached QG.entry_call start p before)by(eapply reached_trans;[exact Loop|exact At]).
pose proof(Yc7 _ _ _ _ _ C Global Which)as I;rewrite Only in I;destruct I as[<-|[]].
assert(Same:st=before)by(inversion Edge;subst;reflexivity);subst st.
destruct(YeX _ _ _ _ _ _ invalidate_parent_route C Global)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&n&key&len&floor&N&Cut&Tree&_).
unfold Ya in Nn;rewrite(YcHM YcHX YiF _(strlit "node")_ _ eq_refl Path),N in Nn;injection Nn as<-.
destruct Cut as[->|In];[vm_compute;discriminate|exact(proj1(Tree n In))].
Qed.
End QSV.
Module QSP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS QQe.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QyG QgS QgM.
Import QSG QSg QyG QaX QAT Qlv QSJ QQe.
Definition YcHZ:=[conditional_no;conditional_yes;declaration_tail;declaration_tail;binding_tail;conditional_no].
Example ext_row_route:unique_route(YbpU++YcHZ)YcEo YiF(YuC true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcHa {F}(s t:state 64 F)a b tag i:Ya s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s a t ->a<>b ->tag=n2w i/\t=s.
Proof.
intros K Edge Ne;assert(Q:eval s(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))=Some(ValWord(if bool_decide(tag=n2w i)then n2w 1 else n2w 0)))by(cbn[eval];rewrite K;reflexivity).
inversion Edge;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |- _=>first[rewrite Q in H;injection H as<-|fail 1]end.
destruct(bool_decide(tag=n2w i))eqn:D;[apply bool_decide_spec in D;exact D|congruence|| (cbn in*;congruence)].
Qed.
Theorem YcHb {F}(start st:state 64 F):mapped start -> (forall s,reached QG.entry_call start YiF s ->YcHP s) ->reached QG.entry_call start(YuC true)st ->YcDx st true scratchStart.
Proof.
intros M Inputs At;destruct(YeX _ _ _ _ _ _ ext_row_route(proj1 M)At)as(row&Seen&Path).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling).
destruct(YcHQ row st YcHZ _ Path)as(d&Prefix&Tail).
destruct(YcHL row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &D1&p4&u4& [= <-] &D2&p5&u5& [= <-] &Bind&p6&u6& [= <-] &Cond&_& <-).
destruct(YcHR _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_& ->).
destruct(YcHa _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt& ->).
destruct(Tree node Member)as(_&Ext&_);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room&_).
assert(DispatchCode:code d=Yi).
{ unfold YbpU in Prefix;destruct Prefix as(b&v1&_&P1&b2&v2&_&P2&b3&v3&_&P3&b4&v4&_&P4&b5&v5&_&P5&_& <-).
exact(YfE _ _ _ _(YfE _ _ _ _(YfE _ _ _ _(YfE _ _ _ _(YfE _ _ _ _(YN _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yi)by(exact(YfE _ _ _ _(YfE _ _ _ _ DispatchCode D1)D2)).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)as(b&ls&rt&val&z&_&_& ->).
apply YcHH in Cond;[|discriminate];destruct Cond as(-> &_).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfI v(eq_sym Sh))as(w& ->);clear Sh end.
exists node;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd|split;[exact Room|]].
do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QSP.
Module QSW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QNK QgM.
Import QSG QSg QaX QAT Qlv QSJ QaO.
Definition clear_cell off:=panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)).
Definition clear_tail:=Seq(clear_cell 160)(Seq(clear_cell 168)Ybj3).
Definition clear_mark(off:N)(p:prog 64):=match p with panLang.Store(Op asm.Add[Var Local k;Const n])(Const z)=>bool_decide(k=strlit "node") &&bool_decide(n=n2w off) &&bool_decide(z=n2w 0)|_=>false end.
Definition YcHc(p:prog 64):=match p with Seq a(Seq b _) =>clear_mark 160 a&&clear_mark 168 b|_=>false end.
Definition YcHd:=[conditional_no;conditional_no;conditional_yes;conditional_no].
Example clear_pair_route:unique_route(YbpU++YcHd)YcHc YiF clear_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example clear_sites:unique_route[seq_first](clear_mark 160)clear_tail(clear_cell 160) /\ unique_route[seq_second;seq_first](clear_mark 168)clear_tail(clear_cell 168).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcHe {F}g a b(s t:state 64 F)p:child_run(If g a b)s p t ->s=t.
Proof. inversion 1;reflexivity. Qed.
Lemma YcHf {F}(start s:state 64 F):code start=Yi -> (forall row,reached QG.entry_call start YiF row ->YcHP row) ->reached QG.entry_call start clear_tail s ->exists node,Ya s(strlit "node")node/\w2n node+176<=scratchStart.
Proof.
intros C Inputs Site;destruct(YeX _ _ _ _ _ _ clear_pair_route C Site)as(row&Seen&Path).
destruct(YcHQ row s YcHd _ Path)as(d&Prefix&Tail).
destruct(Inputs row Seen)as(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Cap).
destruct(YcHL row d live node key len floor(YN _ _ C _ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&_).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &E4&_& <-).
destruct(YcHR _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcHR _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcHe in E3,E4;subst u3 u4.
destruct(Tree node Member)as(_&_&Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt)as(Room&_);exists node;auto.
Qed.
Theorem YcHg {F}(start s:state 64 F)off node:code start=Yi -> (forall row,reached QG.entry_call start YiF row ->YcHP row) ->List.In off[160;168] ->reached QG.entry_call start(clear_cell off)s ->Ya s(strlit "node")node ->w2n node+176<=scratchStart.
Proof.
intros C Inputs[<-|[<-|[]]]Site Nn.
- destruct(YeX _ _ _ _ _ _(proj1 clear_sites)C Site)as(pre&At&p&u& [= <-] &Edge&_& <-).
destruct(YcHf start pre C Inputs At)as(n&N&Room);inversion Edge;subst;unfold Ya in Nn;rewrite N in Nn;now injection Nn as<-.
- destruct(YeX _ _ _ _ _ _(proj2 clear_sites)C Site)as(pre&At&p&u& [= <-] &E1&p2&u2& [= <-] &E2&_& <-).
apply YcHG in E1;[|discriminate];destruct(Ybr _ _ _ _ E1)as(Loc&_).
destruct(YcHf start pre C Inputs At)as(n&N&Room);inversion E2;subst;unfold Ya in Nn;rewrite Loc,N in Nn;now injection Nn as<-.
Qed.
End QSW.
Module QR1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QgM QJ QaZ Qnm QdH QbC Qlv QoR QaP.
Lemma YcHh {F}(s t:state 64 F):Ya s(strlit "node")(n2w 0) ->evaluate(YiF,s)=(None,t) ->t=set_var(strlit "res")(ValWord(n2w 0))(set_var(strlit "go")(ValWord(n2w 0))s).
Proof.
intros Null Run;rewrite erase_reset_site in Run;destruct(Ya5 _ _ _ _ Run)as(mid&Reset&Tail).
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
unfold YaHx in Tail;cbn[YiF outer_step first_loop Yh guestFn__mpt_delete_node_body body]in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail.
change(Ya(set_var(strlit "go")(ValWord(n2w 0))s)(strlit "node")(n2w 0))in Null.
rewrite Null in Tail.
change(evaluate(Assign Local(strlit "res")(Const(n2w 0)),set_var(strlit "go")(ValWord(n2w 0))s)=(None,t))in Tail.
destruct(Yc5 _ _ _ _ Tail)as(v& [= <-] & ->);reflexivity.
Qed.
End QR1.
Module QSX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX QbW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv QoR QpD Qjb.
Import Parameters.
Import QoR QcT QaW QaI Qlv QvA QSz QSJ Qwi QyC.
Definition YcHi {F}(s:state 64 F):=exists w,eval s Yd1=Some(ValWord w) /\w<>n2w 0.
Definition YcHj {F}(start:state 64 F):=forall s t,reached QG.entry_call start YiF s ->YcHP s ->evaluate(YiF,s)=(None,t) ->YcHi t ->YcHP t.
Theorem YcHk {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcGU st) ->YcHj start ->reached QG.entry_call start YOM s ->YcHi s ->YcHP s.
Proof.
intros M Base Trees Step Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->Active.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Ygm _ _ _ D P QG.entry_call start s YOM(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct(YcGX start en M Base Trees Entry)as(node&live&Nd&Closed&Valid).
destruct(YcFY start en M Base Entry)as(key&len&floor&K&L&Lv&Slice&Cap).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists live,node,key,len,floor;split;[exact Nd|split;[exact Valid|split;[exact Closed|split;[exact K|split;[exact L|exact(conj Slice Cap)]]]]].
- inversion Edge;subst.
assert(Run:evaluate(YiF,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 YiF eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Time.
assert(Old:YcHi before)by(exists w;auto).
pose proof(IH(clock start-clock before)ltac:(lia)before At eq_refl Old)as Ready.
assert(Row:reached QG.entry_call start YiF(dec_clock before))by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
exact(Step _ _ Row Ready Run Active).
Qed.
Theorem YcHl {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall st,reached QG.entry_call start setter_body st ->YcGU st) ->YcHj start ->reached QG.entry_call start YiF s ->YcHP s.
Proof.
intros M B Trees Step At;destruct(YkM _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head&Site&Edge).
inversion Edge;subst;apply(YcHk start head M B Trees Step Site);exists w;auto.
Qed.
End QSX.
Module QaKm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ QgS.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgS QgM.
Import QaX QAT Qlv QSJ QbX QSV QSP QSW QLm QY.
Theorem YcHm {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase -> (forall s,reached QG.entry_call start YiF s ->YcHP s) ->YcHA start.
Proof.
intros M B Rows body At;destruct(Ybj6 _ _ body At)as(Visit&_).
split;[intros ext s Push;assert(G:reached QG.entry_call start(YuC ext)s)by(eapply reached_trans;[exact Visit|exact Push]);destruct ext;[exact(YcHb start s M Rows G)|exact(YcHS start s M B Rows G)]|split].
- intros s n Inv Node;exact(YcHY start(delete_start body)s n(proj1 M)Visit Rows Inv Node).
- intros off s n Member Seen Node;apply(YcHg start s off n(proj1 M)Rows Member);[eapply reached_trans;[exact Visit|exact Seen]|exact Node].
Qed.
End QaKm.
Module QaKn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QgS.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QRg QoR Qar QgX QaN QQB QgS QgM.
Import QaX QAT QSJ QbX.
Definition YcHn {F}(ext:bool)(s:state 64 F)(node:word 64):Prop:=let tag:=theWord(memory s node)in if ext then(exists seg sl,Ya s(strlit "seg")seg/\Ya s(strlit "sl")sl) /\tag=n2w 2 else(exists idx,Ya s(strlit "idx")idx/\w2n idx<16) /\tag<>n2w 0/\tag<>n2w 1/\tag<>n2w 2.
Theorem YcHo {F} ext(s t:state 64 F)live node key len floor parent:code s=Yi ->YZ s ->Ya s YbB parent ->Ya s(strlit "node")node ->live node ->YcG7(memory s)live ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->YzV s key len floor ->floor<=scratchStart ->YcHn ext s node ->evaluate(YuC ext,s)=(None,t) ->YcHP t.
Proof.
intros C(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Order&_)Top Nd Member Closed K L Slice Cap Select Run.
assert(Fields:QgS.push_locals s ext).
{ split;[now exists node|destruct ext;cbn in Select|-*;[exact(proj1 Select)|destruct Select as((i&Ix&_) &_);now exists i]]. }
pose proof(YcFy ext s t fp sp parent key len floor C Sp Fp Order Top Fields Run ltac:(lia)Slice)as KeyFrame.
assert(Post:YcG7(memory t)live/\ exists child,Ya t(strlit "node")child/\YfX live child).
{ destruct ext.
- destruct Select as((seg&sl&Seg&Sl) &Tag).
exact(YcGg s t live node seg sl parent sp fp C Sp Fp(conj Low Order)Top Nd Seg Sl Closed Member Tag Run).
- destruct Select as((idx&Ix&Strict) &N0&N1&N2).
exact(YcGC s t live node idx parent sp fp C Sp Fp(conj Low Order)Top Nd Ix Strict Closed Member N0 N1 N2 Run). }
destruct Post as(Tree&child&Child&Valid);exists live,child,key,len,floor;repeat first[exact Child|exact Valid|exact Tree|exact KeyFrame|exact Cap|split].
- unfold Ya;rewrite(Ybg(strlit "key")(YuC ext)ltac:(destruct ext;reflexivity)s t None Run I);exact K.
- unfold Ya;rewrite(Ybg(strlit "klen")(YuC ext)ltac:(destruct ext;reflexivity)s t None Run I);exact L.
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
Import QG QN QT QU QbX QJ QaX QbW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR QcT QaW QaI Qlv QaQ.
Import Parameters.
Import QyC QoR QgX QgM.
Import QSz QaX QAT Qlv QcT QaW QbX QyC Qt7.
Theorem YcHp {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YOM s ->YLC s YbB=Some One.
Proof.
intros M Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D&P) &Sites&Route).
destruct(Ygm _ _ _ D P QG.entry_call start s YOM(proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s.
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(en&Entry&Path).
destruct Path as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&_& <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
unfold YLC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some(shape_of val)=Some One);f_equal;symmetry;assumption.
- inversion Edge;subst.
assert(Run:evaluate(YiF,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 YiF eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Time.
rewrite(YbG1 YbB YiF eq_refl _ _ None Run I).
exact(IH(clock start-clock before)ltac:(lia)before At eq_refl).
Qed.
Theorem YcHq {F}(start s:state 64 F):mapped start ->reached QG.entry_call start YiF s ->exists w,Ya s YbB w.
Proof.
intros M At;destruct(YkM _ _ _ _ _(proj1 reached_branch_path)(proj1 M)At eq_refl)as(head&Site&Edge).
pose proof(YcHp start head M Site)as S;inversion Edge;subst;unfold YLC in S.
destruct(FLOOKUP(locals head)YbB)as[v|]eqn:L;[|discriminate];injection S as Sh.
destruct(YfI v Sh)as[parent ->];exists parent;exact L.
Qed.
End QaKo.
Module QaKp.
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
Import QiB QbX QaM QaX QaN QbN.
Fixpoint conditional_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed key a&&conditional_slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&conditional_slot_route key rest b|conditional_yes::rest,If _ a _=>conditional_slot_route key rest a|conditional_no::rest,If _ _ b=>conditional_slot_route key rest b|_,_=>false end.
Theorem YcHr {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->conditional_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfE _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;first[apply andb_true_iff in Frame as(Safe&Next)|rename Frame into Next];rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(Ybg _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4u;exact Safe.
+destruct(Ymq _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4u;exact Safe.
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
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS QQe.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgX QgS QgM.
Import QSg QSz QaX QAT Qlv QbX QSP QaKo QaKp QQe.
Definition YcHs ext:=if ext:bool then YbpU++YcHZ else YcHN++[declaration_tail].
Definition YcHt ext:=if ext:bool then YcEo else(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end).
Lemma YcHu ext:unique_route(YcHs ext)(YcHt ext)YiF(YuC ext).
Proof. destruct ext;vm_compute;repeat split;reflexivity. Qed.
Theorem YcHv {F}(start s:state 64 F)ext:mapped start ->reached QG.entry_call start(YuC ext)s ->exists parent,Ya s YbB parent.
Proof.
intros M At;destruct(YeX _ _ _ _ _ _(YcHu ext) (proj1 M)At)as(row&Seen&Path).
destruct(YcHq start row M Seen)as(parent&Word);exists parent;unfold Ya.
rewrite(YcHr _ _ _ _ YbB _ _(YcHu ext)ltac:(destruct ext;reflexivity) (YN _ _(proj1 M)_ _ Seen)Path);exact Word.
Qed.
End QaKq.
Module QaKr.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav QG Qlc QiZ QCF Quj QAR Qf7.
Import FrameIterationWork Qa3.
Import QCl Qai Qcc Qcy Qb6 QgS.
Definition YcHw(p:prog 64):=match p with DecCall k _ f _ _=> (bool_decide(k=strlit "fr") ||bool_decide(k=strlit "fr2")) &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example delete_push_excludes_writers:forallb(YaD YcHw Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_push_excludes_initializers:forallb(YaD YcHw Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcHx {F}(s u:state 64 F)p lower:mapped s ->base_addr s=n2w sourceBase ->YC QG.entry_call s lower ->YB QG.entry_call s lower ->YcHw p=true ->reached QG.entry_call s p u ->lower<=clock u ->YZ u.
Proof.
apply(Yld YcHw s u p lower delete_push_excludes_writers delete_push_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem YcHy {F}(start s:state 64 F)ext:mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start(YuC ext)s ->YZ s.
Proof.
intros M B Sites At;destruct(Yfa _ M B(Yfb _(proj1 M)Sites))as(Standalone&Pairs).
apply(YcHx start s(YuC ext)0 M B Standalone Pairs);[destruct ext;reflexivity|exact At|apply N.le_0_l].
Qed.
End QaKr.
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
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgS.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgS QgM.
Import QaX QAT Qlv QbX QaKq.
Fixpoint lexical_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):= (if mark p then[[]]else[]) ++match p with|Seq a b=>List.map(cons seq_first)(lexical_paths mark a)++List.map(cons seq_second)(lexical_paths mark b) |If _ a b=>List.map(cons conditional_yes)(lexical_paths mark a)++List.map(cons conditional_no)(lexical_paths mark b) |Dec _ _ _ b=>List.map(cons declaration_tail)(lexical_paths mark b) |DecCall _ _ _ _ b=>List.map(cons binding_tail)(lexical_paths mark b) |_=>[]end.
Lemma YcHz {F} ds mark p(s:state 64 F)q t:mark q=true ->follows_route ds p s q t ->List.In ds(lexical_paths mark p).
Proof.
revert p s;induction ds as[|d ds IH];intros p s Mark Path.
- destruct Path as[->_];destruct q;cbn[lexical_paths];rewrite Mark;left;reflexivity.
- destruct Path as(b&u&Child&_&Next);specialize(IH b u Mark Next).
destruct d,p;try discriminate Child;injection Child as<-;cbn[lexical_paths];apply List.in_or_app;right;first[apply List.in_map;exact IH|apply List.in_or_app;first[left;apply List.in_map;exact IH|right;apply List.in_map;exact IH]].
Qed.
Theorem YcI0 {F} ds ext(row st:state 64 F):follows_route ds YiF row(YuC ext)st ->ds=YcHs ext.
Proof.
intro Path;pose proof(YcHz ds(YcHt ext)YiF row(YuC ext)st ltac:(destruct ext;reflexivity)Path)as In.
assert(Only:lexical_paths(YcHt ext)YiF=[YcHs ext])by(destruct ext;vm_compute;reflexivity).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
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
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC QgS.
Import lemmas.
Import Qlv QoR Qjb.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QaC QaN QgS QgM.
Import QaX QAT Qlv QSJ QbX QdH Qnm QoM QSX.
Definition YcI1 {F} p(s:state 64 F):=forall ds ext st u,follows_route ds p s(YuC ext)st ->evaluate(YuC ext,st)=(None,u) ->YcHP u.
Definition YcI2 {F}(t:state 64 F):=inactive(strlit "go")t \/YcHP t.
Definition YcI3 {F} p:=forall(s t:state 64 F),inactive(strlit "go")s ->YcI1 p s ->evaluate(p,s)=(None,t) ->YcI2 t.
Lemma YcI4 {F} d p(s:state 64 F)b u:descend d p=Some b ->child_run p s b u ->YcI1 p s ->YcI1 b u.
Proof. intros H E P ds ext st last Path Run;apply(P(d::ds)ext st last);[exists b,u;auto|exact Run]. Qed.
Lemma YcI5 {F} p:QaN.framed(strlit "go")p=true ->@YcI3 F p.
Proof. intros H s t Z _ E;left;unfold inactive,Ya;rewrite(Ybg _ _ H _ _ _ E I);exact Z. Qed.
Lemma YcI6 {F} ext:@YcI3 F(YuC ext).
Proof. intros s t _ Post E;right;apply(Post[]ext s t);[split;reflexivity|exact E]. Qed.
Lemma exit_seq {F} a b:QaN.framed(strlit "go")a=true ->@YcI3 F b ->@YcI3 F(Seq a b).
Proof.
intros H Next s t Z Post E;destruct(Ya5 _ _ _ _ E)as(u&A&B).
apply(Next u t);[unfold inactive,Ya;rewrite(Ybg _ _ H _ _ _ A I);exact Z|eapply(YcI4 seq_second(Seq a b)s b u);[reflexivity|apply seq_right_run,A|exact Post]|exact B].
Qed.
Lemma YcI7 {F} g a b:@YcI3 F a ->@YcI3 F b ->@YcI3 F(If g a b).
Proof.
intros A B s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(branch_run g a b s w G)as Edge;destruct(negb _).
- exact(A s t Z(YcI4 conditional_yes(If g a b)s a s eq_refl Edge Post)E).
- exact(B s t Z(YcI4 conditional_no(If g a b)s b s eq_refl Edge Post)E).
Qed.
Definition YcI8(k:mlstring):=k<>strlit "go" /\k<>strlit "node" /\k<>strlit "key" /\k<>strlit "klen".
Lemma YcI9 {F} (s t:state 64 F)k:YcI8 k ->YcI2 t ->YcI2(YcX s t k).
Proof.
intros(G&Nn&K&L)[Z|(live&n&key&len&floor&N&Live&Tree&Key&Len&Slice&Cap)].
- left;apply YcJ;assumption.
- right;exists live,n,key,len,floor;split;[now apply YcJ|split;[exact Live|split;[exact Tree|split;[now apply YcJ|split;[now apply YcJ|exact(conj Slice Cap)]]]]].
Qed.
Lemma YcIA {F} k sh e q:YcI8 k ->@YcI3 F q ->@YcI3 F(Dec k sh e q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate];destruct(evaluate(q,_))as[r u]eqn:R;injection E as -> <-.
apply YcI9;[exact Bind|eapply Next;[| |exact R]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcI4 declaration_tail(Dec k sh e q)s q _);[reflexivity|apply dec_run;eassumption|exact Post].
Qed.
Lemma YcIB {F} k sh f args q:YcI8 k ->@YcI3 F q ->@YcI3 F(DecCall k sh f args q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
apply YcI9;[exact Bind|eapply Next;[| |exact Body]].
- unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(YcI4 binding_tail(DecCall k sh f args q)s q _);[reflexivity|eapply continuation_run;eassumption|exact Post].
Qed.
Theorem YcIC {F}:@YcI3 F YaHx.
Proof.
unfold YaHx,YiF,outer_step;cbn[first_loop Yh guestFn__mpt_delete_node_body body].
repeat first[apply YcI5;reflexivity|exact(YcI6 true)|exact(YcI6 false)|apply exit_seq;[reflexivity|]|apply YcI7|apply YcIA;[repeat split;discriminate|]|apply YcIB;[repeat split;discriminate|]].
Qed.
Theorem YcID {F}(s t:state 64 F):YcI1 YiF s ->evaluate(YiF,s)=(None,t) ->YcHi t ->YcHP t.
Proof.
intros Post E Active;rewrite erase_reset_site in E,Post;destruct(Ya5 _ _ _ _ E)as(u&Reset&Tail).
assert(Sub:YcI1 YaHx u)by(eapply(YcI4 seq_second(Seq(Assign Local(strlit "go") (Const(n2w 0)))YaHx)s YaHx u);[reflexivity|apply seq_right_run,Reset|exact Post]).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate].
assert(Z:inactive(strlit "go")(set_var(strlit "go")(ValWord(n2w 0))s))by(unfold inactive,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcIC _ t Z Sub Tail)as[Stop|Done];[|exact Done].
destruct Active as(w&Test&NZ);unfold inactive,Ya in Stop;cbn[Yd1 Yvt eval]in Test;rewrite Stop in Test;injection Test as<-;exfalso;apply NZ;reflexivity.
Qed.
End QaKt.
Module QaKu.
Import Qb6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS Qyu.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QaQ.
Import Parameters.
Import QoR QgS QgM.
Import QSG QSg QSz Qyu QaX QAT Qlv QSJ QbX QaKn QaKq QaKr.
Lemma YcIE {F} ds p(s:state 64 F)q t root start:reached root start p s ->follows_route ds p s q t ->reached root start q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R Path;[destruct Path as[<- <-];exact R|].
destruct Path as(b&u&_&Edge&Tail);eapply IH;[eapply reached_child;[exact R|exact Edge]|exact Tail].
Qed.
Theorem YcIF {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start YiF row ->YcHP row ->follows_route(YcHs false)YiF row(YuC false)st ->evaluate(YuC false,st)=(None,t) ->YcHP t.
Proof.
intros M B Pairs Seen(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling)Path Run.
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcHv start st false M At)as(parent&Top).
pose proof(YcHy start st false M B Pairs At)as Arenas.
destruct(YcHQ row st[conditional_no;conditional_no;conditional_no;declaration_tail]_ Path)as(d&Prefix&Tail).
destruct(YcHL row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &E3&p4&u4& [= <-] &Decl&_& <-).
destruct(YcHR _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(NotLeaf& ->).
destruct(YcHR _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(NotExt& ->).
apply YcHH in E3 as Same;[|discriminate];destruct Same as(-> &_).
assert(Site:reached QG.entry_call start YcEj d).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply YcIE;[exact Seen|exact Prefix]|exact E1]|exact E2]|exact E3]. }
destruct(YcHO start d M B Site)as(k&n&lv&Ks&Ls&Level&Strict).
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key;pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
unfold Ya in Ks,Ls;rewrite Key in Ks;injection Ks as<-;rewrite Len in Ls;injection Ls as<-.
destruct(Tree node Member)as(_&_&Br);rewrite TagMem in Br;destruct(Br Nonzero NotLeaf NotExt)as(Room&_).
inversion Decl;subst.
match goal with H:eval _ _=Some ?v|- _=>destruct(YcEk _ key lv(w2n len)node scratchStart v Key Level Nd(proj2 KeySlice)Strict Room H)as(_&_&_&idx&Ix&Small)end.
eapply(YcHo false _ t live node key len floor parent);[exact(YN _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member|exact Tree| | |exact KeySlice|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- split;[exists idx;exact(conj Ix Small)|change(theWord(memory d node)<>n2w 0/\theWord(memory d node)<>n2w 1/\theWord(memory d node)<>n2w 2);rewrite TagMem;auto].
Qed.
End QaKu.
Module QaKv.
Import Qb6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN QIh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ QgS QQe.
Import lemmas.
Import Qlv Qs0 QoR.
Import Parameters.
Import QoR Qlv QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgS QgM.
Import QSG QSg QaX QAT Qlv QSJ QbX QSP QaKn QaKq QaKr QaKu Q84 QQe.
Theorem YcIG {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->reached QG.entry_call start YiF row ->YcHP row ->follows_route(YcHs true)YiF row(YuC true)st ->evaluate(YuC true,st)=(None,t) ->YcHP t.
Proof.
intros M B Pairs Seen(live&node&key&len&floor&Node&Live&Closed&K&L&Slice&Ceiling)Path Run.
pose proof(YcIE _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcHv start st true M At)as(parent&Top).
pose proof(YcHy start st true M B Pairs At)as Arenas.
destruct(YcHQ row st YcHZ _ Path)as(d&Prefix&Tail).
destruct(YcHL row d live node key len floor(YN _ _(proj1 M)_ _ Seen)Node Live Closed Slice Prefix)as(Member&Nonzero&Nd&Tag&TagMem&Tree&KeySlice&_&Vars).
destruct Tail as(p&u& [= <-] &E1&p2&u2& [= <-] &E2&p3&u3& [= <-] &D1&p4&u4& [= <-] &D2&p5&u5& [= <-] &Bind&p6&u6& [= <-] &Cond&_& <-).
destruct(YcHR _ _ _ _ _ 1 Tag E1 ltac:(discriminate))as(_& ->).
destruct(YcHa _ _ _ _ _ 2 Tag E2 ltac:(discriminate))as(IsExt& ->).
destruct(Tree node Member)as(_&Ext&_);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl)as(Room&_).
assert(DispatchCode:code d=Yi).
{ unfold YbpU in Prefix;destruct Prefix as(b&v1&_&P1&b2&v2&_&P2&b3&v3&_&P3&b4&v4&_&P4&b5&v5&_&P5&_& <-).
exact(YfE _ _ _ _(YfE _ _ _ _(YfE _ _ _ _(YfE _ _ _ _(YfE _ _ _ _(YN _ _(proj1 M)_ _ Seen)P1)P2)P3)P4)P5). }
assert(Cu:code u4=Yi)by(exact(YfE _ _ _ _(YfE _ _ _ _ DispatchCode D1)D2)).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)as(b&ls&rt&val&z& (vs&Args&Look&Ticks) &Call& ->).
rewrite Cu in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs b ls rt Look(set_locals ls(dec_clock u4))z _ Cu Call)as Obs.
assert(Memory:memory z=memory u4)by(exact(f_equal fst Obs)).
assert(Slice4:YzV u4 key len floor)by(inversion D1;subst;inversion D2;subst;exact KeySlice).
pose proof(YcFv(set_locals ls(dec_clock u4))z b _ key len floor(fun _=>False)Call Slice4 ltac:(intros a _;rewrite Memory;reflexivity)ltac:(intros a _ Bad;exact Bad))as SliceZ.
pose proof(Vars(strlit "key")key ltac:(discriminate)ltac:(discriminate)K)as Key.
pose proof(Vars(strlit "klen")len ltac:(discriminate)ltac:(discriminate)L)as Len.
apply YcHH in Cond;[|discriminate];destruct Cond as(-> &_).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v|- _=>let w:=fresh "word" in destruct(YfI v(eq_sym Sh))as(w& ->);clear Sh end.
eapply(YcHo true _ t live node key len floor parent);[exact(YN _ _(proj1 M)_ _ At)|exact Arenas|exact Top| |exact Member| | | |exact SliceZ|exact Ceiling| |exact Run].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd.
- change(YcG7(memory z)live);rewrite Memory;exact Tree.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Len.
- split;[do 2 eexists;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity|change(theWord(memory z node)=n2w 2);rewrite Memory;exact(eq_trans TagMem IsExt)].
Qed.
End QaKv.
Module QaKw.
Import Qb6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv QoR.
Import Parameters.
Import QoR Qlv QvA QaQ.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT Qlv QSJ QbX Qwi QvA QSX QaKs QaKt QaKv QaKu.
Theorem YcIH {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->YcHj start.
Proof.
intros M Base Pairs row t Seen Inputs Run On;eapply(YcID row t);[|exact Run|exact On].
intros ds ext st u Path Push;pose proof(YcI0 ds ext row st Path)as ->.
destruct ext;[exact(YcIG start row st u M Base Pairs Seen Inputs Path Push)|exact(YcIF start row st u M Base Pairs Seen Inputs Path Push)].
Qed.
Theorem YcII {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yhl start ->(forall s,reached QG.entry_call start setter_body s ->YcGU s) ->forall row,reached QG.entry_call start YiF row ->YcHP row.
Proof.
intros M B Pairs Trees row At;exact(YcHl start row M B Trees(YcIH start M B Pairs)At).
Qed.
End QaKw.
Module QTk.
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
Import QJ Qag QmQ Qav Qqp Qdc QaS Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 Qan Qfd QGF.
Definition YcIJ(p:prog 64):=match p with DecCall k _ f _ _=> (bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")|_=>false end.
Example trie_allocation_checks:List.forallb(YaD YcIJ YI1)(functions guestAst)=true/\ List.forallb(YaD YcIJ writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcIK {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcIJ YI1 a=true ->YcIJ p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 trie_allocation_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcIL {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcIJ p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YaJ(Yg2 out)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIK YgO _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcIK YnI _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcIK Yn3 _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcIK mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcIK YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcFl d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcIJ(proj2 trie_allocation_checks)p u T5 Mark)as(Val&Span).
assert(Floor:YaJ(w2n YG)(globals u)).
{ destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Yom YGs c(w2n YG) (proj1 Mc)_ YcIJ(proj2 trie_allocation_checks)Marks Pure(Ybxj entry a b c M0 Base Mem Sha Sponge)p u T3 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
exists out;split;[|split;[exact Val|]];cycle 1.
- destruct Span as(h&H&Low&HighBound);destruct Floor as(h2&H2&Low2&_);rewrite H in H2;injection H2 as<-.
exists h;split;[exact H|unfold Yg2;lia].
- unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_scratch_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QTk.
Module QRN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qwp Qr9.
Import Parameters.
Import Qwi Qr9 QoR QgM.
Import QaX QAT QbX Qwi Qwp QGF.
Definition YcIM {F}(s:state 64 F)(handle:word 64):=exists hp root sec live out,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ w2n handle+16<=w2n hp/\Yg2 out<=w2n handle/\(forall n,live n ->Yg2 out<=w2n n) /\ holds(YcGF handle root sec)(memory s) /\YcG6(w2n hp)(memory s)live/\YfX live root.
Lemma YcIN {F}(s:state 64 F)handle:Ya s(strlit "m")handle ->YcIM s handle ->YcGU s.
Proof. intros H(hp&root&sec&live&out&Ptr&Hash&Rest);exists hp,handle,root,sec,live,out;auto. Qed.
End QRN.
Module QaKx.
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
Import QT QN Qae Qad QcB QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKd Qa4 QaKe.
Theorem YcIO {F}(s t:state 64 F)hp ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->exists dst last,FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\Yn t last/\ w2n hp<=w2n dst/\w2n dst+16<=w2n last<=w2n Yy.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(YcFd YcFe _ s t hp ret eq_refl C H Hi E)as Prefix.
destruct(allocation_result YcFe hp(globals s))as[out gs].
destruct Prefix as(u&Gu&Ptr& (Low&Upper) &Cu&Tail).
destruct(YaG YcFg _ u t ret eq_refl Tail)as(b&Alloc&Next).
destruct(Ytu u b _ 40 out Cu Ptr Upper eq_refl Alloc)as(Room&High&Al&Gb).
set(after_hash:=Yac out(n2w 40))in*.
assert(Hb:Yn b after_hash)by(unfold Yn;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu)as Cb.
destruct(YaG YcFh _ b t ret eq_refl Next)as(z&Key&End).
destruct(Ytu b z _ 16 after_hash Cb Hb High eq_refl Key)as(Room2&High2&Al2&Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key)Cb)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)YcFf=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(YbU k _(YbM k 6)_ Q z t _ Cz End). }
exists after_hash,(Yac after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yn;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End QaKx.
Module QaKy.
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
Import QJ Qag Qav Qqp Qdc Qce QaS QbH Qaq Qak ProtectedGlobal QaM QaA.
Import QkH QaKx.
Example mpt_index_checks:List.forallb(entry_ok(strlit "mpt_key_scratch")YsS)(functions guestAst)=true/\ keeps_key(strlit "mpt_key_scratch")YsS YGr=true/\ List.forallb(YaD YcFk YcFj)(functions guestAst)=true/\ excludes_site YcFk YcFj YGr=true/\ check_marks[]YGr=true/\Yg8 YGr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YcIP {F}(s t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YD5,s)=(None,t) ->exists out,w2n hp<=w2n out/\forall observer,List.forallb(YaD observer writer_family)(functions guestAst)=true ->forall p u,reached YGr t p u ->observer p=true ->FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\YaJ(w2n out+16)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Ct.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YcIO(set_locals ls(dec_clock s))z hp val C Ptr Hi Eval)as(out&last&Out&Last&Lo&End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_index_checks as(Closed&Safe&Ex&Pure&Marks&Writes).
split;[rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(Yom YGr _(w2n out+16)Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(YaR _ _ Ex _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End QaKy.
Module QaKz.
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
Import QJ Qag QmQ Qav Qdc QaS ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbq Qar QzR Qbs QG Qd4 QaKy.
Definition YcIQ(p:prog 64):=match p with DecCall k _ f _ _=> ((bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")) ||(bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word"))|_=>false end.
Example index_workspace_checks:List.forallb(YaD YcIQ YI1)(functions guestAst)=true/\ List.forallb(YaD YcIQ writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YcIR {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YcIQ YI1 a=true ->YcIQ p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaR _ _(proj1 index_workspace_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem YcIS {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcIQ p=true ->reached QG.entry_call start p u ->exists out,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord out) /\ FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaJ(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIR YgO _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcIR YnI _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcIR Yn3 _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcIR mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcIR YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
destruct(YcIP d e hp(proj1 Md)Ptr Hi Mpt)as(out&_&Stable).
destruct(Stable YcIQ(proj2 index_workspace_checks)p u T5 Mark)as(Val&Span).
exists out;split;[|exact(conj Val Span)].
unfold YcC;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed&Safe&_).
rewrite<-(proj2(Yaf _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End QaKz.
Module QaL0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qwp.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QTk Qwp QGF QaKz Qbe.
Definition YcIT {F}(s:state 64 F)h:=exists hp out dst,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\holds(YcGF h(n2w 0)(n2w 0))(memory s).
Theorem YcIU {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_mpt_new)s ->Ya s(strlit "root_node")(n2w 0) ->Ya s(strlit "secured")(n2w 0) ->evaluate(Yh guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->exists h,ret=ValWord h/\YcIT t h.
Proof.
intros M B Site R S Run.
destruct(YcIL start s(Yh guestFn_mpt_new)M B eq_refl Site)as(out&_&Hash&hp&Ptr&Low&Hi).
destruct(YcIS start s(Yh guestFn_mpt_new)M B eq_refl Site)as(dst&_&Key&hp2&Ptr2&IndexLow&_).
rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(YcGH s t hp _ _ ret(YN _ _(proj1 M)_ _ Site)Ptr Hi R S Run)as((Ret&Room&_&G&_) &Handle).
exists hp;split;[exact Ret|exists(Yac hp(n2w 16)),out,dst;rewrite G,!FLOOKUP_UPDATE].
exact(conj eq_refl(conj Hash(conj Key(conj Room(conj Low(conj IndexLow Handle)))))).
Qed.
End QaL0.
Module QaL1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX.
Definition YcIV:=match Yh guestFn_build_mpt_indexed with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcIW:=match YcIV with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition YcIX(p:prog 64):=match p with Dec i _ _(Seq(While _(DecCall k _ f _ _))_)=>bool_decide(i=strlit "i") &&bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Example installed_index_init:unique_route[binding_tail]YcIX YcIV YcIW.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaL0.
Theorem YcIY {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcIW st ->exists handle,Ya st(strlit "m")handle/\YcIT st handle.
Proof.
intros M B At;destruct(YeX _ _ _ _ _ _ installed_index_init(proj1 M)At)as(s&Site&p&u& [= <-] &Edge&_& <-).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
destruct(Ymq _ _ _ _ _ _ _ _ _ _ installed_index_init C Edge)as(pc&ls&rt&v&z&Enter&Run& ->).
destruct Enter as(vs&Args&Look&Pos);cbn[OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
assert(Look0:=Look);unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Entry:reached QG.entry_call start(Yh guestFn_mpt_new)entry).
{ eapply reached_child;[exact Site|apply bound_run with(rt:=One);eexists;split;[reflexivity|exact(conj Look0 Pos)]]. }
assert(Root:Ya entry(strlit "root_node")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sec:Ya entry(strlit "secured")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcIU start entry z _ M B Entry Root Sec Run)as(handle& -> &Owned).
exists handle;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Owned].
Qed.
End QaL1.
Module QaL2.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX Qwi QvA QRN Qa6P.
Lemma YcIZ {F}(s:state 64 F)h k a b c d ls rt:code s=Yi ->Ya s k h ->YcIM s h ->QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d]setter_body ls rt ->YcGU(set_locals ls(dec_clock s)).
Proof.
intros C H Own(vs&Args&Look&_);cbn[OPT_MMAP]in Args;change(eval s(Var Local k))with(FLOOKUP(locals s)k)in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yb27 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
apply(YcIN _ h);[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Own].
Qed.
End QaL2.
Module QaL3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QaL1 Quz.
Definition indexed_set_call:=match YhA with DecCall _ _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f[Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark YhA indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YtR:=match YcIW with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YcIa:=match indexed_set_call with panLang.Call _ _ args=>args|_=>[]end.
End QaL3.
Module QTQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qwp QyZ Qr9 QyY Qaa QaS.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QyZ Qwp QGF QaS QRN Qgh QFS Qbe.
Definition YcIb {F}(s:state 64 F)h:=exists hp out dst root sec live,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp/\ Yg2 out<=w2n h/\w2n dst+16<=w2n h/\(forall n,live n ->w2n h+16<=w2n n) /\ holds(YcGF h root sec)(memory s) /\YcG6(w2n hp)(memory s)live/\YfX live root.
Lemma YcIc {F}(s:state 64 F)h:YcIb s h ->YcIM s h.
Proof.
intros(hp&out&dst&root&sec&live&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Tree&Valid).
exists hp,root,sec,live,out;split;[exact Ptr|split;[exact Hash|split;[exact Room|split;[exact Low|split;[intros n In;pose proof(NodeLow n In);lia|exact(conj Handle(conj Tree Valid))]]]]].
Qed.
Theorem YcId {F}(s t:state 64 F)h dst w ret:code s=Yi ->YcIb s h ->YaJ(w2n dst+16)(globals s) ->FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->Ya s(strlit "dst")dst ->Ya s(strlit "w")w ->evaluate(Y01,s)=(Some(panSem.Return ret),t) ->YcIb t h.
Proof.
intros C(hp&out&d&root&sec&live&Ptr&Hash&Key&Room&Low&IndexLow&NodeLow&Handle&Tree&Valid) (hp2&P2&_&Hi)Dst D W E;rewrite Ptr in P2;injection P2 as<-;rewrite Dst in Key;injection Key as<-.
pose proof(w2n_lt hp)as Limit;destruct(YbEM s t dst w ret C D W ltac:(lia)E)as(k&B&_&G&Outside).
exists hp,out,dst,root,sec,live;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(YcGF h root sec));[|exact Handle];intros a[->| ->];apply Outside;right;[lia|rewrite Yq by lia;lia]|split;[|exact Valid]].
eapply(holds_local(YcGJ hp live));[|exact Tree].
intros a(_&n&In& [->|[->|(i&Idx& ->)]]);apply Outside;right;pose proof(NodeLow n In)as Above;destruct(Tree n In)as(Header&_);assert(Cap:w2n Yy+176<dimword 64)by(vm_compute;reflexivity); [lia|rewrite Yq by lia;lia|unfold QyY.slot_address;rewrite Yq by lia;lia].
Qed.
End QTQ.
Module QaL4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QvA QaQ.
Import Parameters.
Import Qwi QoR QgM.
Import QaX QAT QbX Qwi QvA Quz QFS QaL3 QTQ QaKz QaL2 QaKu.
Lemma YcIe {F}(start row st:state 64 F)h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhA row ->Ya row(strlit "m")h ->Ya row(strlit "i")i ->YcIb row h ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->Ya st(strlit "m")h/\YcIb st h.
Proof.
intros M B Seen H Ix Own(b&en& [= <-] &Bind&b2&en2& [= <-] &SeqEdge&_& <-).
pose proof(YN _ _(proj1 M)_ _ Seen)as C.
inversion SeqEdge;subst;destruct(Ymq _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc&ls&rt&val&z& (vs&Args&Look&_) &Run& ->).
destruct(YcIS start row YhA M B eq_refl Seen)as(dst&_&Key&Floor).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(YcId entry z h dst i val C Own Floor Key D W Run)].
Qed.
Theorem YcIf {F}(start head row st:state 64 F)h ls rt:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtR head ->Ya head(strlit "m")h ->YcIb head h ->child_run YtR head YhA row ->follows_route[binding_tail;seq_first]YhA row indexed_set_call st ->QJ.entry_call st(strlit "mpt_set")YcIa setter_body ls rt ->YcGU(set_locals ls(dec_clock st)).
Proof.
intros M B Seen H Forest Edge Path Enter.
pose proof(reached_child _ _ _ _ _ _ Seen Edge)as Row;pose proof(YcIE _ _ _ _ _ _ _ Row Path)as Site.
assert(W:exists i,Ya row(strlit "i")i).
{ inversion Edge;subst.
match goal with G:eval head _=Some(ValWord _) |- _=>cbn[eval]in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[i]| |]|]eqn:Ix;try discriminate G;exists i;exact Ix end. }
assert(L:locals row=locals head)by(inversion Edge;subst;reflexivity).
assert(Fo:YcIb row h)by(inversion Edge;subst;exact Forest).
destruct W as(i&Ix);destruct(YcIe start row st h i M B Row ltac:(unfold Ya;rewrite L;exact H)Ix Fo Path)as(Hm&Ready).
eapply(YcIZ st h(strlit "m"));[exact(YN _ _(proj1 M)_ _ Site)|exact Hm|exact(YcIc _ _ Ready)|exact Enter].
Qed.
End QaL4.
Module QaL5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX.
Lemma YcIg {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcX s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End QaL5.
Module QaL6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QbX QJ QaX QbW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QcT QaW Qdk QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QcT QaW QbX Qdk QaL1 QaL3.
Definition YcIh(p:prog 64):=match p with DecCall k _ f _(Seq a _)=>bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word") &&indexed_set_mark a|_=>false end.
Definition YcIi(p:prog 64):=match p with While _ row=>YcIh row|_=>false end.
Definition YcIj:=match YcIW with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YcIk(p:prog 64):=match p with Seq w _=>YcIi w|_=>false end.
Example indexed_loop_sites:YBi YcIi(YjT YcIi)Ymx/\ Ye1(YjT YcIi)QG.entry_call=[YcIj;YtR] /\ unique_route[declaration_tail]YcIk YcIW YcIj.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example index_loop_parents:Yq5 YcIh YtR.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaL6.
Module Q3G.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaW QvA QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaW QbX QvA QRN QaL3.
Definition YcIl(p:prog 64):=match p with panLang.Call _ _[Var Local k;_;_;_;_]=>bool_decide(k=strlit "state_mpt") ||bool_decide(k=strlit "mpt")|_=>false end.
Example all_setter_call_classes:forallb(fun p=>indexed_set_mark p||YcIl p)(Ye1(YcF9(strlit "mpt_set"))QG.entry_call)=true/\ Ye1 indexed_set_mark QG.entry_call=[indexed_set_call].
Proof. vm_compute;split;reflexivity. Qed.
Definition YcIm {F}(start:state 64 F):=forall kind k a b c d s,k=strlit "state_mpt" \/k=strlit "mpt" ->reached QG.entry_call start(panLang.Call kind(strlit "mpt_set")[Var Local k;a;b;c;d])s ->exists h,Ya s k h/\YcIM s h.
End Q3G.
Module Q0k.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QKX.
Import Parameters.
Import Qmh QaB.
Definition YcIn:=match YQ2 with Dec _ _ _(Seq _ tail)=>tail|_=>Skip end.
Lemma YcIo {F}(s t:state 64 F)handle newroot ret:Ya s(strlit "m")handle ->Ya s(strlit "root")newroot ->evaluate(YcIn,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ret=ValWord(n2w 0) /\forall a,memory t a=if decide(a=handle)then Word newroot else memory s a.
Proof.
intros Hm Root E.
change(evaluate(Seq(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG(panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))_ s t ret eq_refl E)as(mid&Write&End).
destruct(header_store s mid(strlit "m")handle 0(Var Local(strlit "root"))newroot Hm Root Write)as(_&Globals&Cells).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate].
split;[exact Globals|split;[reflexivity|intro a;change(memory mid a=if decide(a=handle)then Word newroot else memory s a);rewrite Cells,(proj1 WORD_ADD_0);reflexivity]].
Qed.
End Q0k.
Module Q5A.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaQ QAT.
Import lemmas.
Import asm.
Import alignment.
Import QU.
Import Parameters.
Import Qax QaKT.
Lemma YcIp {F}(s t:state 64 F)hp nib nlen ptr len ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1).
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u& [= <-] &Look&Alloc&Tail& ->).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
apply(Yd8 _ _(n2w 64)_)in Alloc;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as(base&Old&_&_& -> &_);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Old;rewrite Hp in Old;injection Old as<-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x)in Tail end.
assert(K:Ya entry(strlit "nd")hp/\Ya entry(strlit "nib")nib/\Ya entry(strlit "nlen")nlen/\Ya entry(strlit "vptr")ptr/\Ya entry(strlit "vlen")len).
{ unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd&Ni&Nl&P&L);destruct(YcEE entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail)as(Kind&Field&Length).
exact Kind.
Qed.
End Q5A.
