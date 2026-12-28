From Candidate Require Import ProofBatch0004 ProofBatch0005 ProofBatch0000 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0029 ProofBatch0024 ProofBatch0017 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0018 ProofBatch0009 ProofBatch0031 ProofBatch0011 ProofBatch0001 ProofBatch0022 ProofBatch0030 ProofBatch0025 ProofBatch0032 ProofBatch0035 ProofBatch0033 ProofBatch0015 ProofBatch0019 ProofBatch0036 ProofBatch0016 ProofBatch0012 ProofBatch0041 ProofBatch0020 ProofBatch0021 ProofBatch0039 ProofBatch0040 ProofBatch0027 ProofBatch0013 ProofBatch0037 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters Challenge SourceSemantics NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module QxK.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaE observer YlE)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:Yb8L root start lower.
Let Valid p(s:state 64 F):=YpF p /\(lower<=clock s ->Y7 s).
Let Closed p:=excludes_site observer YlE p=true.


End Observed.
Definition YcQ9(p:prog 64):=match p with While(Cmp _(Var Local k)_)_=>bool_decide(k=strlit "go")|_=>false end.
Example frame_loop_observed:YcQ9 Ycc=true. Proof. reflexivity. Qed.
Example frame_observer_writers:forallb(YaE YcQ9 YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example init_excludes_frame:forallb(YaE YcQ9 Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi evaluate.
End QxK.

Module Qlg.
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
Import QiV QY QcW QfD.
Import Qbh QLr QbA.
Definition YaS2 {F}(s:state 64 F)key:option(word 64):=
match FLOOKUP(globals s)key with Some(Val(Word w))=>Some w|_=>None end.
Fixpoint read_frames(depth:nat)(m:YCi)(ev rec:word 64):option(list(word 64*word 64)):=
match depth with O=>None |S rest=>
if bool_decide(Y8 m rec 16=n2w 0)then Some[(ev,rec)]else
option_map(cons(ev,rec))(read_frames rest m(theWord(m rec))(Y8 m rec 8))end.
Lemma YgMA {F} depth(s:state 64 F)ev rec fs:
read_frames depth(memory s)ev rec=Some fs ->spill_chain s ev rec fs.
Proof.
revert ev rec fs;induction depth as[|depth IH];intros ev rec fs Run;cbn[read_frames]in Run;[discriminate Run|].
destruct(bool_decide(Y8(memory s)rec 16=n2w 0))eqn:Root.
- injection Run as <-;constructor;apply bool_decide_spec in Root;unfold Yj;rewrite(loaded_word(memory s)(rec+n2w 16)%w);f_equal;exact Root.
- destruct(read_frames depth(memory s)(theWord(memory s rec))(Y8(memory s)rec 8))as[tail|]eqn:Next;[|discriminate Run].
injection Run as <-;eapply(spill_child _ ev rec _ _(Y8(memory s)rec 16)(Y8(memory s)rec 40)).
+ intro E;assert(Same:bool_decide(Y8(memory s)rec 16=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
+ repeat split;apply loaded_word.
+ exact(IH _ _ _ Next).
Qed.
Lemma Yc3W {F}(s:state 64 F)ev rec fs:
spill_chain s ev rec fs ->forall depth,(length fs<=depth)%nat ->read_frames depth(memory s)ev rec=Some fs.
Proof.
intro Chain;induction Chain as[ev rec K|ev rec parent prev kind msg tail NZ Link Sub IH];intros depth Enough;
destruct depth as[|depth];cbn[List.length]in Enough;try lia;cbn[read_frames].
- unfold Y8,Yj in *;rewrite K;reflexivity.
- destruct Link as(P & R & K & M);unfold Y8,Yj in *;rewrite P,R,K;cbn[theWord].
destruct(bool_decide(kind=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|].
rewrite(IH depth ltac:(lia));reflexivity.
Qed.
Definition Yb3R(m:YCi)(f:word 64*word 64):=
w2n(Y8 m(fst f)64)+w2n(Y8 m(fst f)192)+1+
(if((w2n(Y8 m(snd f)32)=?0) &&negb(w2n(Y8 m(fst f)104)=?0))then 1 else 0).
Definition YeJM(m:YCi)fs:=List.fold_right(fun f n=>Yb3R m f+n)0 fs.
Lemma YeIO {F}(s:state 64 F)p off:w2n(Y8(memory s)p off)=Ybh s p off.
Proof. unfold Y8,Ybh,Yj;destruct(memory s _);reflexivity. Qed.
Lemma YcYd {F}(s:state 64 F)fs:YeJM(memory s)fs=Ygp s fs.
Proof. induction fs as[|f fs IH];[reflexivity|].
change(Yb3R(memory s)f+YeJM(memory s)fs=YG7 s f+Ygp s fs).
unfold Yb3R,YG7,YgO;rewrite !YeIO,IH;reflexivity. Qed.
Definition Yys {F} depth(s:state 64 F):=
match YaS2 s(strlit "ev"),YaS2 s(strlit "cur_cont")with
|Some ev,Some rec=>option_map(YeJM(memory s))(read_frames depth(memory s)ev rec)|_,_=>None end.
Theorem Y0e {F}(s:state 64 F)n:
Yfv s n <->exists depth,Yys depth s=Some n.
Proof.
split.
- intros(ev & rec & fs & E & R & Chain & ->);exists(length fs);unfold Yys,YaS2;rewrite E,R;cbn[ValWord].
rewrite(Yc3W _ _ _ _ Chain _(Nat.le_refl _));cbn[option_map];rewrite YcYd;reflexivity.
- intros(d & Run);unfold Yys,YaS2 in Run.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate Run;
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate Run;
destruct(read_frames d(memory s)ev rec)as[fs|]eqn:Trace;try discriminate Run.
injection Run as <-;exists ev,rec,fs;split;[exact E|split;[exact R|split;[exact(YgMA _ _ _ _ _ Trace)|apply YcYd]]].
Qed.
End Qlg.

Module Qadt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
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
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Import Qlg QbA Qbh Qbq Qeq QdS QjL QAe Qap Qkw Qcc Q8Z.
Import alignment.
Import Parameters.
Definition Ydmx fs(test:word 64->bool):=List.forallb(fun f:word 64*word 64=>
List.forallb(fun off=>test(fst f+n2w off)%w)YaHy &&List.forallb(fun off=>test(snd f+n2w off)%w)YasX)fs.
Lemma YfBq fs test:Ydmx fs test=true <->YUg fs(fun a=>test a=true).
Proof.
unfold Ydmx,YUg,YcQ0,Ybwq;rewrite List.forallb_forall;split;intros H f In;specialize(H f In).
- apply Bool.andb_true_iff in H as[L R];split;intros off In';[exact(proj1(List.forallb_forall _ _)L off In')|exact(proj1(List.forallb_forall _ _)R off In')].
- apply Bool.andb_true_iff;destruct H as[L R];split;apply List.forallb_forall;assumption.
Qed.
Definition YeGB(ev rec:word 64)tail:=
let below:=w2n rec+104 in
(scratchStart<=?w2n ev) && (w2n ev+280<=?scratchEnd) &&aligned 3 ev &&(below<=?w2n ev) &&
Ydmx tail(fun a=>((w2n a<?w2n ev)||(w2n ev+280<=?w2n a)) && (below<=?w2n a)).
Lemma YeGC ev rec tail:YeGB ev rec tail=true <->Yi9 ev rec tail.
Proof.
unfold YeGB,Yi9,YG,Yasi;rewrite !Bool.andb_true_iff,!N.leb_le,YfBq.
unfold YUg,YcQ0,Ybwq;setoid_rewrite Bool.andb_true_iff;setoid_rewrite Bool.orb_true_iff;
setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;tauto.
Qed.
Definition YdYS ev rec tail(base:word 64)cap:=
(w2n base+32*cap<?dimword 64) &&Ydmx((ev,rec)::tail)(fun a=> (w2n a<?w2n base)||(w2n base+32*cap<=?w2n a)).
Lemma Ye96 ev rec tail base cap:YdYS ev rec tail base cap=true <->YaPO ev rec tail base cap.
Proof.
unfold YdYS,YaPO,Ylg;rewrite Bool.andb_true_iff,N.ltb_lt,YfBq;
unfold YUg,YcQ0,Ybwq;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;reflexivity.
Qed.
Definition Ydat(m:QLr.YCi) (scratch:word 64)ev rec tail:=
let base:=Y8 m ev 8 in let sp:=Y8 m ev 16 in let cap:=w2n(Y8 m ev 232)in
YdYS ev rec tail base cap &&(w2n sp<=?cap)&&(0<?cap)&&(cap<=?1024)&&(w2n scratch<=?w2n rec).
Lemma Yg95 {F}(s:state 64 F)ev rec tail hp fp scratch:
YaL s hp fp scratch ->YbK hp fp scratch ->Ydat(memory s)scratch ev rec tail=true ->YQK s ev rec tail.
Proof.
intros(_ & Fp & Sp) (_ & _ & _ & Order & _)H;unfold Ydat in H;rewrite !Bool.andb_true_iff,!N.leb_le,N.ltb_lt,Ye96 in H.
exists(Y8(memory s)ev 8),(Y8(memory s)ev 16),(Y8(memory s)ev 232).
destruct H as((((R & Bound) & Pos) & Cap) & Place);split;[exact R|split;[apply loaded_word|split;[apply loaded_word|split;[apply loaded_word|split;[exact Bound|split;[lia|]]]]]].
exists fp,scratch;auto.
Qed.
End Qadt.

Module Qbeb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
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
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Definition YbOJ n:=8+YabR(N.of_nat n).
Theorem YgTc {F}(s t:state 64 F)tab saved depth r k n:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
check_rollback_run n depth(memory s)tab saved=true ->
evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_truncate)s=Some k ->k<=YbOJ n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride")One(YeB 8)(Seq YRj(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t))in Run.
assert(A:forall v,eval s(YeB 8)=Some v ->forall u o h,
evaluate(Seq YRj(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride")v s)=(o,u) -> o<>Some TimeOut ->
source_work YI(Seq YRj(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->
h<=1+YabR(N.of_nat n)+(1+operand_steps(panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply YaA5;intros exit last j;apply(YkIc(set_var(strlit "stride")v s)last tab saved n depth exit j M);
[apply Yav;[discriminate|exact T]|apply Yav;[discriminate|exact N]|exact Calc]. }
pose proof(Yqr _ _ _ _ s t r k _ A Run Done Work)as Bound.
change(k<=5+(1+YabR(N.of_nat n)+2))in Bound;unfold YbOJ;lia.
Qed.
Theorem Yh7W {F}(s t:state 64 F)tab saved fuel depth r k n:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
rollback_pass_bound fuel depth(memory s)tab saved=Some n ->
evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(Yh guestFn_htab_truncate)s=Some k ->k<=YbOJ n.
Proof. intros M T N Calc;apply(YgTc s t tab saved depth r k n M T N).
exact(Yj6g _ _ _ _ _ _ _ Calc(Nat.le_refl _)). Qed.
End Qbeb.

Module QA3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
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
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Import Qbj QxK Qlg Qadt QbA Qek QQK QEv QEA QbIW QDH Qbq Qcc Q8Z Qbh Qq1 Qbeb.
Import Parameters.
Definition YeuC {F}(s:state 64 F)depth ev rec tail:=
YaS2 s(strlit "ev")=Some ev /\YaS2 s(strlit "cur_cont")=Some rec /\
read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma Ydqh {F}(s:state 64 F)ev rec tail:
YaK s ev rec tail ->exists d,YeuC s d ev rec tail.
Proof.
intros(E & R & Chain);exists(length((ev,rec)::tail));unfold YeuC,YaS2;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(Yc3W _ _ _ _ Chain _(Nat.le_refl _)).
Qed.




Definition YaBl {F} depth(s:state 64 F)n:=match Yys depth s with Some m=>m<?n|None=>false end.
End QA3.

Module QbyB.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import QaM.
Fixpoint has_buffer(p:prog 64):bool:=YbJ3 p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_buffer b
|Seq a b|If _ a b=>has_buffer a || has_buffer b
|_=>false end.
Fixpoint buffer_spine(p:prog 64):bool:=match p with
|Dec _ _ _ b=>buffer_spine b
|DecCall _ _ _ _ b=>(negb(YbJ3 p) || negb(has_buffer b)) && buffer_spine b
|Seq a b=>negb(has_buffer a) && buffer_spine b
|If _ a b=>negb(has_buffer a || has_buffer b)
|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_buffer b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d))in(negb(has_buffer p) || bool_decide(fst d=strlit "_node_rlp_finish")) && buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma all_spines f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) ->
(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YhP7 {F} (u:state 64 F)p s:caller_path YbJ3 YaVo u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YeeF {F} (post:state 64 F->Prop)p s:=forall u,caller_path YbJ3 YaVo u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_buffer p=false ->YeeF post p s.
Proof. intros Missing u P;pose proof(YhP7 u p s P);congruence. Qed.
Lemma Yh2r p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn[has_buffer buffer_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as[o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End QbyB.

Module QbB3.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import QaM.
Import QbyB QbMY.
Local Opaque Yi.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yh guestFn__node_rlp_finish)st ->
YeeF post(Yh guestFn__node_rlp_finish)st.
Definition spine_fact p s:=buffer_spine p=true /\YeeF post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(Yh2r p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs & _ & L & _)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_buffer p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite YiKJ in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yi ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YN _ _ C _ _ R)as Code;destruct H;cbn[buffer_spine]in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as[_ S];split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;[reflexivity|exact H|exact Path]].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn[has_buffer YbJ3];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as[Safe S];destruct(YbJ3(DecCall key sh f args q))eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.


End Transfers.
End QbB3.

Module QbFE.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path YbJ3 YaVo dest.




Lemma YlVc {F} (dest s:state 64 F):buffer_suffix dest Yaxr s ->
FLOOKUP(locals dest)YxJ=FLOOKUP(locals s)YxJ.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ YaVo _|-_=>inversion H;subst end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence || discriminate.
Qed.
End QbFE.

Module QbRM.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE QoA QoO Qna.



Definition Yc30 {F}(s:state 64 F)(e:exp 64):option(word 64):=
match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.


Lemma YgMP {F}(s:state 64 F)e w:eval s e=Some(ValWord w) ->Yc30 s e=Some w.
Proof. intro E;unfold Yc30;rewrite E;reflexivity. Qed.
End QbRM.

Module QcfV.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import Qa88 Qaf QbB3 QbyB QboF QaM.
Import QbFE.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=
match p with
|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end
|Seq first tail=>match evaluate(first,s)with(None,u)=>finish_prefix_payload tail u|_=>None end
|DecCall _ _ _ _ _=>FLOOKUP(locals s)YxJ
|_=>None end.
End QcfV.

Module Qq4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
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
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Import QsE QbfA Qbjk Qagc QiL.
Import QY Qa5 QMS QNk Qgn QbbO QatH QLr Qapk Qak Qat QbkY.
Import words.

Import QbkZ Qbd QaH Qay QatI Qrp QOO.
Import Qbj QxK Qlg Qadt QbA Qek QQK QEv QEA QbIW QDH Qbq Qcc Q8Z Qbh Qq1 Qbeb.
Import Parameters.
Import QA3.
Import Qm0 QbRM QbyB QbB3 QboF Qbd9 Qa6o QbFE Qa88 Qo1 Q2W Qmf Qaf QyF.
Import QcfV Qa3R QbmL.
Import QqN.
Definition Ye3O:=YaVE YaKB Y6T YaHq.
Definition YbO2:=Eval vm_compute in match Ye3O with Some n=>n|None=>0 end.
Lemma YkXj:Ye3O=Some YbO2.
Proof. vm_compute;reflexivity. Qed.










Local Opaque YbQr YcKQ YfgF Ya3h YaVE Y4F Yav4 YcKO.
End Qq4.

Module Qjw.
Import Base.
Import string.
Import mlstring.
Import Qdn Qwv Qx3 QsZ QLY Qxn QsE Qod QqN Qqt Qq4 QMU Q22.
Open Scope N_scope.

Definition YiWF credit := 9+(4+Ybvh)*credit.
Definition YiWD message transaction :=
Ydj3(YlMG YaKB Y6T transaction
(YgSf message Yav4 Ya3h YbO2)).
Definition YkoK credit :=
match YaZ(YawR(YiWF credit))(strlit "process_message_call")with
| None => None
| Some message =>
match Y4F message Yav4 with
| None => None
| Some transaction => Some(YiWD message transaction)
end
end.
Definition YgKk credit :=
option_map(YaTK YaKB Y6T) (YkoK credit).
 
Definition YBY:N:=N.max 16777216 30000000+2.
End Qjw.

Module QDt.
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
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
Definition Yiyl:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq Ycc Yiyl.
End QDt.

Module QcY.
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
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW Qbw QbU QpY.
Import QCC Qky.
Import Qkc QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qa1 Qq1.
Import Qok Qab.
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
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Qok Q6b.
Definition YmQ {F}(s:state 64 F):=exists ev rec,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Definition YSQ:N:=2^65.


Lemma YkUQ {F}(s:state 64 F):YmQ s ->exists n,Yfv s n /\n<=YSQ.
Proof.
intros(ev & rec & E & R & K);exists(Ygp s[(ev,rec)]);split.
- exists ev,rec,[(ev,rec)];repeat split;try assumption;constructor;exact K.
- change(Ybh s ev 64+Ybh s ev 192+1+YgO s ev rec+0<=YSQ).
assert(Max:forall off,Ybh s ev off<2^64).
{ intros off;unfold Ybh;destruct(Yj s ev off)as[w];exact(w2n_lt w). }
specialize(Max 64)as Gas;specialize(Max 192)as Spill;unfold YgO,YSQ;destruct(_ && _)%bool;lia.
Qed.
End QcY.

Module Qxd.
Import Base.
Import Qjw.
Open Scope N_scope.







Import QcY.

Definition Ya1w:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.

Theorem YlQR:
YgKk YSQ=Some Ya1w.
Proof. vm_compute;reflexivity. Qed.
End Qxd.

Module QjV.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qb7Y Qcft Qtt QaH Qay QG Qaj QN Q0M Qcfw QnM.
Import Qxd Qa40.
Open Scope N_scope.

 
Definition YfIE(P:_ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> P input out.
Definition Ydo2 work : Prop := YfIE(fun input out=>Ybf8 input out work).



 
Definition Indexed(k:N) : Prop := exists work,Yf5e work=k /\ Ydo2 work.

 



 




Lemma YcF0 input out v w : v<=w -> Ybf8 input out v -> Ybf8 input out w.
Proof.
intros le bound ctxt s0 k res t work D I E O W.
exact(N.le_trans _ _ _(bound ctxt s0 k res t work D I E O W)le).
Qed.



 













 









 
End QjV.

Module Qd1.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbv QCx Qag QJ Qaf Qao QN QT.
Import Qdf Qh2.
Fixpoint YeM(leaf:prog 64->bool)(callee:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>YeM leaf callee a &&YeM leaf callee b
|While _ b=>ordinary_with_bytes b &&YeM leaf callee b
|Dec _ _ _ b=>YeM leaf callee b
|DecCall _ _ f _ b=>callee f &&YeM leaf callee b
|Call(Some(dst,None))f _=>local_destination dst &&callee f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->YdX root start P p.
Hypothesis calls:forall p f args,callee f=true ->YJ p f args ->YcC root start P p f args.
Theorem YxF p:YeM leaf callee p=true ->YdX root start P p.
Proof.
induction p;cbn[YeM];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YdNf;[exact same|auto].
- rewrite andb_true_iff;intros(A & B);apply YadS;auto.
- rewrite andb_true_iff;intros(A & B);apply YeSU;auto.
- rewrite andb_true_iff;intros(K & B);apply Yb6S;[exact same|exact K|auto].
- lazymatch goal with |-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L & K);apply YaYm;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q);apply YaC6;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
End Qd1.

Module Qv5.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qbe QrV Qd1 Qbv QaV Qbr Qao.
Definition YbMz:list funname:=[strlit "move_ether";strlit "emit_transfer_log";strlit "run_precompile"].
Definition YFt f:=existsb(fun k=>bool_decide(f=k))YbMz.
Definition prologue_reads f:=if YFt f then false else arithmetic_reader 3 f.
Local Opaque Yi arithmetic_reader YFt.
Lemma Yaos {F}:@read_env F prologue_reads.
Proof. intros f R;unfold prologue_reads in R;destruct(YFt f)eqn:E in R.
- discriminate R.
- exact(@YbP F 3 f R). Qed.
Local Transparent arithmetic_reader YFt Yi.
Definition YkiH:=YeM(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f ||YFt f).
Example reflected_prologue:YkiH prologue=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader prologue_reads YFt Yi.
Definition YgHi {F}(entry:state 64 F)ev rec cap:=forall site f args,
YFt f=true ->YJ site f args ->
YcC prologue entry(fun s=>root_credit s ev rec cap)site f args.
Theorem YkiN {F}(entry z:state 64 F)ev rec cap r:
code entry=Yi ->root_credit entry ev rec cap ->YgHi entry ev rec cap ->
evaluate(prologue,entry)=(r,z) ->YasC r ->root_credit z ev rec cap.
Proof.
intros Code Fund Actions Body End.
set(P:=fun s:state 64 F=>root_credit s ev rec cap).
assert(Frame:forall s t,Yx t=Yx s ->P s ->P t)by(intros;unfold P in *;eapply YF2;eassumption).
assert(Quote:YdX prologue entry P prologue).
{ refine(YxF prologue entry P Frame(arithmetic_read_only prologue_reads)(fun f=>prologue_reads f ||YFt f)_ _ prologue reflected_prologue).
- intros p Q s rr t At Credit Run Flow;apply(Frame s t);[|exact Credit].
exact(Ydf prologue_reads(@Yaos F)p Q s t rr(YN _ _ Code _ _ At)Run).
- intros site f args K Here;apply orb_true_iff in K as[Read|Mut];[|exact(Actions site f args Mut Here)].
intros s p ls rt rr t At Credit Enter Run Flow;destruct Enter as(vs & Args & Look & Tick).
pose proof(YN _ _ Code _ _ At)as Cs;rewrite Cs in Look.
apply(Frame s t);[|exact Credit];exact(Yaos f Read vs p ls rt Look(set_locals ls(dec_clock s))t rr Cs Run). }
apply(Quote entry r z(reached_root _ _)Fund Body);destruct r;[exact End|contradiction].
Qed.
End Qv5.

Module QkO.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Definition Ypc {F}(s:state 64 F)ev rec:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Lemma YaEf {F}(s:state 64 F)ev rec:Ypc s ev rec <->root_credit s ev rec YSQ.
Proof.
split.
- intros(E & C & K);split;[split;[exact E|split;[exact C|constructor;exact K]]|].
assert(Max:forall off,Ybh s ev off<2^64)by(intros off;unfold Ybh;destruct(Yj s ev off)as[w];exact(w2n_lt w)).
pose proof(Max 64);pose proof(Max 192);unfold YSQ,spendable;lia.
- intros((E & C & Ch) & Gas);split;[exact E|split;[exact C|]].
inversion Ch as[ec rc K|ec rc par pr kind msg fs NZ L Older];subst;[exact K|inversion Older].
Qed.
Lemma Ykjq {F} root(start:state 64 F)site f args ev rec:
code start=Yi ->Yme f=true ->
(forall s p ls rt,reached root start site s ->QJ.entry_call s f args p ls rt ->
Ypc s ev rec ->YeI p(set_locals ls(dec_clock s))(rec+n2w 16)%w) ->
YcC root start(fun s=>root_credit s ev rec YSQ)site f args.
Proof.
intros Code Allowed Foot s p ls rt r t At Credit Enter Run Flow;apply YaEf in Credit.
pose proof(YN _ _ Code _ _ At)as Cs;set(en:=set_locals ls(dec_clock s))in *.
pose proof(YgH p en(rec+n2w 16)%w Cs(Foot s p ls rt At Enter Credit) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter)r t Run)as Mem.
assert(G:forall key,List.forallb(entry_ok key Yme)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yao _ _ Table(p,en)Cs(Yzm _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YaEf;destruct Credit as(E & C & K);unfold Ypc;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table));split;[exact E|split;[exact C|unfold Yj;rewrite Mem;exact K]].
Qed.
End QkO.

Module Qdd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QQ QbP QdK QhP Qaw QbL QbbD Qap QU.
Open Scope N_scope.
Definition YdS cap(gs:fmap mlstring(panSem.v 64)):=exists fp sp,
FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=cap.
Lemma YdIX cap gs key v:YaZF Global key=true ->
YdS cap gs ->YdS cap(gs |+ (key,v)).
Proof.
intros H(fp & sp & Fp & Sp & Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Definition Ydn5 f:=bool_decide(f=strlit "scratch_alloc" \/ f=strlit "frame_mem_alloc").
Lemma YhBO {F} cap:@YtB(YdS cap)F Ydn5.
Proof.
intros f H vs p ls sh L s t v Map(fp & sp & Fp & Sp & Ord)Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(YdY _ _ _ _ _ _ _ _ YyY L)as(n & _ & Arg & ->).
destruct(Yya n(set_locals ls s)t v(proj1 Map)Arg Run)as(old & low & S & Fp' & Low & Room & _ & _ & G).
cbn[globals set_locals]in S;cbn[globals set_locals]in Fp'.
rewrite Sp in S;injection S as <-;rewrite Fp in Fp';injection Fp' as <-;specialize(Room(proj1 Ord)).
exists fp,(Ypx n sp);rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(n & _ & Arg & ->).
destruct(YdI1(set_locals ls s)t v(proj1 Map)Run)as(old & q & _ & _ & _ & G & high & S & Low).
cbn[globals set_locals]in S;rewrite Sp in S;injection S as <-.
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn[globals set_locals];repeat split;try assumption;lia.
Qed.
Definition Ybpy:=List.fold_left Yp4
[strlit "memzero";strlit "compute_jumpdests";strlit "lst_new_scratch";strlit "htab_new_scratch";strlit "htab_count"]Ydn5.
Lemma YcL5 {F} cap:@YtB(YdS cap)F Ybpy.
Proof. exact(YoB _ _(YCI _(YdIX cap)(F:=F))_ _(YhBO cap)). Qed.
Example constructor_order_checked:arena_check Ybpy YaHk=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeji {F} cap:@Y5i(YdS cap)F YaHk.
Proof. exact(Yp8 _(YdIX cap)_(YcL5 cap)_ constructor_order_checked). Qed.
Import Qat QaC Qb1.
Theorem YeuG {F} (s t:state 64 F)ret:mapped s ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdS(w2n child) (globals t) /\ YdJ child.
Proof.
intros Map Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u)by exact(YP _ _ _ _ Mark Map).
destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v)by exact(YP _ _ _ _ Mark' Mu).
destruct(Ya8 _ _ _ _ _ _ _ _ Next')as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YyY in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(YP _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(Yya(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=Ypx(n2w 280)p)in *.
assert(Order:YdS(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists child;split.
- eapply(YWH _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(Yeji(w2n child)en last'' _ Mz Order Rest Logic.I)|apply YkS].
+ exact(YbcS _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+ exact(YbcS _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest).
Qed.
End Qdd.

Module Qmn.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Theorem Ycnr {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ YdJ child.
Proof.
intros Map Ev Cont K Msg E.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YeuG entry u val Map New)as(child & -> & Arena & Cells).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply(YcRe v z child parent kind msg ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(Position & Keep).
destruct Position as(ptr & Cur & Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|exact(conj Gap Cells)]]].
Qed.
Theorem YiQa {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Proof. intros M E R K Msg Run;destruct(Ycnr s t parent kind msg ret M E R K Msg Run)as(child & rec & Ret & Ev & Cur & Gap & _);exists child,rec;auto. Qed.
End Qmn.

Module QLG.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Lemma YaK1 {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Ypc s ev rec ->Ypc t ev rec.
Proof. intros Eq R;apply YaEf;apply(YF2 s t ev rec YSQ Eq),YaEf,R. Qed.
End QLG.

Module Qagd.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Theorem YkT8 {F}(s t:state 64 F)ev rec cap amount r:
mapped s ->root_credit s ev rec cap ->Yi9 ev rec[] ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(r,t) ->Yaf r ->root_credit t ev rec cap.
Proof.
intros M(Ch & Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YboS s t ev rec[]amount ret M Ch Geo A Run)as(Ct & _);split;[exact Ct|].
destruct(Yj s ev 64)as[before]eqn:B;pose proof(proj1 Ch)as Ev.
destruct(Y45 s t ev before amount ret Ev A(YeC s ev 64 before Ev(Yca s ev 64 M(proj1 Geo)ltac:(lia)eq_refl)B)Run)as(after & Cell & Debit).
destruct(YI8 s t ev ret Ev Run)as(_ & Keep);pose proof(proj1(Yag3 _ _ _ Geo))as Room.
unfold spendable,Ybh,Yj in *;rewrite Cell,Keep by(intro E;apply(f_equal w2n)in E;rewrite !YvO in E by lia;lia);rewrite B in Gas;lia.
- exact(YF2 s t _ _ _(Yafp _ _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Lemma YfTR {F}(s:state 64 F)f xs p ls rt:
code s=Yi ->(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
QJ.entry_call s f xs p ls rt ->
exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs & Args & L & Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_charge_gas)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:K in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in K as(_ & K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_ |- _=>inversion H;subst end.
match goal with H: _=shape_of ?arg |- _=>destruct(Ye4 arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.
Theorem YgYs {F} root(start:state 64 F)site args ev rec cap:
mapped start ->Yi9 ev rec[] ->
YcC root start(fun s=>root_credit s ev rec cap)site(strlit "charge_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Body End.
assert(Ms:mapped s)by(split;[exact(YN _ _(proj1 M)_ _ At)|rewrite(YbN _ _ _ _ At);exact(proj2 M)]).
destruct(YfTR s _ args p ls rt(proj1 Ms) (or_introl eq_refl)Enter)as(w & A).
destruct Enter as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
exact(YkT8(set_locals ls(dec_clock s))t ev rec cap w r Ms(YF2 s(set_locals ls(dec_clock s))ev rec cap eq_refl Credit)Geo A Body End).
Qed.
End Qagd.

Module QcTr.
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
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.
Import Qel Qyf QHd QGL.
Theorem YjHo {F}(s t:state 64 F)ev rec tail offsets:
YaK s ev rec tail ->Yi9 ev rec tail ->globals t=globals s ->
(forall i,List.In i offsets ->i<280 /\i<>104) ->
(forall addr,(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
spendable t ev<=spendable s ev ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros(Ev & Cur & Ch)Geo Gl R Writes Bound;destruct(Yag3 _ _ _ Geo)as(Room & Head & Older).
assert(Keep:forall a,Yasi ev a ->memory t a=memory s a).
{ intros a H;apply Writes;intros i I;apply YSA;try assumption;exact(proj1(R i I)). }
assert(Flag:Ybh t ev 104=Ybh s ev 104).
{ unfold Ybh,Yj;rewrite Writes;[reflexivity|intros i I Eq;destruct(R i I)as(L & N);apply(f_equal w2n)in Eq;rewrite !YvO in Eq by lia;lia]. }
assert(Bits:YgO t ev rec=YgO s ev rec).
{ unfold YgO;rewrite Flag;unfold Ybh,Yj;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split;[split;[rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|]]|].
- apply(YaEM s t ev rec _(Yasi ev)Ch);[intros f[<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(YG7 t(ev,rec)+Ygp t tail<=YG7 s(ev,rec)+Ygp s tail).
rewrite(Y4E s t tail _ Older Keep);unfold YG7;cbn[fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End QcTr.

Module Q9j.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Qagd Q1C QbRC Q3J QGL QcTr Qnr Qap QaJ QaF QhY.
Theorem YkUO {F}(s t:state 64 F)ev rec cap amount r:
mapped s ->root_credit s ev rec cap ->Yi9 ev rec[] ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_state_gas,s)=(r,t) ->Yaf r ->root_credit t ev rec cap.
Proof.
intros M(Ch & Gas)Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YgDt s t ev rec[]amount ret M Ch Geo A Run)as(Ct & _);split;[exact Ct|].
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 72)as[bank]eqn:B;destruct(Yj s ev 192)as[spill]eqn:S.
exact(N.le_trans _ _ _(YdUn s t ev reg bank spill amount ret(proj1 M) (proj1 Ch)A(YcQ1 s ev M(proj1 Geo)) (conj R(conj B S))Run)Gas).
- change(tag=strlit "EvmErr")in End;subst tag;exact(YF2 s t _ _ _(YdaD _ _ _(proj1 M)Run) (conj Ch Gas)).
Qed.
Theorem YgYF {F} root(start:state 64 F)site args ev rec cap:
mapped start ->Yi9 ev rec[] ->
YcC root start(fun s=>root_credit s ev rec cap)site(strlit "charge_state_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Run End.
assert(Ms:mapped s)by(split;[exact(YN _ _(proj1 M)_ _ At)|rewrite(YbN _ _ _ _ At);exact(proj2 M)]).
destruct(YfTR s _ args p ls rt(proj1 Ms) (or_intror eq_refl)Enter)as(w & A).
destruct Enter as(vs & _ & L & _);pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms) (gas_fee_lookup true)L)as ->.
set(en:=set_locals ls(dec_clock s))in *;exact(YkUO en t ev rec cap w r Ms(YF2 s en _ _ _ eq_refl Credit)Geo A Run End).
Qed.
Definition Ydnu:=panLang.Store(Yfl(strlit "ev")192)(panLang.Const(n2w 0)).
Lemma Yh4d {F} root(start:state 64 F)ev rec cap:Yi9 ev rec[] ->
YdX root start(fun s=>root_credit s ev rec cap)Ydnu.
Proof.
intros Geo s r t At(Ch & Gas)Run Flow.
assert(N:r=None).
{ destruct r as[[| | | |v|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(YlT Ydnu eq_refl _ _ _ Run)|exact(YcCQ _ _ _ _ _ _ Run)]. }
subst r;destruct(Ybi _ _ _ _ Run)as(_ & G).
destruct(YbE _ _ _ _ _ _(Ydy s _ ev 192(proj1 Ch)) (eq_refl:eval s(panLang.Const(n2w 0))=_)Run)as(_ & Zero & Keep).
pose proof(proj1(Yag3 _ _ _ Geo))as Room.
assert(Other:memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w)by(apply Keep;intro E;apply(f_equal w2n)in E;rewrite !YvO in E by lia;lia).
assert(S:spendable t ev<=spendable s ev)by(unfold spendable,Ybh,Yj;rewrite Other,Zero;cbn;lia).
split;[|lia];apply(proj1(YjHo s t ev rec[] [192]Ch Geo G ltac:(intros i[<-|[]];split;lia)ltac:(intros a Away;apply Keep;apply Away;left;reflexivity)S)).
Qed.
End Q9j.

Module Qyb.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbv QCx Qag QJ Qaf Qao QN QT.
Import Qd1 Qdf Qh2.
Fixpoint invariant_sites(leaf:prog 64->bool)(p:prog 64):list(prog 64):=
if leaf p then[p]else match p with
|Seq a b|If _ a b=>invariant_sites leaf a++invariant_sites leaf b
|Dec _ _ _ b|While _ b=>invariant_sites leaf b
|DecCall _ _ _ _ b=>p::invariant_sites leaf b
|Call _ _ _=>[p]
|_=>[]end.
Theorem Ych0 {F} root(start:state 64 F) (P:state 64 F->Prop)
(same:forall s t,Yx t=Yx s ->P s ->P t)leaf callee p:
YeM leaf callee p=true ->
(forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->YdX root start P q) ->
(forall q f args,List.In q(invariant_sites leaf p) ->callee f=true ->YJ q f args ->YcC root start P q f args) ->
YdX root start P p.
Proof.
induction p;cbn[YeM invariant_sites];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ L _;exact(L q(or_introl eq_refl)H)|]end;try discriminate.
- intros Q L C;apply YdNf;[exact same|auto].
- rewrite andb_true_iff;intros(A & B)L C;apply YadS;[apply IHp1|apply IHp2];try assumption;
intros;eapply L || eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(A & B)L C;apply YeSU;[apply IHp1|apply IHp2];try assumption;
intros;eapply L || eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(K & Q)L C;apply Yb6S;[exact same|exact K|auto].
- destruct o as[[dst[h|]]|];try discriminate;rewrite andb_true_iff;intros(D & K)L C.
apply YaYm;[exact same|exact D|apply C;[left;reflexivity|exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q)L C;apply YaC6;[exact same|apply C;[left;reflexivity|exact K|split;reflexivity]|].
apply IHp;[exact Q|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Qyb.

Module QhN.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qd1 Qax Qah Qce Qbw Qag Qcv Qyb Qbe.
Definition Yjjd f:=bool_decide(f=strlit "charge_gas").
Definition YhFI:=excludes_site(fun _=>false)(fun f=>negb(Yjjd f)).
Definition Ykjg(p:prog 64):=YhFI p &&YoO p &&
keeps_key(strlit "ev")Yme p &&keeps_key(strlit "cur_cont")Yme p.
Definition YgEY:=YeM Ykjg Yme.
Definition YdMQ f:=match FLOOKUP Yi f with
|Some(_,(p,_))=>YgEY p|None=>false end.
Definition YgL:=Yh guestFn_run_precompile.
Definition Yk6:=arithmetic_read_only no_reads.
Definition Ykdg:=YeM Yk6 YdMQ YgL.
Example complete_precompile_funding_plan:Ykdg=true.
Proof. vm_compute;reflexivity. Qed.
End QhN.

Module Qabr.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import QhN Qd1 Qyb Qbe Qcv Qagd Qbr.
Definition Yf2z {F}(p:prog 64)(s:state 64 F)ev rec:=
forall a,List.In a(Ybx9 ev rec) ->YeI p s a.


Lemma Yc20 {F} root(start:state 64 F)p ev rec cap:code start=Yi ->
Yk6 p=true ->YdX root start(fun s=>root_credit s ev rec cap)p.
Proof.
intros C Q s r t At Fund E _;apply(YF2 s t _ _ _);[|exact Fund].
exact(Ydf _(@YgZ F)p Q s t r(YN _ _ C _ _ At)E).
Qed.






Local Opaque Yi guestAst YgL YgEY.


Local Opaque YdMQ.
End Qabr.

Module Qns.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qd1 Qax Qah Qce Qbw Qag Qcv Qyb Qbe.
Import words.
Import asm.
Import panLang.
Import QdH Qak.
Open Scope N_scope.
Definition YcBW(p:prog 64):=match p with panLang.Store(Op Add[Var Global name;Const i])(Const w)=>
bool_decide(name=strlit "ev") &&bool_decide(i=n2w 192) &&bool_decide(w=n2w 0)|_=>false end.
Definition YDU f:=bool_decide(f=strlit "set_delegation") ||bool_decide(f=strlit "prepare_dispatch").
Definition Ybrx f:=bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas").
Definition Yiry f:=negb(YDU f ||Ybrx f).
Definition YirD p:=excludes_site YcBW Yiry p &&YoO p &&
keeps_key(strlit "ev")Yme p &&keeps_key(strlit "cur_cont")Yme p.
Definition Yirv p:=YcBW p ||YirD p.
Definition YfOs:=YeM Yirv Yme.
Definition Yirw(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape)))f:=match FLOOKUP tab f with Some(_,(p,_))=>YfOs p|None=>false end.
Definition depth_call f:=if YDU f then Yirw Yi f else Yme f.
End Qns.

Module Qb1L.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import QhN Qd1 Qyb Qbe Qcv Qagd Qbr.
Import QdH Qns Q9j Qabr Qdf QhG QpF.
Lemma YlgB p:YcBW p=true ->p=Ydnu.
Proof.
intro H;unfold YcBW in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & I) & W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
















Local Opaque Yi YaX YfOs.
End Qb1L.

Module QND.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import Qmn QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Definition YkYc:prog 64:=Store(Yfl(strlit "ev")200)(Var Local(strlit "used")).
Definition Yb91:prog 64:=Store(increment(strlit "msg")(n2w 48))(Ya7(strlit "ev")72).
Import asm.
Import panLang.
Definition Yfg0(p:prog 64):=match p with Store(Op Add[Var Global e;Const i])(Var Local used)=>
bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition Ycy6(p:prog 64):=match p with Store(Op Add[Var Local m;Const i])(panLang.Load One(Op Add[Var Global e;Const j]))=>
bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition YXo p:=Yk6 p ||(Yfg0 p ||YcBW p ||Ycy6 p).
Import Qb1L.
Lemma YaC4 p:(Yfg0 p ||YcBW p ||Ycy6 p)%bool=true ->
p=YkYc \/p=Ydnu \/p=Yb91.
Proof.
intros Q;apply orb_true_iff in Q as[Q|Q].
- apply orb_true_iff in Q as[Q|Q];[left|right;left;exact(YlgB p Q)].
unfold Yfg0 in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as((A & B) & C);
apply bool_decide_spec in A,B,C;subst;reflexivity.
- right;right;unfold Ycy6 in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as(((A & B) & C) & D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition YaYj f:=YDU f || bool_decide(f=strlit "frame_state_gas_used").
Example direct_prepare_plan:YeM YXo YaYj YaX=true.
Proof. vm_compute;reflexivity. Qed.


Definition Yc5S {F}(en:state 64 F)ev rec:=forall s msg,reached YaX en Yb91 s ->
Ypc s ev rec ->Ya s(strlit "msg")msg ->(rec+n2w 16)%w<>(msg+n2w 48)%w.
Lemma YKN {F} a v(s t:state 64 F)r:evaluate(Store a v,s)=(r,t) ->YaU r ->r=None.
Proof. intros Run Flow;destruct r as[[| | | |x|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(YlT(Store a v)eq_refl _ _ _ Run)|exact(YcCQ _ _ _ _ _ _ Run)]. Qed.
Lemma Yf0I {F} off value(s t:state 64 F)ev rec:mapped s ->Ypc s ev rec ->
w2n rec+104<=w2n ev ->YdJ ev -> off<=216 ->
evaluate(Store(Yfl(strlit "ev")off)value,s)=(None,t) ->Ypc t ev rec.
Proof.
intros M(E & R & Tag)Gap(Room & Cells)Small Run;destruct(Ybi _ _ _ _ Run)as(_ & G).
unfold Ypc;rewrite G;split;[exact E|split;[exact R|unfold Yj]].
assert(L:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by lia;lia).
rewrite(Ysh s t _ _ _(w2n ev)M(Ydy s _ ev off E)L Run);[exact Tag|rewrite Yq by lia;lia].
Qed.
Lemma YkKg {F}(en s t:state 64 F)ev rec:mapped s ->Ypc s ev rec ->YdJ ev ->
Yc5S en ev rec ->reached YaX en Yb91 s ->evaluate(Yb91,s)=(None,t) ->Ypc t ev rec.
Proof.
intros M Root(_ & Cells)Layout At Run;destruct Root as(E & R & Tag).
destruct(Yj s ev 72)as[w]eqn:V.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(YeC s ev 72 w E D V)as Read.
assert(Arg:exists msg,Ya s(strlit "msg")msg).
{ pose proof Run as A;unfold Yb91 in A;rewrite evaluate_eqn in A;cbn[evaluate_body increment eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "msg"))as[[[m]| |]|]eqn:L;try discriminate A;exists m;exact L. }
destruct Arg as(msg & Msg);destruct(Ybi _ _ _ _ Run)as(_ & G).
destruct(YbE s t _ _ _ _(Ybc s _ msg(n2w 48)Msg)Read Run)as(_ & _ & Keep).
unfold Ypc;rewrite G;split;[exact E|split;[exact R|unfold Yj;rewrite Keep;[exact Tag|exact(Layout s msg At(conj E(conj R Tag))Msg)]]].
Qed.
End QND.

Module Q8m.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Section LocalReach.
Variable key:mlstring.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaE mark allow)(functions guestAst)=true.
Fixpoint scoped_slot(p:prog 64):bool:=match p with
|Seq a b=>framed key a && scoped_slot a && scoped_slot b
|If _ a b=>scoped_slot a && scoped_slot b
|Dec k _ _ b=>negb(bool_decide(key=k)) && scoped_slot b
|DecCall k _ f _ b=>allow f && negb(bool_decide(key=k)) && scoped_slot b
|Store _ _=>true
|_=>excludes_site mark allow p end.
Local Opaque Yi evaluate.
Theorem YbkF {F} p:scoped_slot p=true ->forall(s t:state 64 F)q,
code s=Yi ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Check At);congruence];
destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(a & u & Step & More)];try reflexivity;
pose proof(Ye5 _ _ _ _ C Step)as Cu;cbn[scoped_slot]in Check;
repeat rewrite andb_true_iff in Check.
- destruct Check as(D & Ok);inversion Step;subst.
rewrite(IHp Ok _ _ _ Cu More Q);apply Y0p,D.
- inversion Step.
- destruct Check as((Fr & L) & R);inversion Step;subst.
+ exact(IHp1 L _ _ _ Cu More Q).
+ rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybl;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Allowed & D) & Ok);inversion Step;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply Y0p,D.
Qed.
End LocalReach.
End Q8m.

Module Qjb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QN Qax QdH.
Open Scope N_scope.

Definition Ycso(p:prog 64):bool :=
match p with
|Raise tag e=> bool_decide(tag=strlit "EvmErr") &&
match e with Const w=>bool_decide(w=n2w 1)|_=>true end
|_=>false end.

Fixpoint source_callees(p:prog 64):list funname:=
match p with Seq a b | If _ a b=>source_callees a ++ source_callees b
|While _ b | Dec _ _ _ b=>source_callees b
|DecCall _ _ f _ b | Call(Some(_,Some(_,(_,b))))f _=>f::source_callees b
|Call _ f _=>[f]|_=>[]end.
Definition Yhxh names:=
let kept f:=existsb(fun g=>bool_decide(f=g))names in
let calls:=flat_map(fun d=>if kept(fst d)then source_callees(fst(snd(snd d)))else[])(functions guestAst)in
filter(fun f=>kept f || existsb(fun g=>bool_decide(f=g))calls)(map fst(functions guestAst)).
Fixpoint grow_preparation k names:=match k with O=>names|S n=>grow_preparation n(Yhxh names)end.
Definition Yh4S:=Eval vm_compute in grow_preparation 30[strlit "depth0_prepare"].
Definition YbD3(f:funname):=existsb(fun g=>bool_decide(f=g))Yh4S.
Example closed_preparation_members:forallb(YaE Ycso YbD3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example preparation_revert_source_check:excludes_site Ycso YbD3 YaX=true.
Proof. vm_compute;reflexivity. Qed.
End Qjb.

Module QacA.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW QXi QQ Qmo QEU.
Import QO4 Qkw Qdr Qdd QgB QbF QbP QbL QVC QbbD Qm1.
Lemma Yh8g {F}:@YMP F Ydn5.
Proof.
intros f H vs pc ls sh L s t ret M A Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(YdY _ _ _ _ _ _ _ _ YyY L)as(n & _ & Arg & ->).
exact(YbyL(set_locals ls s)t n ret A(proj1 M)Arg Run).
- assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn L)as(n & _ & Arg & ->).
exact(YcQX(set_locals ls s)t ret(proj1 M)A Run).
Qed.
Definition YbKP:=List.fold_left Yp4[strlit "scratch_mark";strlit "frame_mem_mark"]Ybpy.
Lemma YdII {F}:@YMP F YbKP.
Proof. apply YbeR;apply YbeR;apply Yh8g. Qed.
Example frame_new_arenas_checked:arena_check YbKP(Yh guestFn_frame_new)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcQ7 {F}:@YaFp F(Yh guestFn_frame_new).
Proof. exact(YvL _ YdII _ frame_new_arenas_checked). Qed.
Theorem Ydwq {F} (s t:state 64 F)child parent kind msg ret :
code s=Yi ->Y7 s -> child_arena s child -> YpE s ->
Ya s(strlit "parent")parent -> Ya s(strlit "child")child ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(YaBd,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ scratchStart<=w2n rec.
Proof.
intros C(hp & f & high & (_ & Fb & Sb) & _ & _ & Floor & _) (fp & sp & Fp & Sp & Order & Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & lo & Hi & Low & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as <-.
specialize(Room Order);set(rec:=Ypx(n2w 104)sp)in *.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
destruct(Y2T v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev & Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YcUA entry z rec parent prev child kind msg ret)as(_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
exists rec;split;[exact Cur|];rewrite Fp in Fb;injection Fb as <-;exact(N.le_trans _ _ _ Floor Above).
Qed.
End QacA.

Module QcpR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qag Qcv QpY Qkp QnH QU Qg1 QbP.
Open Scope N_scope.

Import lemmas.
Import extra.
Import QrR.
Fixpoint template_ceiling(limits:mlstring->option N) (p:template):option N:=
match p with
|literal n=>Some n |local k=>limits k
|plus l r=>match template_ceiling limits l,template_ceiling limits r with
|Some a,Some b=>Some(a+b)|_,_=>None end
|product l r=>match template_ceiling limits l,template_ceiling limits r with
|Some a,Some b=>Some(a*b)|_,_=>None end
|lower _ _=>None end.
Definition YegS {F} (s:state 64 F)limits:=forall k n w,
limits k=Some n ->Ya s k w -> w2n w<=n.
Lemma Ylw9 {F} (s:state 64 F)limits:
YegS s limits ->forall pat n w,template_ceiling limits pat=Some n ->
eval s(expression pat)=Some(ValWord w) -> w2n w<=n.
Proof.
intros Holds pat;induction pat;intros bound w C E;cbn[template_ceiling]in C;try discriminate.
- injection C as <-;injection E as <-;rewrite w2n_n2w;apply N.Div0.mod_le.
- exact(Holds _ _ _ C E).
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];
destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as <-.
change(eval s(Op Add[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X,
(eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord w))in E;injection E as <-.
rewrite(proj1 WORD_ADD_0);change(w2n(n2w(w2n x+w2n y):word 64)<=a+b).
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
- destruct(template_ceiling limits pat1)as[a|]eqn:A;[|discriminate];
destruct(template_ceiling limits pat2)as[b|]eqn:B;[|discriminate];injection C as <-.
change(eval s(Panop Mul[expression pat1;expression pat2])=Some(ValWord w))in E.
cbn[eval OPT_MMAP]in E;destruct(eval s(expression pat1))as[[[x]| | ]|]eqn:X,
(eval s(expression pat2))as[[[y]| | ]|]eqn:Y;try discriminate E.
change(Some(ValWord(x*y)%w)=Some(ValWord w))in E;injection E as <-.
change(w2n(n2w(w2n x*w2n y):word 64)<=a*b);rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.mul_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
Qed.

Definition YdsL(k:mlstring):option(bool*N):=
if decide(k=strlit "q")then Some(true,216)else if decide(k=strlit "r")then Some(true,352)
else if decide(k=strlit "vn")then Some(true,144)else if decide(k=strlit "un")then Some(true,0)
else if decide(k=strlit "n")then Some(false,8)
else if existsb(fun x=>bool_decide(k=strlit x)) ["i";"j";"m"]then Some(false,16)else None.
Definition YbNZ(ws:N) (v:bool*N):=if fst v then ws+snd v else snd v.
Definition Ycls ws k:=option_map(YbNZ ws)(YdsL k).
Fixpoint relative_ceiling(p:template):option(bool*N):=match p with
|literal n=>Some(false,n)|local k=>YdsL k
|plus l r=>match relative_ceiling l,relative_ceiling r with
|Some(false,x),Some(b,y)|Some(b,x),Some(false,y)=>Some(b,x+y)|_,_=>None end
|product l r=>match relative_ceiling l,relative_ceiling r with
|Some(false,x),Some(false,y)=>Some(false,x*y)|_,_=>None end
|lower _ _=>None end.
Lemma YkFF p b n ws:relative_ceiling p=Some(b,n) ->
template_ceiling(Ycls ws)p=Some(YbNZ ws(b,n)).
Proof.
revert b n;induction p;intros flag cap H;cbn[relative_ceiling]in H;try discriminate.
- injection H as <- <-;reflexivity.
- cbn[template_ceiling];unfold Ycls;rewrite H;reflexivity.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;
destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;
injection H as <- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);
cbn[YbNZ fst snd];f_equal;lia.
- destruct(relative_ceiling p1)as[[[]x]|]eqn:X;try discriminate;
destruct(relative_ceiling p2)as[[[]y]|]eqn:Y;try discriminate;
injection H as <- <-;cbn[template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);reflexivity.
Qed.
Definition YfZd pat:=match relative_ceiling pat with
|Some(true,n)=>n+8<=?640|_=>false end.
Example division_addresses_fit:forallb YfZd YcOR=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhOq {F} (s:state 64 F)ws pat dst:
YegS s(Ycls ws) ->List.In pat YcOR ->
eval s(expression pat)=Some(ValWord dst) ->w2n dst+8<=ws+640.
Proof.
intros Bounds Member Addr;pose proof division_addresses_fit as Checked.
apply forallb_forall with(x:=pat)in Checked;[|exact Member].
unfold YfZd in Checked;destruct(relative_ceiling pat)as[[[]n]|]eqn:Cap;try discriminate.
apply N.leb_le in Checked.
pose proof(Ylw9 s _ Bounds pat _ dst(YkFF _ _ _ ws Cap)Addr)as Hi.
cbn[YbNZ fst snd]in Hi;lia.
Qed.
End QcpR.

Module QasH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QfI Qag Qcv QpY Qkp QnH QU Qg1 QbP.
Open Scope N_scope.

Import lemmas.
Import extra.
Import QrR.
Import panProps.
Import Qoe QaP QbD QcpR QQ.
Definition YbtS:=fmap mlstring shape.
Definition YaO5 {F} (G:YbtS) (s:state 64 F):=forall k sh,
FLOOKUP G k=Some sh ->YH3 s k=Some sh.
Lemma YbJh {F} G(s u:state 64 F)k v sh:YaO5 G s ->shape_of v=sh ->
YaO5(G |+ (k,sh))(set_var k v(set_locals(locals s)u)).
Proof.
intros Env Shape x h;unfold YH3;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[intros[= <-];cbn;congruence|apply Env].
Qed.
Lemma lexical_after {F} G p(s t:state 64 F)r:YaO5 G s ->shape_checked p=true ->
evaluate(p,s)=(r,t) ->resumes r ->YaO5 G t.
Proof. intros Env Q E Ok k sh B;rewrite(YaKV k p Q _ _ _ E Ok);apply Env,B. Qed.

Definition YcEw(G:YbtS) (e:exp 64):bool:=
if Ybyz e then true else match e with
|Var Local k=>match FLOOKUP G k with Some One=>true|_=>false end
|RField i(Var Local k)=>match FLOOKUP G k with Some(Comb[One;One])=>i<?2|_=>false end
|_=>false end.
Lemma Ycdc {F} G e(s:state 64 F)v:YaO5 G s ->YcEw G e=true ->
eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold YcEw;destruct(Ybyz e)eqn:Pure;[intros _;apply YbyA,Pure|].
destruct e;try discriminate.
- destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YH3 in Env;change(FLOOKUP(locals s)m=Some v)in E;rewrite E in Env;injection Env as S;apply Ye4,S.
- destruct e;try discriminate;destruct v0;try discriminate;destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate.
destruct sh as[|xs| ];try discriminate;destruct xs as[|x xs];try discriminate;destruct x;try discriminate;destruct xs as[|y xs];try discriminate;destruct y;try discriminate;destruct xs;try discriminate.
intros Small E;apply N.ltb_lt in Small;specialize(Env _ _ K);unfold YH3 in Env.
destruct(FLOOKUP(locals s)m)as[v0|]eqn:V;[|discriminate];injection Env as Shape.
destruct(YKh _ Shape)as(a & b & ->).
cbn[eval]in E;rewrite V in E;assert(n=0 \/ n=1)by lia;destruct H as[->| ->];injection E as <-;eauto.
Qed.

Fixpoint typed_writes(G:YbtS) (p:prog 64):bool:=
if arithmetic_body(arithmetic_function 4)p then true else match p with
|Store a e=>YcEw G e && YixS a e
|Seq a b=>shape_checked a && typed_writes G a && typed_writes G b
|If _ a b=>typed_writes G a && typed_writes G b
|While _ b=>shape_checked b && typed_writes G b
|Dec k sh _ b=>typed_writes(G |+ (k,sh))b
|DecCall k sh f _ b=>arithmetic_function 4 f && typed_writes(G |+ (k,sh))b
|_=>false end.
Example division_stores_typed:typed_writes FEMPTY(Yh guestFn_divmnu)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yh evaluate Yi arithmetic_function arithmetic_body.
Section Soundness.
Context {F:Type} (root:prog 64) (start:state 64 F) (cell:word 64).
Definition Yd3g G p:=forall s t r,reached root start p s ->YaO5 G s ->
evaluate(p,s)=(r,t) ->memory t cell=memory s cell.
Lemma YjsA G test body:shape_checked body=true ->Yd3g G body ->Yd3g G(While test body).
Proof.
intros Fr Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Site Env E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s test)as[[[w]| | ]|]eqn:Gd;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Test;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[injection E as <- <-;reflexivity|apply N.eqb_neq in Clock].
destruct(evaluate(body,dec_clock s))as[o mid]eqn:H.
pose proof(Body(dec_clock s)mid o(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ Gd Nz Clock))Env H)as Mem.
pose proof(evaluate_clock _ _ _ _ H)as Spent;change(clock mid<=clock s-1)in Spent.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
all:refine(eq_trans(IH(clock mid)ltac:(lia)mid eq_refl t r _(lexical_after G body(dec_clock s)mid _ Env Fr H Logic.I)E)Mem);
eapply reached_child;[exact Site|eapply while_next_run;eassumption || auto].
Qed.
Hypothesis Code:code start=Yi.
Hypothesis Region: forall pat e s dst,List.In pat YcOR ->
reached root start(Store(expression pat)e)s ->eval s(expression pat)=Some(ValWord dst) ->cell<>dst.

Lemma YlEQ p:forall G,typed_writes G p=true ->Yd3g G p.
Proof.
induction p;intros G Q.
all: cbn[typed_writes]in Q.
all:
match type of Q with context[if arithmetic_body _ ?cmd then _ else _] =>
destruct(arithmetic_body(arithmetic_function 4)cmd)eqn:Pure;
[intros st t r Site Env E;exact(f_equal(fun x=>fst x cell)(YRz _(@YsA F 4)_ Pure _ _ _(YN _ _ Code _ _ Site)E))|]end.
all: try lazymatch type of Q with false=true => discriminate Q end.
all: try match goal with |- Yd3g _(While _ _) =>apply andb_true_iff in Q as(Fr & Ok);apply YjsA;[exact Fr|apply IHp,Ok]end.
all:intros st t r Site Env E;pose proof(YN _ _ Code _ _ Site)as C;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
exact(IHp _ Q _ _ _(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ V S)) (YbJh G st st _ _ _ Env(eq_sym S))B).
- apply andb_true_iff in Q as(Scalar & Addr);apply existsb_exists in Addr as(pat & Member & Match);apply YjDN in Match;subst e.
destruct(eval st(expression pat))as[[[dst]| | ]|]eqn:A;try solve[injection E as <- <-;reflexivity].
destruct(eval st e0)as[v|]eqn:V;[|injection E as <- <-;reflexivity].
destruct(Ycdc _ _ _ _ Env Scalar V)as(w & ->).
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;injection E as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);[exfalso;apply(Region pat e0 st dst Member Site A);congruence|reflexivity].
- apply andb_true_iff in Q as(First & Last);apply andb_true_iff in First as(Fr & Head).
destruct(evaluate(p1,st))as[o u]eqn:H.
pose proof(IHp1 _ Head _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Env H)as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 _ Last _ _ _(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ H)) (lexical_after G _ _ _ _ Env Fr H Logic.I)E);exact Mem.
- apply andb_true_iff in Q as(A & B);destruct(eval st e)as[[[w]| | ]|]eqn:H;try solve[injection E as <- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ p1 p2 _ _ H))as R;destruct(negb _);[exact(IHp1 _ A _ _ _ R Env E)|exact(IHp2 _ B _ _ _ R Env E)].
- apply andb_true_iff in Q as(A & B);destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls rt)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[o u]eqn:H.
pose proof(f_equal(fun x=>fst x cell)(YsA 4 _ A _ _ _ _ L(set_locals ls(dec_clock st))u o C H))as Mem.
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
destruct(_ && _)%bool eqn:Shapes;[|injection E as <- <-;exact Mem].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:U;injection E as <- <-.
exact(eq_trans(IHp _ B _ _ _(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry H S T)) (YbJh G st u _ _ _ Env S)U)Mem).
Qed.
End Soundness.
Theorem Yhlb {F} (s t:state 64 F)ws cell r:
code s=Yi ->ws+640<=w2n cell ->
(forall pat e u dst,List.In pat YcOR ->
reached(Yh guestFn_divmnu)s(Store(expression pat)e)u ->
eval u(expression pat)=Some(ValWord dst) ->YegS u(Ycls ws)) ->
evaluate(Yh guestFn_divmnu,s)=(r,t) ->memory t cell=memory s cell.
Proof.
intros C Bound Loc Run.
eapply(YlEQ _ _ _ C _ _ _ division_stores_typed _ _ _(reached_root _ s)_ Run).
Unshelve.
- intros pat e u dst In R A;pose proof(YhOq _ _ _ _(Loc _ _ _ _ In R A)In A);intro Eq;subst;lia.
- intros key sh;rewrite FLOOKUP_EMPTY;discriminate.
Qed.
End QasH.

Module QRT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Import Qoe QU QbD.
Open Scope N_scope.
Import QasH.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaE mark allow)(functions guestAst)=true.
Fixpoint scalar_store_scope(known:YbtS)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && scalar_store_scope known a && scalar_store_scope known b
|If _ a b=>scalar_store_scope known a && scalar_store_scope known b
|Dec k sh _ b=>scalar_store_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && scalar_store_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || YcEw known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YKT {F} p:forall known,scalar_store_scope known p=true ->forall(s t:state 64 F)a e,
code s=Yi ->YaO5 known s ->reached p s(Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Q At);congruence];
destruct(Ya5 _ _ _ _ At)as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn[scalar_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Ye5;eassumption|apply(YbJh _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(Ycdc _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape & L) & R);inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|eapply Ye5;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L & R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed & Ok);inversion Step;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaT mark allow closed _ _ _ _(Ye5 _ _ _ _ C Step)Safe More);congruence.
+ eapply IHp;[exact Ok|eapply Ye5;eassumption|eapply YbJh;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End CheckedStores.
End QRT.

Module QfU.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Definition YVO(p:prog 64):=match p with
|Store(Op Add[Var Local m;Const i])_ =>bool_decide(m=strlit "msg") &&
existsb(fun n=>bool_decide(i=n2w n))[104;112;120;168]
|_=>false end.
Definition YaF:=Yh guestFn_prepare_dispatch.
Definition YaNC:=match YaF with Dec _ _ _ b=>b|_=>Skip end.
Example dispatch_reads_message:YaF=Dec(strlit "msg")One(Yf3 112)YaNC.
Proof. reflexivity. Qed.
Definition YivH:=Eval vm_compute in grow_preparation 12(source_callees YaF).
Definition YnV f:=existsb(fun g=>bool_decide(f=g))YivH.
Example dispatch_writer_exclusion:forallb(YaE YVO YnV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_stores_scoped:scoped_slot(strlit "msg")YVO YnV YaNC=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YaNC.
Theorem Yavj {F}(en s:state 64 F)ev msg q:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
reached YaF en q s ->YVO q=true ->Ya s(strlit "msg")msg.
Proof.
intros C E D Cell At Mark;rewrite dispatch_reads_message in At.
destruct(Ya5 _ _ _ _ At)as[(<- & _)|(b & v & Step & Tail)];[discriminate Mark|].
inversion Step;subst;pose proof(YeC en ev 112 msg E D Cell)as Read.
match goal with H:eval en _=Some _ |- _=>rewrite Read in H;injection H as <- end.
unfold Ya;rewrite(YbkF(strlit "msg")YVO YnV dispatch_writer_exclusion
YaNC dispatch_stores_scoped(set_var(strlit "msg")(ValWord msg)en)s q C Tail Mark).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Import QRT.
Import Parameters.
Example dispatch_message_shapes:scalar_store_scope YVO YnV FEMPTY YaF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaGL a e:YVO(Store a e)=true ->
exists i,List.In i[104;112;120;168] /\ a=increment(strlit "msg")(n2w i).
Proof.
intro Q;unfold YVO in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem Yepm {F}(en s:state 64 F)ev msg addr a e dst value:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart -> scratchStart<=w2n addr ->
reached YaF en(Store a e)s ->YVO(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Extent Floor At Mark Dest Value.
pose proof(Yavj en s ev msg(Store a e)C Ev D Cell At Mark)as M.
destruct(YKT YVO YnV dispatch_writer_exclusion YaF
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad)At Mark value Value)as(w & ->).
destruct(YaGL a e Mark)as(i & In & ->).
rewrite(Ybc s _ msg _ M)in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(unfold scratchStart in Extent;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QfU.

Module QXc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Import Qao QbU QT.
Import alignment.
Section WriterRegions.
Variable word_ok:exp 64->exp 64->bool.
Variable byte_ok:exp 64->exp 64->bool.
Variable called:prog 64->funname->bool.
Fixpoint site_writer_check(p:prog 64):bool:=match p with
|Store a e=>word_ok a e|StoreByte a e=>byte_ok a e
|Seq a b|If _ a b=>site_writer_check a &&site_writer_check b
|While _ b|Dec _ _ _ b=>site_writer_check b
|Call(Some(_,Some(_,(_,h))))f _=>called p f &&site_writer_check h
|Call _ f _=>called p f
|DecCall _ _ f _ b=>called p f &&site_writer_check b
|_=>true end.
Context {F:Type} (root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Root:site_writer_check root=true.
Hypothesis Calls:forall p s f args b ls rt,reached root start p s ->YJ p f args ->
called p f=true ->QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Lemma Yhsp p s:reached root start p s ->site_writer_check p=true \/
exists b en,YeI b en addr /\reached b en p s.
Proof.
intro R;induction R as[|p s q u At IH Step];[left;exact Root|].
destruct IH as[Q|(b & en & Safe & Inside)];[|right;exists b,en;split;[exact Safe|eapply reached_child;eassumption]].
destruct Step;cbn[site_writer_check]in Q;repeat rewrite Bool.andb_true_iff in Q;try solve[left;intuition].
- destruct(negb _);left;tauto.
- assert(K:called(Call kind f args)f=true)by(destruct kind as[[dst[[tag[key h]]|]]|];cbn[site_writer_check]in Q;tauto || (apply Bool.andb_true_iff in Q;tauto)).
right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|exact K|eassumption]|apply reached_root].
- right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|tauto|eassumption]|apply reached_root].
Qed.
Theorem YcBF:
(forall a e s dst v,reached root start(Store a e)s ->word_ok a e=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)) ->
(forall a e s dst,reached root start(StoreByte a e)s ->byte_ok a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst) ->
YeI root start addr.
Proof.
intros Words Bytes;split.
- intros a e s dst v At;destruct(Yhsp _ _ At)as[Direct|(b & en & (Child & _) & Site)];[apply(Words _ _ _ _ _ At Direct)|apply(Child _ _ _ _ _ Site)].
- intros a e s dst At;destruct(Yhsp _ _ At)as[Direct|(b & en & (_ & Child) & Site)];[apply(Bytes _ _ _ _ At Direct)|apply(Child _ _ _ _ Site)].
Qed.
End WriterRegions.

Definition YbXS word_ok byte_ok(called:funname->bool):=
site_writer_check word_ok byte_ok(fun _=>called).
Definition YbXT {F} word_ok byte_ok(called:funname->bool):=
@YcBF word_ok byte_ok(fun _=>called)F.
End QXc.

Module Qy7.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Definition Y3e(p:prog 64):=match p with
|Store(Op Add[Var Global key;Const i])_=>bool_decide(key=strlit "ev") &&existsb(fun n=>bool_decide(i=n2w n))[48;56;80]
|_=>false end.
Example dispatch_frame_shapes:scalar_store_scope Y3e YnV FEMPTY YaF=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_frame_nested:forallb(YaE Y3e YnV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaqU a e:Y3e(Store a e)=true ->
exists i,List.In i[48;56;80] /\a=Op Add[Var Global(strlit "ev");Const(n2w i)].
Proof.
intro Q;unfold Y3e in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Definition Ydst f:=existsb(fun g=>bool_decide(f=g))
(List.map strlit["charge_gas";"charge_state_gas";"compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Definition Yiwz:=Eval vm_compute in grow_preparation 12(List.map strlit["acct_is_empty";"alloc";"get_delegated_code_address";"is_warm_address";"u256_is_zero"]).
Definition Yajs f:=existsb(fun g=>bool_decide(f=g))Yiwz.
Definition YY2(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example dispatch_readers_closed:forallb(YaE YY2 Yajs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yavh a e:=YVO(Store a e)||Y3e(Store a e).




Example dispatch_keeps_ev:keeps_key(strlit "ev")Yme YaF=true.
Proof. vm_compute;reflexivity. Qed.
End Qy7.

Module Qqv.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Definition Yps f:=bool_decide(f=strlit "charge_gas")||bool_decide(f=strlit "charge_state_gas").
Definition fee_member f:=Yps f||bool_decide(f=strlit "add_sat").
Definition YcmS(a e:exp 64):=match a with
|Op Add[Var Global k;Const i]=>bool_decide(k=strlit "ev")&&
existsb(fun n=>bool_decide(i=n2w n))[64;72;184;192]&&Ybyz e
|_=>false end.
Definition Ydv3(p:prog 64):=match p with Store a e=>negb(YcmS a e)|StoreByte _ _=>true|_=>false end.
Example fee_store_table:forallb(YaE Ydv3 fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd8C(a e:exp 64):YcmS a e=true ->
exists i,List.In i[64;72;184;192] /\a=Yfl(strlit "ev")i /\Ybyz e=true.
Proof.
intro Q;unfold YcmS in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Head & Sc);apply Bool.andb_true_iff in Head as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Lemma Ya2n {F}(s:state 64 F)f args b ls rt ev addr:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YdJ ev ->w2n addr<w2n ev ->Yps f=true ->
QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(Yeh Ydv3 fee_member fee_store_table s f args b ls rt C Enter Member)as Region.
assert(NoChange:keeps_key(strlit "ev")Yme b=true).
{ apply(Yzm _ _(proj1 active_writer_table)_ _ _ _ _ _ C Enter).
unfold Yps in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s))in *;split.
- intros a e q dst v At D V;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Check.
change(negb(YcmS a e)=false)in Check;apply Bool.negb_false_iff in Check.
destruct(Yd8C a e Check)as(i & I & -> & Sc);destruct(YbyA _ _ _ Sc V)as(w & ->).
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C NoChange At))as G.
rewrite(Ydy q _ ev i(eq_trans G Ev))in D;injection D as <-;split;[|exact Logic.I].
assert(B:i<=192)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);lia.
- intros a e q dst At;pose proof(YaT _ _ fee_store_table _ en _ q C Region At)as Bad;discriminate Bad.
Qed.

Import Qy7.
Definition Yyh f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma Ya3Q f:Ydst f=true ->Yps f=true \/Yyh f=true.
Proof.
unfold Ydst,Yps,Yyh;cbn[List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End Qqv.

Module Qty.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Section InitializedHeap.
Variable observe:prog 64->bool.
Hypothesis writers:forallb(YaE observe writer_family)(functions guestAst)=true.
Hypothesis initializers:forallb(YaE observe Yjl)(functions guestAst)=true.
Hypothesis first:excludes_site observe Yjl Yf2=true.
Hypothesis root_off:observe QG.entry_call=false.
Hypothesis body_off:observe(Seq Yf2 YpC)=false.
Theorem YAX {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
observe p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[congruence|].
inversion Edge2;subst.
- pose proof(YaT observe Yjl initializers Yf2(set_locals ls(dec_clock s))p u(proj1 M)first More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel observe writers InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

End InitializedHeap.
End Qty.

Module Qagq.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbU Qbw QnG QJ Qbi.
Definition YcaZ {F}(addr:word 64)(q:prog 64)(s:state 64 F):Prop:=match q with
|Store a e=>forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)
|StoreByte a _=>forall dst,eval s a=Some(ValWord dst) ->addr<>byte_align dst
|_=>True end.
Definition YKq {F} addr p(s:state 64 F):=forall q t,reached p s q t ->YcaZ addr q t.
Lemma Y9C {F} addr p(s:state 64 F):YKq addr p s ->YeI p s addr.
Proof. intro Safe;split;[intros a e st dst v At;exact(Safe _ _ At dst v)|intros a e st dst At;exact(Safe _ _ At dst)]. Qed.
Lemma Y4m {F} addr p q(s:state 64 F):YKq addr p s ->
(forall u,evaluate(p,s)=(None,u) ->YKq addr q u) ->YKq addr(Seq p q)s.
Proof.
intros L R z t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;[exact(L _ _ More)|eapply R;eassumption].
Qed.
Lemma Yc7G {F} addr g p q(s:state 64 F):YKq addr p s ->
YKq addr q s ->YKq addr(If g p q)s.
Proof.
intros L R z t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[exact(L _ _ More)|exact(R _ _ More)].
Qed.
Lemma YYE {F} addr p(s:state 64 F):YcaZ addr p s ->
(forall q t,~child_run p s q t) ->YKq addr p s.
Proof. intros Safe Stop q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Step & More)];[exact Safe|exfalso;exact(Stop _ _ Step)]. Qed.
Theorem Ykr7 {F} d p:copy_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> w2n dst+size<=w2n addr ->YKq addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YYE;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YbcY s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y4m.
+ apply YYE;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[copy_store YcaZ].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
cbn[eval]in Read;destruct(eval s src)as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn[mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(is_wf_shape(structs s)One)in Read;try discriminate Read;injection Read as <-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YDQ _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybi _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
End Qagq.

Module Qvl.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import QbU Qbw QnG QJ Qbi.
Import Qagq.
Definition YbWE {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,Y2Y s dst size ->YKq addr p s.
Lemma Ydon {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@YbWE F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply YaUc,Ordinary|exact(Ycjp dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s(x & Bound & Cur & D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(YXf s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(Ykr7 d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Yapp p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Yuo]in NI;rewrite word_add_n2w in NI.
pose proof(Yor _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Yuo]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yor _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Yuo]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Lemma YiaJ {F} dst size addr p q:@YbWE F dst size addr p -> @YbWE F dst size addr q ->
@YbWE F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(Ydor _ _ _ _ P Q)|].
intros s Cur;apply Y4m;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma YiaI {F} dst size addr g p:@YbWE F dst size addr p -> @YbWE F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(Ydoq _ _ _ _ P)|].
intros s Cur;apply Yc7G;[exact(S s Cur)|apply YYE;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma YejN {F} dst size addr p q:@YbWE F dst size addr p ->
(forall s:state 64 F,Y2Y s dst size ->YKq addr q s) ->
forall s:state 64 F,Y2Y s dst size ->YKq addr(Seq p q)s.
Proof. intros(P & L)R s Cur;apply Y4m;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem YaCp {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->YeI(Yh guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64)by(pose proof(w2n_lt addr);lia).
apply Y9C;intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y2b(strlit "i")(strlit "n")YAh)in Edge end.
unfold Y2b in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(C:Y2Y en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y2Y st dst size ->YKq addr cmd st)by exact(Safe en C q t More)end.
apply(YejN dst size addr).
2:{ apply YejN;[|apply YejN;[|intros st _;apply YYE;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(Ydon dst size addr true 8)|apply(Ydon dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YAh Y1U guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply YiaI,YiaJ.
all:first[apply(Ydon dst size addr true 32)|apply(Ydon dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YAh Y1U guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qvl.

Module QsF.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Definition YTg(p:prog 64):=match p with DecCall k One f[Const n]_=>
bool_decide(k=strlit "daddr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition YbXW:list(exp 64):=[Var Local(strlit "daddr");Var Local(strlit "da");Const(n2w 20)].
Definition YaAQ:=Call(Some(None,None))(strlit "memcpy")YbXW.
Definition YbXY(p:prog 64):=match p with Call(Some(None,None))f[Var Local k;Var Local src;Const n]=>
bool_decide(f=strlit "memcpy")&&bool_decide(k=strlit "daddr")&&bool_decide(src=strlit "da")&&bool_decide(n=n2w 20)|_=>false end.
Definition Yj8:=match List.hd Skip(collect_sites YTg YaF)with DecCall _ _ _ _(Seq _ tail)=>tail|_=>Skip end.
Definition YaUV:=Seq YaAQ Yj8.
Definition Yy6:=DecCall(strlit "daddr")One(strlit "alloc")[Const(n2w 24)]YaUV.
Definition Yiw2(p:prog 64):=match p with Seq c _=>YbXY c|_=>false end.
Example dispatch_copy_parents:Ypz YbXY YaUV /\Ypz Yiw2 Yy6.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_alloc_writer_excludes:forallb(YaE YTg writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_alloc_init_excludes:forallb(YaE YTg Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yj8.
Lemma YivJ {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YaAQ s ->exists dst,Ya s(strlit "daddr")dst /\w2n dst+24<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yks _ _ _ _ _(proj1 dispatch_copy_parents)C At eq_refl)as(mid & Visit & Edge).
change(child_run(Seq YaAQ Yj8)mid YaAQ s)in Edge;inversion Edge;subst.
destruct(Yks _ _ _ _ _(proj2 dispatch_copy_parents)C Visit eq_refl)as(en & Alloc & Step).
pose proof(YAX YTg dispatch_alloc_writer_excludes dispatch_alloc_init_excludes
eq_refl eq_refl eq_refl start en Yy6 M Base eq_refl Alloc)as(hp & Pointer & Lo & Hi & Align).
unfold Yy6 in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(YN _ _ C _ _ Alloc),Yet in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 24)v(YN _ _ C _ _ Alloc)eq_refl H)as(dst & Old & Space & End & -> & _)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64))with 24 in Space;change(w2n Yy)with scratchStart in End;lia.
Qed.
Theorem Yepc {F}(start s:state 64 F)b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaAQ s ->
QJ.entry_call s(strlit "memcpy")YbXW b ls rt ->scratchStart<=w2n addr ->
YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At(vs & A & L & Tick)Floor;destruct(YivJ start s M Base At)as(dst & D & Bound).
cbn[YbXW extra.OPT_MMAP eval]in A;rewrite D in A;destruct(FLOOKUP(locals s)(strlit "da"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YaCp _ dst 20 addr);try reflexivity;lia.
Qed.
End QsF.

Module QHM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbi Qbz.
Import Qao QbU QT.
Import alignment.
Import QXc Qaa Qam.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Fixpoint bounded_writers(n:nat)(f:funname):bool:=
if boundary f then true else match n with
|O=>false
|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YbXS(fun _ _=>false)(fun _ _=>false)(bounded_writers k)body
|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->YJ site f args ->
boundary f=true ->QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst.
Theorem Yfw0 n:forall site s f args b ls rt,reached root start site s ->YJ site f args ->
bounded_writers n f=true ->QJ.entry_call s f args b ls rt ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn[bounded_writers]in Check;
destruct(boundary f)eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
-
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D in Check;[|discriminate].
pose proof(YN _ _ Code _ _ At)as Cs.
pose proof Enter as(vs & A & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs D Lookup)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(YbXT(fun _ _=>false)(fun _ _=>false)(bounded_writers n)body _ addr Check).
+ intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape(Yn _ _ _ _ _ _ Inside Visit)Call Good Entry).
+ intros a e st dst v Visit Bad;discriminate Bad.
+ intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End QHM.

Module QHN.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Definition YivE site f:=if decide(f=strlit "memcpy")then YbXY site else true.


Lemma Yepb site:YbXY site=true ->site=YaAQ.
Proof.
intros Q;unfold YbXY in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q.
destruct Q as(((Fn & K) & S) & N);apply bool_decide_spec in Fn,K,S,N;subst;reflexivity.
Qed.
Definition Yclq f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"]).
Lemma YiwF f:Yyh f=true ->f<>strlit "memcpy" ->Yclq f=true.
Proof.
unfold Yyh,Yclq;cbn[List.map existsb];repeat rewrite Bool.orb_true_iff.
intros H Diff;assert(bool_decide(f=strlit "memcpy")<>true)by(intro V;apply bool_decide_spec in V;exact(Diff V));tauto.
Qed.
End QHN.

Module QO2.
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
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Definition account_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"acct_new";"decode_account_from_leaf";"keccak256";"key_to_nibbles";"sk_make"]).
Definition YbBI:=List.map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"].
End QO2.

Module Qdq.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.
Import Qfk.
Definition Yg3:=strlit "u256_ws".
Definition Yab2:=discard "u256_ws_init" [].
Definition after_workspace:=match YC9 with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Example workspace_path:
YC9=Seq(discard "ssz_init" [])(Seq(discard "mpt_init" [])(Seq Yab2 after_workspace)).
Proof. reflexivity. Qed.
Definition YJm f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "u256_ws_init")).
Example workspace_table_checked:List.forallb(entry_ok Yg3 YJm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_suffix_checked:keeps_key Yg3 YJm after_workspace=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YliR {F} (s u:state 64 F)p:
code s=Yi -> reached after_workspace s p u ->
FLOOKUP(globals u)Yg3=FLOOKUP(globals s)Yg3.
Proof. intros C R;apply(proj2(Yam _ _ workspace_table_checked _ _ _ _ C workspace_suffix_checked R)). Qed.
Theorem Ybta {F} (s t:state 64 F)hp:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->FLOOKUP(globals s)Yg3=Some(ValWord(n2w 0)) ->
evaluate(Yab2,s)=(None,t) ->
let frontier:=Yaa hp(n2w 640)in
w2n hp+640<=w2n frontier /\w2n frontier<=w2n Yy /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\
forall p u,reached after_workspace t p u ->FLOOKUP(globals u)Yg3=Some(ValWord hp).
Proof.
intros C Hp Hi Zero E frontier;pose proof(evaluate_code_invariant _ _ _ _ E)as Ct.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & last & _ & L & Run & _ & ->).
assert(D:FLOOKUP Yi(strlit "u256_ws_init")=Some([],(Yh guestFn_u256_ws_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in * end.
change(evaluate(Seq(If(Cmp asm.Equal(Var Global Yg3)(Const(n2w 0))) (Yk2 Yg3 640)Skip)(panLang.Return(Const(n2w 0))),child)=(Some(panSem.Return rv),last))in Run.
destruct(YaB(If(Cmp asm.Equal(Var Global Yg3)(Const(n2w 0))) (Yk2 Yg3 640)Skip)_ child last rv eq_refl Run)as(mid & Guard & Ret).
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval extra.OPT_MMAP]in Guard.
change(FLOOKUP(globals child)Yg3=Some(ValWord(n2w 0)))in Zero.
rewrite Zero in Guard.
change(evaluate(Yk2 Yg3 640,child)=(None,mid))in Guard.
destruct(Yr6 child mid _ 640 hp C Hp Hi eq_refl Guard)as(Room & Limit & _ & G).
destruct(Yly mid last(Const(n2w 0))(n2w 0)rv eq_refl Ret)as(-> & ->).
split;[exact Room|split;[exact Limit|split]].
- change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord frontier));rewrite G,!FLOOKUP_UPDATE;reflexivity.
- intros p u R;rewrite(YliR _ _ _(eq_trans Ct C)R).
change(FLOOKUP(globals mid)Yg3=Some(ValWord hp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdq.

Module QiM.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.
Import Qfk.
Import SourceSemantics.
Import Qdq Qan.
Fixpoint declared_literal key(expected:word 64) (prior:bool) (ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name expr::tail=>declared_literal key expected(if decide(key=name)then
match expr with Const w=>bool_decide(w=expected)|_=>false end else prior)tail
|_::tail=>declared_literal key expected prior tail end.
Lemma Ybqb {F} key expected ds(s t:state 64 F)prior:
(prior=true ->FLOOKUP(globals s)key=Some(ValWord expected)) ->
evaluate_decls s ds=Some t ->declared_literal key expected prior ds=true ->
FLOOKUP(globals t)key=Some(ValWord expected).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E Quote.
- injection E as <-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_literal]in Quote;
try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)in E;[|discriminate E];refine(IH _ _ _ E Quote).
cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne].
+ subst;destruct e;try discriminate;intro Same;apply bool_decide_spec in Same;subst;injection V as <-;destruct(decide _);congruence.
+ intro P;destruct(decide _);[congruence|apply Before,P].
Qed.
Lemma YGk {F} (s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)Yg3=Some(ValWord(n2w 0)).
Proof. intro E;apply(Ybqb Yg3(n2w 0)guestAst s t false);[discriminate|exact E|vm_compute;reflexivity]. Qed.

Definition YW8:=Seq Ymg(Seq YmB(Seq(discard "ssz_init" [])(discard "mpt_init" []))).
Lemma YbnZ {F}:@YaFp F YW8.
Proof. apply(YvL YeqZ YfT3);vm_compute;reflexivity. Qed.
Lemma Yapk {F} p(s t:state 64 F):
code s=Yi ->keeps_key Yg3 YJm p=true ->
evaluate(p,s)=(None,t) -> FLOOKUP(globals t)Yg3=FLOOKUP(globals s)Yg3.
Proof. intros C Q E;exact(Yao _ _ workspace_table_checked(p,s)C Q _ _ E). Qed.
Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
End QiM.

Module QauB.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Qcu Qpw.
Import QqC Qaa.
Definition YcLZ(p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|DecCall _ _ _ _ _=>true|_=>false end.
Section GlobalChecks.
Context {F:Type} (keys:list mlstring)(valid:fmap mlstring(panSem.v 64)->Prop).
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Context(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis sites:forall p s,reached root start p s ->YcLZ p=false ->
Yagw keys p \/YVZ valid 0 p s.
Local Opaque evaluate Yi.
Lemma YiWs(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->YVZ valid 0(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intro At.
pose proof(YN _ _ Code _ _ At)as C.
assert(Children:YdxA valid 0 p s).
{ intros q u Edge;exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ At Edge)). }
destruct(YcLZ p)eqn:Compound.
2:{ destruct(sites p s At Compound)as[Safe|Done];[exact(YbZW keys valid agrees 0 p s C Safe Children)|exact Done]. }
destruct p;try discriminate Compound;try solve[apply Yf3L;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e)as[val|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
exact(Children _ _(dec_run _ _ _ _ _ _ V Sh)_ _ B Ok Low Range).
- destruct(evaluate(p1,s))as[[x|]u]eqn:B.
+ injection E as <- <-;exact(Children _ _(seq_left_run p1 p2 s)_ _ B Ok Low Range).
+ refine(Children _ _(seq_right_run _ _ _ _ B)_ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _(seq_left_run p1 p2 s)_ _ B I ltac:(lia)Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G)as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s))as[exit u]eqn:B;pose proof(Children _ _(while_body_run _ _ _ _ G Nz K)exit u B)as Body.
destruct exit as[[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _(while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto))_ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

Theorem Ydxz:valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Initial p s R;induction R;[exact Initial|].
assert(Post:forall q u,child_run p s q u ->YVZ valid 0 q u).
{ intros a st Edge;exact(YiWs(a,st)(reached_child _ _ _ _ _ _ R Edge)). }
destruct H;try exact IHR.
- exact(Post _ _(seq_left_run _ _ _)_ _ H Logic.I(N.le_0_l _)IHR).
- exact(Post _ _(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _)IHR).
- exact(Post _ _(called_run _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)IHR).
- exact(Post _ _(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 Logic.I(N.le_0_l _)IHR).
Qed.
End GlobalChecks.
End QauB.

Module Qo2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QT Qax Qjb.

Definition YjFk:=
Eval vm_compute in grow_preparation 25[strlit "merge_tx_into_block"].
Definition merge_name f:=existsb(fun member=>bool_decide(f=member))YjFk.
Import finite_map alist.
Import panSem.
Import QN Qaf QJ QaU.

Definition YbuD(p:prog 64):bool:=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Definition YjFV:=map strlit["memcpy";"htab_new";"htab_new_node";"htab_new_leaf";"htab_new_internal";"htab_grow";"htab_set"].
Definition Ygjz f:=existsb(fun name=>bool_decide(f=name))YjFV.






Definition YjE0(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
negb(merge_name(fst d)) || Ygjz(fst d) ||
match Ya23 YbuD d with[]=>true|_=>false end.






Local Opaque Yi evaluate.


Example merge_root_decl:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).




Local Opaque merge_name Ygjz YjE0 FLOOKUP FUPDATE_LIST.


Local Transparent Yi.
End Qo2.

Module QaYy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QU Qaw QvJ QlA QjZ Qjm.
Open Scope N_scope.
Local Opaque evaluate.

Definition Ya8w tag :=
Seq(Y0g(strlit "scratch_release") (Yabx tag))
(Y0g(strlit "frame_mem_release") (YajJ tag)).

Theorem Yei9 {F} tag(s t:state 64 F) :
code s=Yi -> Y7 s ->
(forall scratch frame,eval s(Yabx tag)=Some(ValWord scratch) ->
eval s(YajJ tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ YU8 scratch frame) ->
evaluate(Ya8w tag,s)=(None,t) -> Y7 t.
Proof.
intros Code(hp & fp & sp & (Heap & Fp & Sp) & Order)Marks Run.
unfold Ya8w in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y0g(strlit "scratch_release") (Yabx tag),s))as[[r|]u]eqn:First;[discriminate|].
destruct(Ycyy _ _ _ _ _ scratch_release_decl Code First)as(scratch & ReadS & Scratch & Memory & Locals).
destruct(Ycyy _ _ _ _ _ frame_release_decl(eq_trans(evaluate_code_invariant _ _ _ _ First)Code)Run)
as(frame & ReadF & Frame & _ & _).
destruct(evaluate_invariants _ _ _ _ First)as(Domain & _ & _ & _ & _ & Structs & _).
rewrite(Ykuz tag s u Locals Memory Domain Structs)in ReadF.
destruct(Marks _ _ ReadS ReadF)as(End & Align & Safe).
exists hp,frame,scratch;split.
- unfold YaL;rewrite Frame,Scratch,!FLOOKUP_UPDATE;auto.
- unfold YbK,YU8 in *;tauto.
Qed.
End QaYy.

Module Qwa.
Import Base Classical.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import QlA QvJ QaYy.

Definition YdvY tag(p:prog 64):bool :=
match p with
|Call(Some(None,None))f[x] =>
bool_decide(f=strlit "frame_mem_release") && YbKT x(YajJ tag)
|_=>false
end.

Lemma YiOF tag p :
YdvY tag p=true ->p=Y0g(strlit "frame_mem_release") (YajJ tag).
Proof.
destruct p;cbn[YdvY];try discriminate.
destruct o as[[dest handler]|];try discriminate;destruct dest,handler;try discriminate.
destruct l as[|x[|y xs]];try discriminate.
intros H;apply Bool.andb_true_iff in H as[Name Operand].
apply bool_decide_spec in Name;apply YcZJ in Operand;subst;reflexivity.
Qed.

Definition YaXQ a b :=
match YbMi a with
|Some tag=>if YdvY tag b then Some tag else None
|None=>None
end.

Lemma Ycvd a b tag:YaXQ a b=Some tag ->Seq a b=Ya8w tag.
Proof.
unfold YaXQ;destruct(YbMi a)as[kind|]eqn:First;[|discriminate].
destruct(YdvY kind b)eqn:Second;[|discriminate].
intro E;injection E as <-;rewrite(Ykc9 _ _ First), (YiOF _ _ Second);reflexivity.
Qed.

Definition YctE f(args:list(exp 64)) :=
if bool_decide(f=strlit "frame_mem_release")then false
else if bool_decide(f=strlit "scratch_release")then
match args with[Var Local key]=>bool_decide(key=strlit "mark")|_=>false end
else true.

Fixpoint complete_pairs(p:prog 64):bool :=
match p with
|Seq a(Seq b tail as rest)=>
match YaXQ a b with Some _=>complete_pairs tail|None=>complete_pairs a && complete_pairs rest end
|Seq a b=>
match YaXQ a b with Some _=>true|None=>complete_pairs a && complete_pairs b end
|While _ b|Dec _ _ _ b=>complete_pairs b
|If _ a b=>complete_pairs a && complete_pairs b
|DecCall _ _ f args b=>YctE f args && complete_pairs b
|Call(Some(_,Some(_,(_,h))))f args=>YctE f args && complete_pairs h
|Call _ f args=>YctE f args
|_=>true
end.

Example guest_release_pairs_complete :
forallb(fun d=>complete_pairs(fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qwa.

Module QdiX.
Import Base.
Import finite_map alist.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qwa.
Local Opaque guestAst.

Lemma Yh7v {F} (s:state 64 F)f args body ls sh:
code s=Yi ->QJ.entry_call s f args body ls sh ->complete_pairs body=true.
Proof.
intros Code(values & Args & Entry & Clock).
unfold lookup_code in Entry;rewrite Code in Entry.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in Decl.
rewrite FLOOKUP_FUPDATE_LIST in Decl.
destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate].
injection Decl as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found.
pose proof guest_release_pairs_complete as Checked.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Checked;[exact Checked|exact Found].
Qed.
End QdiX.

Module Qa3S.
Import Base.
Import panLang.
Import panSem.
Import QN QJ Qwa QdiX.

Inductive pair_prefix : prog 64 -> Prop :=
|pair_at_end a b tag:YaXQ a b=Some tag ->pair_prefix(Seq a b)
|pair_before_tail a b tail tag:YaXQ a b=Some tag ->pair_prefix(Seq a(Seq b tail)).

Lemma Yei7 {F} p(s:state 64 F)q u:
code s=Yi ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->complete_pairs q=true.
Proof.
intros C P Prefix Child;destruct Child;try solve[eapply Yh7v;eassumption].
all: cbn[complete_pairs]in P;try exact P.
all: try solve[apply Bool.andb_true_iff in P;tauto].
all: try match goal with |- complete_pairs ?q=true =>
lazymatch type of P with context[match ?b with Seq _ _=>_ | _=>_ end] => destruct b end;
cbn[complete_pairs]in P;
repeat match type of P with context[match YaXQ ?a ?b with _=>_ end] =>
destruct(YaXQ a b)eqn:Tag;[exfalso;apply Prefix;first[eapply pair_at_end;exact Tag|eapply pair_before_tail;exact Tag]|]end;
apply Bool.andb_true_iff in P;tauto end.
all: try solve[destruct(negb _);apply Bool.andb_true_iff in P;tauto].
Qed.
End Qa3S.

Module QbG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qwa Qa3S QaYy QlA QvJ.
Local Opaque evaluate.

Definition YahH tag:=Y0g(strlit "scratch_release") (Yabx tag).
Definition Ya4t tag:=Y0g(strlit "frame_mem_release") (YajJ tag).

Lemma Yj5B p : pair_prefix p ->
exists tag,p=Seq(YahH tag) (Ya4t tag) \/
exists tail,p=Seq(YahH tag) (Seq(Ya4t tag)tail).
Proof.
intros[a b tag Match|a b tail tag Match];exists tag;pose proof(Ycvd _ _ _ Match)as E.
- left;exact E.
- right;exists tail;unfold Ya8w in E;injection E as -> ->;reflexivity.
Qed.

Lemma YgRS {F} f arg(s u:state 64 F)q :
child_run(Y0g f arg)s q u ->
exists ls sh,QJ.entry_call s f[arg]q ls sh.
Proof. intro Edge;inversion Edge;subst;eexists;eexists;eassumption. Qed.

Lemma seq_child_cases {F} a b(s u:state 64 F)q :
child_run(Seq a b)s q u -> (q=a /\ u=s) \/ (q=b /\ evaluate(a,s)=(None,u)).
Proof. intro Edge;inversion Edge;subst;auto. Qed.

Lemma Yj5t tag:
YaXQ(YahH tag) (Ya4t tag)=Some tag.
Proof. destruct tag;reflexivity. Qed.
End QbG.

Module QBB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbB Qch QaU QN QG QbG QlA.

Definition Yhf3 p:=match YbMi p with Some system_pair=>true|_=>false end.
Definition YfcN:=Yi6 Yhf3.
Definition YfcF:=Yi6 YfcN.
Definition YblI:=List.hd panLang.Skip(YeS YfcN QG.entry_call).
Definition Ybab:=List.hd panLang.Skip(YeS YfcF QG.entry_call).
Definition Yat8:=match Ybab with Seq p _=>p|_=>panLang.Skip end.
Example system_pair_ancestry:
Ypz Yhf3 YblI /\
Ypz YfcN Ybab.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_copy_pair_shape:
Ybab=Seq Yat8 YblI.
Proof. reflexivity. Qed.
End QBB.

Module Qabe.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbB Qch QaU QN QG QbG QlA.

Import QBB.
Definition YfcE:=Yi6 YfcF.
Definition YfcP:=Yi6 YfcE.
Definition YfcO:=Yi6 YfcP.
Definition YfcW:=Yi6 YfcO.
Definition Ydb8:=List.hd panLang.Skip(YeS YfcE QG.entry_call).
Definition YcDd:=List.hd panLang.Skip(YeS YfcP QG.entry_call).
Definition Yd0Z:=List.hd panLang.Skip(YeS YfcO QG.entry_call).
Definition Yon:=List.hd panLang.Skip(YeS YfcW QG.entry_call).

Example system_mark_ancestry:
Ypz YfcF Ydb8 /\
Ypz YfcE YcDd /\
Ypz YfcP Yd0Z /\
Ypz YfcO Yon.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qabe.

Module QbJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import QbB Qch QaU QN QG QbG QlA.

Import QBB.
Import Qabe.

Definition YH7:=Yi6 YfcW.
Definition YfcZ:=Yi6 YH7.
Definition YltR:=Yi6 YfcZ.
Definition YeX:=List.hd panLang.Skip(YeS YH7 QG.entry_call).
Definition Yapu:=List.hd panLang.Skip(YeS YfcZ QG.entry_call).
Definition Yat7:=List.hd panLang.Skip(YeS YltR QG.entry_call).

Example system_output_ancestry:
Ypz YfcW YeX /\
Ypz YH7 Yapu /\
Ypz YfcZ Yat7.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ybk:prog 64:=panLang.Call(Some(None,None))(strlit "incorporate_tx_into_block")[].
Example system_incorporate_shape:YeX=Seq Ybk Yon.
Proof. vm_compute;reflexivity. Qed.
Example system_tail_shape:Yapu=Seq panLang.Skip YeX.
Proof. vm_compute;reflexivity. Qed.
Example system_binding_shape:
exists args,Yat7=DecCall(strlit "out")One(strlit "process_message_call")args Yapu.
Proof. eexists;vm_compute;reflexivity. Qed.
End QbJ.

Module Qcg.
Import Base.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qam Qav Qhj Qap QbJ.
Local Opaque evaluate Yi.

Definition YbG:prog 64:=panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[].
Definition Y51:prog 64:=panLang.Call(Some(None,None))(strlit "merge_tx_into_block")[].
Example incorporation_body_exact:
Yh guestFn_incorporate_tx_into_block=
Seq YbG(Seq Y51(panLang.Return(panLang.Const(words.n2w 0)))).
Proof. reflexivity. Qed.
Example incorporated_lookup:FLOOKUP Yi(strlit "incorporate_tx_into_block")=
Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
End Qcg.

Module QdF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qbw QbU QaL Qax Qjb Qo2 Qcg QbJ Qaa.

Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Definition Ylvh := Eval vm_compute in
grow_preparation 10[strlit "htab_item";strlit "htab_get";strlit "alloc"].
Definition Yfdu f := existsb(fun reader => bool_decide(f = reader))Ylvh.
Example table_readers_closed :
forallb(YaE YbuD Yfdu) (functions guestAst) = true.
Proof. vm_compute;reflexivity. Qed.
Example table_reader_effects :
(YoO(Yh guestFn_htab_item),YoO(Yh guestFn_htab_get)) =
(true,true).
Proof. vm_compute;reflexivity. Qed.

Lemma YeWJ {F} p(s t : state 64 F)r a :
code s = Yi -> excludes_site YbuD Yfdu p = true ->
YoO p = true -> evaluate(p,s) = (r,t) -> memory t a = memory s a.
Proof.
intros Code Excludes Checked Run.
assert(Layout : YeI p s a).
{ split;intros address value state dst; [intros v Reach|intro Reach];
pose proof(YaT YbuD Yfdu table_readers_closed
p s _ state Code Excludes Reach)as Impossible;discriminate. }
exact(YgH p s a Code Layout(p,s) (reached_root _ _)Checked r t Run).
Qed.









Local Opaque Yi evaluate.

Lemma YeJi name vs ps body sh p ls rt :
FLOOKUP Yi(strlit name) = Some(ps,(body,sh)) ->
lookup_code Yi(strlit name) (vs : list(panSem.v 64)) = Some(p,(ls,rt)) ->
p = body.
Proof.
intros Decl Lookup. unfold lookup_code in Lookup. rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;congruence.
Qed.

Ltac lookup_merge_table_body lookup concrete :=
lazymatch type of lookup with
| lookup_code Yi(strlit ?name) ?vs = Some(?p,(?ls,?rt)) =>
let declared := fresh "Declared" in
let equality := fresh "Body" in
assert(declared : exists ps sh,FLOOKUP Yi(strlit name) = Some(ps,(concrete,sh)))
by(vm_compute;do 2 eexists;reflexivity);
destruct declared as(ps & sh & declared);
pose proof(YeJi name vs ps concrete sh p ls rt declared lookup)as equality;
subst p
end.

 
End QdF.

Module QeZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QaP QlA.

Definition YgwL key f:bool:=
bool_decide(key=strlit "out") && bool_decide(f=strlit "process_message_call").
Definition Ygw1(p:prog 64):bool:=
match YbMi p with Some system_pair|Some transaction_pair=>true|_=>false end.
Definition YdCn key flag:=negb(bool_decide(key=strlit "out")) && flag.
Definition YgwJ key f flag:=YgwL key f || YdCn key flag.
Definition YbLk p flag:=framed(strlit "out")p && flag.

Fixpoint output_flow(flag:bool) (p:prog 64):bool:=
(negb(Ygw1 p) || flag) &&
match p with
|Seq a b=>output_flow flag a && output_flow(YbLk a flag)b
|If _ a b=>output_flow flag a && output_flow flag b
|While _ b=>output_flow(YbLk b flag)b
|Dec key _ _ b=>output_flow(YdCn key flag)b
|DecCall key _ f _ b=>output_flow(YgwJ key f flag)b
|Call(Some(_,Some(_,(_,h))))_ _=>output_flow false h
|_=>true end.

Example output_flows_checked:forallb(fun d=>output_flow false(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QeZ.

Module Qd8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QN QG QeZ QBB Qlb Qcu QbO QaN Qct Qax QpR QfC.

Definition YBT p:=
YjK[]p && YhO p && excludes_site YlV YC7 p.
Fixpoint checked_output_tails(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>checked_output_tails a && checked_output_tails b
|DecCall key _ f _ b=>(negb(YgwL key f) || YBT b) && checked_output_tails b
|Dec _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>checked_output_tails b
|_=>true end.
Example caller_output_tails_checked:
forallb(fun d=>checked_output_tails(fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YdJN(p:prog 64):bool:=
Ygw1 p || match p with
|If(Cmp _ _(Var Local key))_ _=>bool_decide(key=strlit "system_ret_n")
|_=>false end.
Example output_retention_observer_checked:
YdJN Yat8=true /\
forallb(YaE YdJN writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import finite_map alist.
Import panSem.
Import QJ Qaf.
Local Opaque guestAst Yi.

Lemma YhZ9(ds:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body rt:
forallb(fun d=>checked_output_tails(fst(snd(snd d))))ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->checked_output_tails body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[value|]eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma YhUt {F} (s:state 64 F)tab f args p ls sh:
(forall name ps body rt,FLOOKUP tab name=Some(ps,(body,rt)) ->checked_output_tails body=true) ->
code s=tab ->QJ.entry_call s f args p ls sh ->checked_output_tails p=true.
Proof.
intros All C(vs & Args & L & Time);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP tab f)as[[ps[p0 rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as <- _ _|discriminate].
exact(All f ps p0 rt D).
Qed.
Lemma Yks9 {F} root(start s:state 64 F)p:
code start=Yi ->checked_output_tails root=true ->
reached root start p s ->checked_output_tails p=true.
Proof.
intros C Initial At;induction At;[exact Initial|].
pose proof(YN _ _ C _ _ At)as Code;destruct H;cbn[checked_output_tails]in IHAt;try exact IHAt.
all:try solve[apply Bool.andb_true_iff in IHAt;tauto].
all:try solve[destruct(negb _);apply Bool.andb_true_iff in IHAt;tauto].
all: eapply(YhUt s Yi);[|exact Code|eassumption].
all: exact(fun name ps body rt=>YhZ9(functions guestAst)name ps body rt caller_output_tails_checked).
Qed.
End Qd8.

Module QeM.
Import Base Classical.
Import string.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QaP QlA QbG QeZ Qbt QJ Qaf QG QaN Qam QaC QbD.
Import Qd8.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate Ybe.

Lemma YjYu(ds:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body rt:
forallb(fun d=>output_flow false(fst(snd(snd d))))ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->output_flow false body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[value|]eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma YjXD {F} tab(s:state 64 F)f args body ls sh:
(forall name ps p rt,FLOOKUP tab name=Some(ps,(p,rt)) ->output_flow false p=true) ->
code s=tab ->QJ.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
intros Bodies C(vs & Args & Look & Time);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP tab f)as[[ps[p rt]]|]eqn:L;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as <- _ _|discriminate].
exact(Bodies f ps p rt L).
Qed.

Lemma YgwS {F} (s:state 64 F)f args body ls sh:
code s=Yi ->QJ.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
apply(YjXD Yi s f args body ls sh).
exact(fun name ps p rt=>YjYu(functions guestAst)name ps p rt output_flows_checked).
Qed.
Local Transparent Ybe.
Example output_wrapper_decl:
FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybe,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ybe.

Section Output.
Context {F:Type} (root:prog 64) (start:state 64 F).


Definition YjYw flag p(s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
Ya s(strlit "out")ptr /\reached root start Ybe entry /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=Yi /\globals caller=globals returned /\YBT tail=true /\
reached tail caller p s.




Definition YjXA ptr(returned:state 64 F)tail caller:Prop:=
exists callsite args sh,reached root start(DecCall(strlit "out")sh(strlit "process_message_call")args tail)callsite /\
caller=set_var(strlit "out")(ValWord ptr)(set_locals(locals callsite)returned).
Definition Yeej flag p(s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
Ya s(strlit "out")ptr /\reached root start Ybe entry /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=Yi /\globals caller=globals returned /\YBT tail=true /\
reached tail caller p s /\YjXA ptr returned tail caller.

Lemma YbU1 flag p q(s t:state 64 F):
FLOOKUP(locals t)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->
child_run p s q t ->Yeej flag p s ->Yeej flag q t.
Proof.
intros Keep Edge H Q;destruct(H Q)as(ptr & en & ret & tail & caller & Out & At & Run & Earlier & C & G & Tail & Trace & Binding).
pose proof(YA8 _ _ _ _ Edge)as Time.
exists ptr,en,ret,tail,caller;repeat split;try assumption.
- unfold Ya;congruence.
- lia.
- exact(reached_child _ _ _ _ _ _ Trace Edge).
Qed.

Lemma YhN0:
code start=Yi ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\Yeej flag p s.
Proof.
intros C Root RootTail p s Path;induction Path.
- exists false;split;[exact Root|intros H;discriminate H].
- destruct IHPath as(flag & Checked & Origin).
pose proof(YN _ _ C _ _ Path)as Code.
pose proof H as Edge.
pose proof(Yks9 _ _ _ _ C RootTail Path)as TailCheck.
destruct H;cbn[output_flow]in Checked;apply Bool.andb_true_iff in Checked as[_ Rest].
+ exists(YdCn x flag);split;[exact Rest|].
intro Good;unfold YdCn in Good;apply Bool.andb_true_iff in Good as[Key Known].
eapply(YbU1 flag _ _ s(set_var x val s));[|exact Edge|exact Origin|exact Known].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=strlit "out"))as[->|];[discriminate Key|reflexivity].
+ exists flag;apply Bool.andb_true_iff in Rest as[Left _];split;[exact Left|].
exact(YbU1 flag _ _ s s eq_refl Edge Origin).
+ exists(YbLk p flag);apply Bool.andb_true_iff in Rest as[_ Rest];split;[exact Rest|].
intro Good;apply Bool.andb_true_iff in Good as[Frame Known].
exact(YbU1 flag _ _ s u(Ybl _ _ Frame _ _ _ H I)Edge Origin Known).
+ exists flag;split.
* apply Bool.andb_true_iff in Rest;destruct(negb _);tauto.
* exact(YbU1 flag _ _ s s eq_refl Edge Origin).
+ exists false;split;[exact(YgwS s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists false;split;[exact(YgwS s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists(YbLk p flag);split;[exact Rest|].
intros Good;apply Bool.andb_true_iff in Good as[_ Known].
exact(YbU1 flag _ _ s(dec_clock s)eq_refl Edge Origin Known).
+ exists(YbLk p flag);split.
* change((true && output_flow(YbLk p(YbLk p flag))p)%bool=true).
unfold YbLk in *;destruct(framed _ _);exact Rest.
* intros Good;apply Bool.andb_true_iff in Good as[Frame Known].
exact(YbU1 flag _ _ s u(Ybl _ _ Frame _ _ _ H2 ltac:(destruct H3 as[->| ->];exact I))Edge Origin Known).
+ exists false;split;[exact Rest|intros X;discriminate X].
+ exists(YgwJ key f flag);split;[exact Rest|].
intro Good;apply Bool.orb_true_iff in Good as[New|Old].
* apply Bool.andb_true_iff in New as[Key Name];apply bool_decide_spec in Key,Name;subst key f.
pose proof H as(vs & Args & Look & Fresh).
unfold lookup_code in Look;rewrite Code,output_wrapper_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as <- _ <-|discriminate].
destruct(Ye4 val ltac:(eassumption))as(ptr & ->).
exists ptr,(set_locals ls(dec_clock s)),u,q,(set_var(strlit "out")(ValWord ptr)(set_locals(locals s)u));split.
-- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- split;[eapply reached_child;[exact Path|eapply bound_run;exact H]|].
split;[eassumption|split;[apply N.le_refl|]].
split.
++ match goal with Exec:evaluate(Ybe,_)=(Some(panSem.Return _),u) |- _=>
exact(eq_trans(evaluate_code_invariant _ _ _ _ Exec)Code)
end.
++ split;[reflexivity|split;[|split;[apply reached_root|eexists;exists args,sh;split;[exact Path|reflexivity]]]].
cbn[checked_output_tails]in TailCheck;apply Bool.andb_true_iff in TailCheck as[FreshTail _].
exact FreshTail.
* apply Bool.andb_true_iff in Old as[Key Known].
eapply(YbU1 flag _ _ s _);[|exact Edge|exact Origin|exact Known].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=strlit "out"))as[->|];[discriminate Key|reflexivity].
Qed.
Lemma Ygw9:
code start=Yi ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\YjYw flag p s.
Proof.
intros C Check T p s At;destruct(YhN0 C Check T p s At)as(flag & Flow & Origin).
exists flag;split;[exact Flow|intros Live].
destruct(Origin Live)as(ptr & en & ret & tail & caller & Name & Entry & Run & Time & Code & Globals & Checked & Trace & _).
exists ptr,en,ret,tail,caller;auto 9.
Qed.
End Output.
End QeM.

Module QcfW.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import extra.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters.
Import QbN Qc2 QU QaY QdB QdQ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycl0(base:word 64)ret:=
exists(buf:word 64)n,w2n base<=w2n buf<w2n base+10 /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord buf;ValWord(n2w n)].
Definition transaction_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t")))Skip.
Lemma YlBf {F}(s t:state 64 F)dst p:
Ya s(strlit "start")dst ->Ya s(strlit "p")p ->
evaluate(transaction_prefix,s)=(None,t) ->
Ya t(strlit "p")p /\(Ya t(strlit "start")dst \/Ya t(strlit "start")(dst-n2w 1)%w).
Proof.
intros D P E;unfold transaction_prefix in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]in E;try discriminate E;destruct(negb _)in E.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;auto. }
destruct(Ya3 _ _ _ _ E)as(u & A & Store);destruct(YcU _ _ _ _ A)as(v & Read & ->).
cbn[eval OPT_MMAP loc]in Read;rewrite D in Read;injection Read as <-.
unfold Ya;rewrite(YaEA _ _ _ _ Store);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma YfYD {F}(s t:state 64 F)base dst p ret:
Ya s(strlit "start")dst ->Ya s(strlit "p")p ->
256<=w2n base ->w2n base<=w2n dst<w2n base+10 ->
w2n base+10<=w2n p<=heapEnd+225 ->
evaluate(panLang.Return(panLang.RStruct[loc "start";Op asm.Sub[loc "p";loc "start"]]),s)=(Some(panSem.Return ret),t) ->
Ycl0 base ret.
Proof.
intros D P Low Dest End Run;pose proof(Yuw _ _ _ _ Run)as R.
cbn[eval loc OPT_MMAP]in R;rewrite !D,P in R.
change(Some(panSem.RStruct[ValWord dst;ValWord(p-dst)%w])=Some ret)in R;injection R as <-.
exists dst,(w2n(p-dst)%w);rewrite n2w_w2n;split;[exact Dest|split;[|reflexivity]].
rewrite word_sub_w2n;[lia|apply WORD_LS;lia].
Qed.
End QcfW.

Module QcpS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.

Import Qbhq Qm6 Q0w QQ Qg1 QU QaC QcJ QY QaM Qaoy Qam QJ Qc2.
Open Scope N_scope.
Local Opaque evaluate.
Definition YhpK:=match YbmZ with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Definition YjmP:=match prefix_target(Ya3x "j") [strlit "ns"]YhpK with Some p=>p|_=>Skip end.
End QcpS.

Module QaIG.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qbc QT QU Qfx QQ QMr Q2I Qakt.
Open Scope N_scope.
Local Opaque evaluate.

 
Theorem Ydf6 {F} (s t:state 64 F)dst len ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
9<=w2n len<=55 ->w2n dst+128<dimword 64 ->
evaluate(YLl,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\w2n dst+(1+w2n len)<=heapEnd+31 /\
globals t=globals s /\YdA s t(w2n dst)(1+w2n len).
Proof.
intros M D Nn Width Fit Run.
assert(Ne:len<>n2w 1)by(intros ->;change(9<=1<=55)in Width;lia).
pose proof(branch_guard s _ _(n2w 1)Nn)as Guard;destruct(bool_decide _)eqn:Test in Guard;[apply bool_decide_spec in Test;contradiction|].
rewrite evaluate_eqn in Run;cbn[YLl Yh Ast.guestFn_rlp_encode_bytes body evaluate_body]in Run;
rewrite fix_clock_evaluate,(Yn1 _ _ _ _ Guard),(evaluate_eqn Skip)in Run.
change(evaluate(Ycb9,s)=(Some(panSem.Return ret),t))in Run.
destruct(Yg61 _ _ _ _ _(proj1 M)D Nn(proj2 Width)ltac:(lia)Run)as(R & G & Mem).
destruct(YfGd _ _ _ _ _ M D Nn Fit Run)as(k & _ & End & Val & _).
unfold YabJ in End.
assert(B:heapEnd+31<dimword 64)by(vm_compute;reflexivity).
assert(K:k<dimword 64)by lia.
rewrite R in Val;injection Val as Eq;change((1+w2n len)mod dimword 64=k mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia.
repeat split;try assumption;lia.
Qed.
End QaIG.

Module Qbk0.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import Q2I QSK QbmI.
Import QSJ QaIG.
Definition Yb7o src width:=YLT(strlit "rlp_encode_bytes")[loc "p";src;Const(n2w width)].
Lemma YdvI {F} (s u t:state 64 F)p src width:
mapped s ->Ya s(strlit "p")p ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(Yb7o src width,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
Ya t(strlit "p")(p+n2w(1+width))%w /\w2n p+(1+width)<=heapEnd+31 /\
globals t=globals s /\YdA s t(w2n p)(1+width) /\
forall key,key<>strlit "p" ->key<>strlit "w" ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros M P Width Fit Call Advance;destruct(YapK _ _ _ _ Call)as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
destruct(Ydf6 entry z p _ val M D Nn ltac:(rewrite Id;exact Width)Fit Run)as(R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;destruct(YaS8 _ _ _ _ _ P Advance)as(Pt & Gt & Mt).
split;[exact Pt|split;[exact Bound|split;[exact(eq_trans Gt G)|split]]].
- intros a Outside;rewrite Mt;apply Mem;exact Outside.
- intros key Kp Kw;destruct(YcU _ _ _ _ Advance)as(v & _ & ->).
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _] => destruct test;try congruence end;reflexivity.
Qed.

Definition Ygfx:exp 64:=Op asm.Add[loc "keys";Panop Mul[loc "j";Const(n2w 32)]].
Definition YjMi:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition key_row:=Seq(Yb7o Ygfx 32)(Seq cursor_advance YjMi).
Definition key_rows:=While(Cmp asm.Lower(loc "j")(loc "ns"))key_row.

Theorem YiA4 {F} (s t:state 64 F)j ns p:
mapped s ->Ya s(strlit "j")j ->Ya s(strlit "ns")ns ->
Ya s(strlit "p")p ->w2n j<=w2n ns ->w2n p<=heapEnd+100 ->
evaluate(key_rows,s)=(None,t) ->
let bytes:=33*(w2n ns-w2n j)in
Ya t(strlit "p")(p+n2w bytes)%w /\w2n p+bytes<=N.max(w2n p)(heapEnd+31) /\
globals t=globals s /\YdA s t(w2n p)bytes.
Proof.
remember(clock s)as fuel;revert s Heqfuel t j ns p.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> t j ns p M J Ns P Le Fit E.
rewrite evaluate_eqn in E;cbn[key_rows evaluate_body eval loc]in E;rewrite J,Ns in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n j <? w2n ns)eqn:Test.
2:{ apply N.ltb_ge in Test;assert(Eq:w2n ns-w2n j=0)by lia;rewrite Eq;cbn;injection E as <-;rewrite(proj1 WORD_ADD_0);repeat split;try assumption;try lia;intros;reflexivity. }
apply N.ltb_lt in Test;cbn in E;destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(key_row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yih key_row eq_refl _ _ _ Body)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(Ya3 _ _ _ _ Body)as(a & Call & Tail);destruct(Ya3 _ _ _ _ Tail)as(b & Advance & Next).
assert(Room:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdvI(dec_clock s)a b p Ygfx 32 M P ltac:(lia)ltac:(lia)Call Advance)
as(Pb & Bound & Gb & Outside & Keep).
assert(Jb:Ya b(strlit "j")j)by(unfold Ya;rewrite Keep by discriminate;exact J).
assert(Nb:Ya b(strlit "ns")ns)by(unfold Ya;rewrite Keep by discriminate;exact Ns).
destruct(YcU _ _ _ _ Next)as(v & Inc & U).
rewrite(Ybc _ _ _ _ Jb)in Inc;injection Inc as <-.
assert(Ju:Ya u(strlit "j")(j+n2w 1)%w)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "ns")ns)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Pu:Ya u(strlit "p")(p+n2w 33)%w)by(rewrite U;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pb).
assert(Jstep:w2n(j+n2w 1)%w=w2n j+1)by(apply Yq;pose proof(w2n_lt ns);lia).
assert(Pstep:w2n(p+n2w 33)%w=w2n p+33)by(apply Yq;lia).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t _ ns _(YP _ _ _ _ Body M)Ju Nu Pu
ltac:(rewrite Jstep;lia)ltac:(rewrite Pstep;lia)E)as(Ptr & End & G & Mem).
rewrite Jstep in Ptr,End,Mem;rewrite Pstep in End,Mem.
assert(Sum:33*(w2n ns-w2n j)=33+33*(w2n ns-(w2n j+1)))by lia.
cbn zeta;split;[rewrite Sum,<-word_add_n2w,WORD_ADD_ASSOC;exact Ptr|split;[lia|split]].
- rewrite G,U;exact Gb.
- intros addr Disjoint;rewrite Mem by(destruct Disjoint;[left|right];lia);rewrite U;apply Outside;destruct Disjoint;[left|right];lia.
Qed.

Import Qex Qbqz Qbhq.
End Qbk0.

Module Qayh.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YlTe {F} (s t:state 64 F)result:
evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return result),t) ->
exists n,Ya s(strlit "n")n.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya;destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|];try discriminate E;exists n;reflexivity.
Qed.
Lemma Ybx2 {F} (s t:state 64 F)dst ret:
code s=Yi ->Ya s(strlit "dst")dst ->w2n dst+9<=dimword 64 ->
evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
Ybq1 s t dst ret.
Proof.
intros C D Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "payload_len"))as[v|]in Tail;[|discriminate Tail];cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
destruct(YlTe entry z ret Run)as(n & Nn).
apply(Yc6Q entry z dst n ret C);try assumption;
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc3d e:=YLT(strlit "rlp_encode_list_header")[loc "p";e].
Lemma Yjut {F} (s u t:state 64 F)p e:
mapped s ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(Yc3d e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\Ya t(strlit "p")(p+n2w k)%w /\globals t=globals s /\YdA s t(w2n p)k.
Proof.
intros M P Fit Call Advance;destruct(YapK _ _ _ _ Call)as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s e)as[n|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybx2 entry z p val(proj1 M)D Fit Run)as(k & Bound & -> & G & Mem).
destruct(YaS8 _ _ _ _ _ P Advance)as(Ptr & Gt & Mt).
exists k;split;[exact Bound|split;[exact Ptr|split;[exact(eq_trans Gt G)|intros a H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qayh.

Module QbmM.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QcpS Qbk0 QaP QZ QaY QaC QbN.
Definition Ycks {F} (s t:state 64 F) (p:word 64)cap:=
exists q,Ya t(strlit "p")q /\ w2n p<=w2n q<=cap /\ globals t=globals s /\
(forall a,w2n a+8<=w2n p ->memory t a=memory s a).
Lemma YjmQ {F} (s t:state 64 F)p ns:
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "ns")ns ->w2n p<=heapEnd+40 ->
evaluate(YjmP,s)=(None,t) ->Ycks s t p(heapEnd+40).
Proof.
intros M P Ns Fit E;destruct(YdH _ _ _ _ _ _ E)as(zero & end_ & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))s)in *.
assert(J:Ya entry(strlit "j")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya entry(strlit "ns")ns)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns).
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
destruct(Ya3 _ _ _ _ Tail)as(u & Loop & Inc).
destruct(YiA4 entry u _ ns p M J Nn Pe ltac:(change(0<=w2n ns);lia)ltac:(lia)Loop)
as(Q & Bound & G & Outside).
set(bytes:=33*(w2n ns-w2n(n2w 0:word 64)))in *.
assert(Room:heapEnd+100<dimword 64)by(vm_compute;reflexivity).
destruct(YcU _ _ _ _ Inc)as(v & _ & ->).
exists(p+n2w bytes)%w;split.
- apply YcI;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q].
- rewrite Yq by lia;split;[lia|split;[exact G|intros a Low;apply Outside;left;exact Low]].
Qed.

Import Qayh Qlt Qag.
Definition row_path {F} cmd cap cap':=forall(s t:state 64 F)p ns,
mapped s ->Ya s(strlit "p")p ->Ya s(strlit "ns")ns ->w2n p<=cap ->
evaluate(cmd,s)=(None,t) ->Ycks s t p cap'.
Lemma YgZh {F} key shape e cmd a b:key<>strlit "p" ->key<>strlit "ns" ->
@row_path F cmd a b ->@row_path F(Dec key shape e cmd)a b.
Proof.
intros Kp Kn H s t p ns M P Ns Cap E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
set(entry:=set_var key v s)in *.
assert(Keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name Ne;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(H entry u p ns M ltac:(unfold Ya;rewrite Keep by congruence;exact P)
ltac:(unfold Ya;rewrite Keep by congruence;exact Ns)Cap Run)as(q & Q & Range & G & Mem).
exists q;split;[apply YcI;assumption|auto].
Qed.
Lemma YkVX {F} arg cmd a b:@row_path F cmd a b ->
@row_path F(DecCall(strlit "ih")One(strlit "rlp_list_header_len")[arg]cmd)a b.
Proof.
intros H s t p ns M P Ns Cap E;destruct(Yhj _ _ _ _ _ _ _ E)as
(vs & body & ls & rt & val & z & u & _ & L & Measure & Run & ->).
rewrite(proj1 M)in L.
pose proof(YaAf YaRP Ya9J(strlit "rlp_list_header_len")eq_refl
_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
set(entry:=set_var(strlit "ih")val(set_locals(locals s)z))in *.
assert(Me:mapped entry)by exact(YP _ _ _ _ Measure M).
destruct(H entry u p ns Me ltac:(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P)
ltac:(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns)Cap Run)as(q & Q & Range & G & Mem).
exists q;split;[apply YcI;[discriminate|exact Q]|split;[exact Range|split]].
- exact(eq_trans G(f_equal snd Data)).
- intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data)).
Qed.

Definition Ydqn {F} call cap cap':=forall(s u t:state 64 F)p,mapped s ->
Ya s(strlit "p")p ->w2n p<=cap ->evaluate(call,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->Ycks s t p cap'.
Lemma Ye3y {F} call tail a b c:framed(strlit "ns")call=true ->
@Ydqn F call a b ->@row_path F tail b c ->
@row_path F(Seq call(Seq cursor_advance tail))a c.
Proof.
intros Safe Head Tail s t p ns M P Ns Cap E;destruct(Ya3 _ _ _ _ E)as(u & Call & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & Advance & End).
destruct(Head _ _ _ _ M P Cap Call Advance)as(q & Q & Range & G & Mem).
assert(Nz:Ya z(strlit "ns")ns)by
(unfold Ya;rewrite(Ybl(strlit "ns")cursor_advance eq_refl _ _ _ Advance Logic.I),(Ybl _ _ Safe _ _ _ Call Logic.I);exact Ns).
pose proof(YP _ _ _ _ Advance(YP _ _ _ _ Call M))as Mz.
destruct(Tail _ _ _ _ Mz Q Nz(proj2 Range)End)as(r & R & Bound & G' & Mem').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;rewrite Mem' by lia;apply Mem;exact Low]]].
Qed.
Lemma Ye3u {F} e cap:cap+9<dimword 64 ->@Ydqn F(Yc3d e)cap(cap+9).
Proof.
intros Fit s u t p M P Cap E A;destruct(Yjut _ _ _ _ _ M P ltac:(lia)E A)as(k & B & Q & G & Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.
Lemma YgZe {F} src cap:cap+128<dimword 64 ->@Ydqn F(Yb7o src 20)cap(heapEnd+31).
Proof.
intros Fit s u t p M P Cap E A;destruct(YdvI _ _ _ _ _ 20 M P ltac:(lia)ltac:(lia)E A)as(Q & B & G & Mem & _).
exists(p+n2w 21)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.

Lemma YkVM {F}:@row_path F YhpK(heapEnd+40)(heapEnd+40).
Proof.
apply YgZh;[discriminate|discriminate|apply YkVX].
eapply(Ye3y(Yc3d _)_);[reflexivity|apply Ye3u;vm_compute;reflexivity|].
eapply(Ye3y(Yb7o _ 20)_);[reflexivity|apply YgZe;vm_compute;reflexivity|].
eapply(Ye3y(Yc3d _)_);[reflexivity|apply Ye3u;vm_compute;reflexivity|].
apply YgZh;[discriminate|discriminate|].
exact(@YjmQ F).
Qed.
Import Qbhq QcJ.
Theorem YhtR {F} (s t:state 64 F)p:
mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(YbmZ,s)=(None,t) ->Ycks s t p(heapEnd+40).
Proof.
intros M P Fit E;destruct(YdH _ _ _ _ _ _ E)as(rec & u & _ & R & ->).
destruct(YdH _ _ _ _ _ _ R)as(val & z & A & Body & ->).
destruct(Yhm _ _ _ A)as(ns & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:Ya entry(strlit "ns")ns)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YkVM entry z p ns M Pe Ns Fit Body)as(q & Q & Bound & G & Mem).
exists q;split;[apply YcI;[discriminate|apply YcI;[discriminate|exact Q]]|auto].
Qed.
End QbmM.

Module QcB6.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QcpS Qbk0 QaP QZ QaY QaC QbN.
Import QbmM Qm6 Q0w Q53 Qbhq Qd3 QJ Qaa Qay QaH.
Import QayG QcE Qf2.
Fixpoint closed_break(p:prog 64):bool:=
match p with Dec _ _ _ b|DecCall _ _ _ _ b=>closed_break b
|Seq a b=>closed_break a && closed_break b|While _ _=>true|_=>falls_through p end.
Lemma YfEI {F} p:closed_break p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros H st final E;try solve[exact(Yih _ H _ _ _ E)|exact(YgrK _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_))as[r u]eqn:B;injection E as -> _;exact(IHp H _ _ B).
- apply Bool.andb_true_iff in H as(A & B);destruct(evaluate(p1,st))as[[r|]u]eqn:R;[injection E as -> _;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:B;injection E as -> _;exact(IHp H _ _ B).
Qed.
Definition YcGk:=While(Cmp asm.Lower(loc "i")(loc "n"))YbmZ.
End QcB6.

Module Qbtq.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QcpS Qbk0 QaP QZ QaY QaC QbN.
Import QbmM Qm6 Q0w Q53 Qbhq Qd3 QJ Qaa Qay QaH.
Import QcB6 Qdz QZn.
Lemma YhtS {F} (s t:state 64 F)p:
mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(YcGk,s)=(None,t) ->Ycks s t p(heapEnd+40).
Proof.
remember(clock s)as fuel;revert s Heqfuel t p;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t p M P Fit E;rewrite evaluate_eqn in E;cbn[YcGk evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:Guard;try discriminate E;destruct(negb _)eqn:Go.
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
apply Bool.negb_true_iff in Go;assert(NZ:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(lower_true _ _ _ _ Guard NZ)as(i & n & I & _).
pose proof(Yflq(dec_clock s)i I)as Inc.
destruct(evaluate(YbmZ,dec_clock s))as[[r|]u]eqn:Body;rewrite ?Body in Inc.
{ destruct r;try discriminate E;try contradiction;exfalso;exact(YfEI YbmZ eq_refl _ _ Body). }
destruct(YhtR(dec_clock s)u p M P Fit Body)as(q & Q & Bound & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t q(YP _ _ _ _ Body M)Q(proj2 Bound)E)
as(out & Out & Range & G' & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans G' G)|intros a Low;rewrite Keep by lia;apply Mem;exact Low]]].
Qed.

Import Qayh Qlt Qag Qat QaX Qav Qhj.
Definition YflD:=Yh guestFn_tx_put_access_list.
Theorem YhtH {F} (s t:state 64 F)dst ret:
mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+31 ->
evaluate(YflD,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=heapEnd+40 /\ret=ValWord(n2w bytes) /\
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M D Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & pl & z & end_ & _ & L & Meas & Run & ->).
rewrite(proj1 M)in L.
pose proof(YaAf YaRP Ya9J(strlit "access_list_payload_len")eq_refl
_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Meas)as Data.
lazymatch type of Run with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Ms:mapped start)by exact(YP _ _ _ _ Meas M).
assert(Dstart:Ya start(strlit "dst")dst)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & header & hs & sh & h & mid & fin & A & Lh & Header & Next & ->).
cbn[OPT_MMAP eval]in A;rewrite Dstart in A;destruct(FLOOKUP(locals start)(strlit "pl"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 Ms),Fn in Lh;destruct(_ && _)%bool in Lh;[injection Lh as <- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:heapEnd+100<dimword 64)by(vm_compute;reflexivity).
destruct(Ybx2 entry mid dst h(proj1 Ms)De ltac:(lia)Header)as(width & Small & -> & Gh & Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(p & endp & Add & R & ->).
cbn[eval OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;rewrite Dstart in Add;injection Add as <-.
rewrite(proj1 WORD_ADD_0)in R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(zero & last & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in * end.
assert(P:Ya first(strlit "p")(dst+n2w width)%w)by
(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:Ya first(strlit "dst")dst)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dstart).
assert(Mf:mapped first)by exact(YP _ entry _ _ Header Ms).
assert(Start:w2n(dst+n2w width)%w=w2n dst+width)by(apply Yq;lia).
destruct(Ydl YcGk _ first last ret(YK8(fun _=>false) (fun _=>False)ltac:(intros;discriminate)YcGk eq_refl)Tail)
as(u & Loop & End).
destruct(YhtS first u _ Mf P ltac:(rewrite Start;lia)Loop)as(q & Q & Bound & G & Keep).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite(Ybl(strlit "dst")YcGk eq_refl _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w))by(cbn[eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(Yly _ _ _ _ _ Sub End)as(-> & ->).
rewrite Start in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite <-(word_sub_w2n q dst)by(apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G(eq_trans Gh(f_equal snd Data)))|intros addr Low].
change(memory u addr=memory s addr);rewrite Keep by(rewrite Start;lia).
exact(eq_trans(Hmem addr(or_introl Low))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qbtq.

Module Qbtr.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import Q2I QSK QbmI.
Definition YgJa:=YLT(strlit "rlp_encode_bytes")[loc "p";YGR 192;YGR 200].
Import QSJ QcJ.
Definition Yfoq:=match YhIP with Seq _(Seq _ q)=>q|_=>Skip end.
End Qbtr.

Module Qbts.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QaB QcE QaY.
Definition YbYY {F} cmd cap cap':=forall(s t:state 64 F)p,mapped s ->
Ya s(strlit "p")p ->w2n p<=cap ->evaluate(cmd,s)=(None,t) ->Ycks s t p cap'.
Lemma YjSp {F} guard cmd cap cap':cap<=cap' ->@YbYY F cmd cap cap' ->
@YbYY F(If guard cmd Skip)cap cap'.
Proof.
intros Fits Step s t p M P Fit E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(Step _ _ _ M P Fit E)|].
rewrite evaluate_eqn in E;injection E as <-;exists p;repeat split;try assumption;try lia;auto.
Qed.


Definition Yfll:=YLT(strlit "tx_put_access_list")[loc "p";YGR 208;YGR 216].
Definition Yhtx:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))(Seq Yfll cursor_advance)Skip.
Definition Yfof:=match Yfoq with Seq _ rest=>rest|_=>Skip end.
Lemma Yhtm {F}:@YbYY F(Seq Yfll cursor_advance)(heapEnd+31)(heapEnd+40).
Proof.
intros s t p M P Fit E;destruct(Ya3 _ _ _ _ E)as(u & Call & Advance).
destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(YGR 208))as[r|]in Args;[|discriminate Args];destruct(eval s(YGR 216))as[n|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(YflD,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhtH entry z p val M D Fit Run)as(k & Lo & Hi & -> & G & Mem).
destruct(YaS8 _ _ _ _ k P Advance)as(Q & Gt & Mt).
assert(Room:heapEnd+40<dimword 64)by(vm_compute;reflexivity).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qbts.

Module QbvU.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QcpS Qbk0 QaP QZ QaY QaC QbN.
Import QbmM Qm6 Q0w Q53 Qbhq Qd3 QJ Qaa Qay QaH.
Import QcB6 Qdz QZn.
Import Qbts QcE QaX Qat Qav Qhj.
Definition Yfvs:=Yh guestFn_tx_put_blob_hashes.
Definition YhLa:exp 64:=Op asm.Add[loc "buf";Panop Mul[loc "i";Const(n2w 32)]].
Definition Yi8n:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition blob_row:=Seq(Yb7o YhLa 32)(Seq cursor_advance Yi8n).
Definition YhK8:=While(Cmp asm.Lower(loc "i")(loc "n"))blob_row.
Lemma YhK6 {F} cap:heapEnd+31<=cap ->cap+128<dimword 64 ->@YbYY F blob_row cap cap.
Proof.
intros Lo Fit s t p M P Cap E;destruct(Ya3 _ _ _ _ E)as(u & A & More).
destruct(Ya3 _ _ _ _ More)as(z & Adv & Inc).
destruct(YdvI _ _ _ _ _ 32 M P ltac:(lia)ltac:(lia)A Adv)as(Q & Bound & G & Mem & _).
destruct(YcU _ _ _ _ Inc)as(v & _ & ->).
exists(p+n2w 33)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q|].
rewrite Yq by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]].
Qed.
Lemma YikZ {F} g row cap:falls_through row=true ->@YbYY F row cap cap ->@YbYY F(While g row)cap cap.
Proof.
intros Falls Head s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> t p M P Fit E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yih row Falls _ _ _ Body)as Ord;destruct r;discriminate E || contradiction. }
destruct(Head(dec_clock s)u p M P Fit Body)as(q & Q & Range & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t q(YP _ _ _ _ Body M)Q(proj2 Range)E)
as(out & Out & Bound & Gu & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;rewrite Keep by lia;apply Mem;exact H]]].
Qed.

Import Qayh Qae Qdw.
Definition Ylpo(size:exp 64)rows:prog 64:=
DecCall(strlit "w")One(strlit "rlp_encode_list_header")[loc "dst";size]
(Dec(strlit "p")One(Op asm.Add[loc "dst";loc "w"])
(Dec(strlit "i")One(Const(n2w 0))(Seq rows(panLang.Return(Op asm.Sub[loc "p";loc "dst"]))))).
Definition YhCn {F} (s t:state 64 F) (base p:word 64)cap:=
exists q,Ya t(strlit "p")q /\w2n p<=w2n q<=cap /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Definition YNK {F} rows cap cap':=forall(s t:state 64 F)base top p,mapped s ->
Ya s(strlit "p")p ->w2n base<=w2n p<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->
evaluate(rows,s)=(None,t) ->YhCn s t base p cap'.
Lemma YcHt {F} rows a b:@YbYY F rows a b ->@YNK F rows a b.
Proof.
intros Cmd s t base top p M P Fit Hp Range E;destruct(Cmd s t p M P(proj2 Fit)E)as(q & Q & Pos & G & Keep).
exists q;split;[exact Q|split;[exact Pos|split;[exact G|intros addr Low;apply Keep;lia]]].
Qed.
Theorem YhdT {F} size rows cap cap' (s t:state 64 F) (base top dst:word 64)ret:
framed(strlit "dst")rows=true ->all_returns(fun _=>false)rows=true ->
@YNK F rows cap cap' ->cap<dimword 64 ->
mapped s ->Ya s(strlit "dst")dst ->w2n base<=w2n dst ->w2n dst+9<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->
evaluate(Ylpo size rows,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=cap' /\ret=ValWord(n2w bytes) /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros Fr NoReturn Cursor Room M D Low Fit Hp Limits Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & header & hs & sh & h & mid & fin & A & Lh & Header & Next & ->).
cbn[OPT_MMAP]in A;change(eval s(loc "dst")=Some(ValWord dst))in D;rewrite D in A;destruct(eval s size)as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 M),Fn in Lh;destruct(_ && _)%bool in Lh;[injection Lh as <- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybx2 entry mid dst h(proj1 M)De ltac:(lia)Header)as(width & Small & -> & Gh & Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(p & endp & Add & R & ->).
cbn[loc eval OPT_MMAP set_var set_locals locals]in Add;rewrite !FLOOKUP_UPDATE in Add;change(Ya s(strlit "dst")dst)in D;rewrite D in Add;injection Add as <-.
rewrite(proj1 WORD_ADD_0)in R.
destruct(returned_decl _ _ _ _ _ _ _ R)as(zero & last & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in * end.
assert(P:Ya first(strlit "p")(dst+n2w width)%w)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:Ya first(strlit "dst")dst)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Mf:mapped first)by exact(YP _ entry _ _ Header M).
assert(Pos:w2n(dst+n2w width)%w=w2n dst+width)by(apply Yq;lia).
destruct(Ydl rows _ first last ret(YK8(fun _=>false) (fun _=>False)ltac:(intros;discriminate)rows NoReturn)Tail)as(u & Loop & End).
assert(Hf:FLOOKUP(globals first)(strlit "heap_ptr")=Some(ValWord top))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord top));rewrite Gh;exact Hp).
destruct(Cursor first u base top _ Mf P ltac:(rewrite Pos;lia)Hf Limits Loop)as(q & Q & Bound & G & Keep).
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite(Ybl _ _ Fr _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w))by(cbn[eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(Yly _ _ _ _ _ Sub End)as(-> & ->).
rewrite Pos in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite <-(word_sub_w2n q dst)by(apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G Gh)|intros addr H;change(memory u addr=memory s addr);rewrite Keep by exact H;apply Hmem;left;lia].
Qed.

Definition YeFV {F} func a b:=forall(s t:state 64 F) (base top dst:word 64)ret,mapped s ->
Ya s(strlit "dst")dst ->w2n base<=w2n dst<=a ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n Yy ->
evaluate(func,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=b /\ret=ValWord(n2w bytes) /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Theorem YhKZ {F}:@YeFV F Yfvs(heapEnd+73)(heapEnd+82).
Proof.
intros s t base top dst ret M D B Hp Range E.
eapply(YhdT(Panop Mul[Const(n2w 33);loc "n"])YhK8(heapEnd+82) (heapEnd+82)s t base top dst ret);
[reflexivity|reflexivity|apply YcHt,YikZ;[reflexivity|apply YhK6;vm_compute;discriminate || reflexivity]|
vm_compute;reflexivity|exact M|exact D|lia|lia|exact Hp|exact Range|exact E].
Qed.
End QbvU.

Module QbyC.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QaB QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Lemma Ybnx {F} call tail a b c:
@YNK F(Seq call cursor_advance)a b ->@YNK F tail b c ->
@YNK F(Seq call(Seq cursor_advance tail))a c.
Proof.
intros H T s t base top p M P Pos Hp Range E;destruct(Ya3 _ _ _ _ E)as(u & Call & Rest).
destruct(Ya3 _ _ _ _ Rest)as(z & A & End).
assert(Pair:evaluate(Seq call cursor_advance,s)=(None,z))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact A).
destruct(H s z base top p M P Pos Hp Range Pair)as(q & Q & B & G & Keep).
destruct(T z t base top q(YP _ _ _ _ Pair M)Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(r & R & B' & G' & Keep').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;exact(eq_trans(Keep' addr Low)(Keep addr Low))]]].
Qed.
Lemma YbCc {F} e a:a+56<dimword 64 ->@YNK F(Seq(YaDe e)cursor_advance)a(a+33).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(Ya3 _ _ _ _ E)as(u & Call & Step).
destruct(Yg06 s u t base p top e(proj1 M)P Hp Range(proj1 Pos)ltac:(lia)Call Step)
as(n & Small & Q & G & Keep).
exists(p+n2w n)%w;split;[exact Q|rewrite Yq by lia;split;[lia|auto]].
Qed.
Definition Yjuj f x y:=YLT f[loc "p";x;y].
Lemma Yfqi {F} f x y arg1 arg2 func a b:
FLOOKUP Yi f=Some([(strlit "dst",One);(arg1,One);(arg2,One)],(func,One)) ->
arg1<>strlit "dst" ->arg2<>strlit "dst" -> b<dimword 64 ->@YeFV F func a b ->
@YNK F(Seq(Yjuj f x y)cursor_advance)a b.
Proof.
intros Fn K1 K2 Room Output s t base top p M P Pos Hp Range E;destruct(Ya3 _ _ _ _ E)as(u & Call & Advance).
destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s x)as[v|]in Args;[|discriminate Args];destruct(eval s y)as[w|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;
cbn;repeat match goal with |- context[if ?z then _ else _]=>destruct z;try congruence end;reflexivity. }
destruct(Output entry z base top p val M D Pos Hp Range Run)as(k & Lo & Hi & -> & G & Mem).
destruct(YaS8 _ _ _ _ k P Advance)as(Q & Gt & Mt).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;exact(Mem addr H)]]].
Qed.
Lemma YcfC {F} guard cmd a b:a<=b ->@YNK F cmd a b ->
@YNK F(If guard cmd Skip)a b.
Proof.
intros Fit H s t base top p M P Pos Hp Range E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(H s t base top p M P Pos Hp Range E)|].
rewrite evaluate_eqn in E;injection E as <-;exists p;repeat split;try assumption;try lia;auto.
Qed.
Import Qav QnG.




Definition YhKU:=match Yfof with Seq f _=>f|_=>Skip end.
Definition Yfon:=match Yfof with Seq _ rest=>rest|_=>Skip end.
End QbyC.

Module QbB4.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QaB QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt Qag QaC QbN Qex Qbqz Qat.
Definition YfrQ:=Yh guestFn_tx_put_authorizations.
Definition auth_row:=snd(YasB guestFn_tx_put_authorizations).
Definition YhE7:=While(Cmp asm.Lower(loc "i")(loc "n"))auth_row.

Lemma YcHu {F} e a:a+9<dimword 64 ->@YNK F(YXq e)a(a+9).
Proof.
intros Room;apply YcHt;intros s t p M P Fit E.
destruct(YbmM _ _ _ _(proj1 M)P ltac:(lia)E)as(k & B & Q & G & Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]]].
Qed.
Lemma Yfqh {F} call a b:@Ydqn F call a b ->@YNK F(Seq call cursor_advance)a b.
Proof. intros Pair;apply YcHt;intros s t p M P Fit E;destruct(Ya3 _ _ _ _ E)as(u & A & B);exact(Pair s u t p M P Fit A B). Qed.
Lemma YhCl {F} name sh e cmd a b:name<>strlit "p" ->@YNK F cmd a b ->@YNK F(Dec name sh e cmd)a b.
Proof.
intros K Cmd s t base top p M P Pos Hp Range E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Body & ->).
set(entry:=set_var name v s)in *.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(Cmd entry u base top p M Pe Pos Hp Range Body)as(q & Q & B & G & Keep).
exists q;split;[apply YcI;assumption|auto].
Qed.
Lemma YhCm {F} name sh f es cmd a b:name<>strlit "p" ->reader_env YaRP f=true ->
@YNK F cmd a b ->@YNK F(DecCall name sh f es cmd)a b.
Proof.
intros K Read H s t base top p M P Pos Hp Range E;destruct(Yhj _ _ _ _ _ _ _ E)as
(vs & body & ls & rt & val & z & u & _ & L & Measure & Run & ->).
rewrite(proj1 M)in L;pose proof(YaAf YaRP Ya9J f Read _ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
set(entry:=set_var name val(set_locals(locals s)z))in *.
assert(Pe:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
assert(Gz:globals z=globals s)by exact(f_equal snd Data).
destruct(H entry u base top p(YP _ _ _ _ Measure M)Pe Pos ltac:(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp)Range Run)
as(q & Q & B & G & Mem).
exists q;split;[apply YcI;assumption|split;[exact B|split;[exact(eq_trans G Gz)|intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data))]]].
Qed.
Lemma Yjwk {F} name e cap:name<>strlit "p" ->@YNK F(Assign Local name e)cap cap.
Proof.
intros K s t base top p M P Fit Hp Range E;destruct(YcU _ _ _ _ E)as(v & _ & ->).
exists p;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P|];repeat split;try lia;auto.
Qed.
Lemma YhE5 {F}:@YNK F auth_row(heapEnd+115)(heapEnd+115).
Proof.
apply YhCl;[discriminate|apply YhCm;[discriminate|reflexivity|]].
eapply(Ybnx(Yc3d _)_);[apply Yfqh,Ye3u;vm_compute;reflexivity|].
eapply(Ybnx(YaDe _)_);[apply YbCc;vm_compute;reflexivity|].
eapply(Ybnx(Yb7o _ 20)_);[apply Yfqh,YgZe;vm_compute;reflexivity|].
do 2(eapply(Ybnx(YLT(strlit "rlp_encode_word")_)_);[apply YcHu;vm_compute;reflexivity|]).
do 2(eapply(Ybnx(YaDe _)_);[apply YbCc;vm_compute;reflexivity|]).
apply Yjwk;discriminate.
Qed.

Lemma YhCr {F} g row cap:falls_through row=true ->@YNK F row cap cap ->@YNK F(While g row)cap cap.
Proof.
intros Falls Head s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> t base top p M P Pos Hp Range E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yih row Falls _ _ _ Body)as Ord;destruct r;discriminate E || contradiction. }
destruct(Head(dec_clock s)u base top p M P Pos Hp Range Body)as(q & Q & B & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
destruct(IH(clock u)ltac:(lia)u eq_refl t base top q(YP _ _ _ _ Body M)Q ltac:(lia)
ltac:(rewrite G;exact Hp)Range E)as(out & Out & Bound & Gu & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;exact(eq_trans(Keep addr H)(Mem addr H))]]].
Qed.
Theorem YhE0 {F}:@YeFV F YfrQ(heapEnd+82)(heapEnd+115).
Proof.
intros s t base top dst ret M D Pos Hp Range Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & body & ls & sh & v & z & u & _ & L & Measure & Rest & ->).
rewrite(proj1 M)in L;pose proof(YaAf YaRP Ya9J(strlit "auth_list_payload_len")eq_refl
_ _ _ _ L(set_locals ls(dec_clock s))z _(proj1 M)Measure)as Data.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Gz:globals z=globals s)by exact(f_equal snd Data).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord top))by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp).
destruct(YhdT(loc "total")YhE7(heapEnd+115)(heapEnd+115)entry u base top dst ret
eq_refl eq_refl(YhCr _ auth_row _ eq_refl(@YhE5 F))ltac:(vm_compute;reflexivity)
(YP _ _ _ _ Measure M)De(proj1 Pos)ltac:(lia)He Range Rest)as(k & Small & Bound & R & G & Keep).
exists k;split;[exact Small|split;[exact Bound|split;[exact R|split;[exact(eq_trans G Gz)|intros addr H;exact(eq_trans(Keep addr H)(f_equal(fun mg=>fst mg addr)Data))]]]].
Qed.
Definition YhEZ:=match Yfon with Seq field _=>field|_=>Skip end.
Definition Yfom:=match Yfon with Seq _ tail=>tail|_=>Skip end.
End QbB4.

Module QbFF.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QaB QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt Qag QaC QbN Qex Qbqz Qat.
Import QbB4.
Definition Yg7d:=match Yfom with Seq p _=>p|_=>Skip end.
Definition YfoU:=match Yfom with Seq _ p=>p|_=>Skip end.
Definition Ydmo:=match YfoU with Seq p _=>p|_=>Skip end.
Definition YiKS:=match YfoU with Seq _ p=>p|_=>Skip end.
Lemma Ylb5 {F}:@YNK F Yg7d(heapEnd+115)(heapEnd+214).
Proof.
apply YcfC;[lia|].
do 2(eapply(Ybnx(YaDe _)_);[apply YbCc;vm_compute;reflexivity|]).
apply YbCc;vm_compute;reflexivity.
Qed.
Definition Ydtu:prog 64:=Seq(StoreByte(loc "p")(Const(n2w 128)))
(Seq(StoreByte(increment(strlit "p")(n2w 1))(Const(n2w 128)))(Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))).
Lemma YhYj {F} a:a+2<dimword 64 ->@YNK F Ydtu a(a+2).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(Ya3 _ _ _ _ E)as(u & A & Tail);destruct(Ya3 _ _ _ _ Tail)as(z & B & Adv).
destruct(YDQ(loc "p")_ s u p(w2n p)1 P ltac:(lia)A)as(Lu & Gu & Mu).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Lu;exact P).
pose proof(Ybc u _ _(n2w 1)Pu)as Ad.
assert(One:w2n(p+n2w 1)%w=w2n p+1)by(apply Yq;lia).
destruct(YDQ _ _ u z _(w2n p+1)1 Ad ltac:(rewrite One;lia)B)as(Lz & Gz & Mz).
assert(Pz:Ya z(strlit "p")p)by(unfold Ya;rewrite Lz;exact Pu).
destruct(YcU _ _ _ _ Adv)as(v & V & ->);rewrite(Ybc _ _ _ _ Pz)in V;injection V as <-.
exists(p+n2w 2)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite Yq by lia;split;[lia|split;[exact(eq_trans Gz Gu)|intros addr H;change(memory z addr=memory s addr);rewrite Mz by(left;lia);apply Mu;left;lia]].
Qed.
Lemma YhYn {F}:@YNK F Ydmo(heapEnd+214)(heapEnd+225).
Proof.
apply YcfC;[lia|].
eapply(Ybnx(YLT(strlit "rlp_encode_word")_)_);[apply YcHu|apply YhYj];vm_compute;reflexivity.
Qed.
Import QpN QnG Qav.
Lemma YhYp {F}:@YboH F Ydmo.
Proof.
intros s t v E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(YLT(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance Ydtu))Skip,s)=(Some(panSem.Return v),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;discriminate E. }
destruct(YaB(YLT(strlit "rlp_encode_word")[loc "p";loc "chain_id"])_ _ _ _ eq_refl E)as(u & _ & Tail).
destruct(YaB cursor_advance _ _ _ _ eq_refl Tail)as(z & _ & End).
pose proof(Yapp Ydtu z eq_refl)as Ordinary;rewrite End in Ordinary;exact Ordinary.
Qed.
End QbFF.

Module QbIX.
Import QcfW.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Definition YddC:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t")))Skip.
Lemma YlEu {F} (s t:state 64 F) (base start:word 64):
Ya s(strlit "start")start ->w2n base<w2n start ->
evaluate(YddC,s)=(None,t) ->globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros P Low E;unfold YddC in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;auto. }
destruct(Ya3 _ _ _ _ E)as(u & A & B);destruct(YcU _ _ _ _ A)as(val & Sub & ->).
cbn[eval loc OPT_MMAP]in Sub;rewrite P in Sub;injection Sub as <-.
set(dst:=(start-n2w 1)%w).
assert(Pos:w2n dst=w2n start-1)by(unfold dst;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n start);lia]).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "start")dst)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YDQ(loc "start")_ _ _ dst(w2n dst)1 D ltac:(lia)B)as(_ & G & Mem).
split;[exact G|intros addr H;apply Mem;left;lia].
Qed.
Lemma YlEv {F}:@YboH F YddC.
Proof.
intros s t ret E;unfold YddC in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _);[|rewrite(evaluate_eqn Skip)in E;discriminate E].
lazymatch type of E with evaluate(?cmd,_)=_=>pose proof(Yapp cmd s eq_refl)as X end;rewrite E in X;exact X.
Qed.
Lemma YiKs {F} (s t:state 64 F) (base:word 64)ret:
code s=Yi ->Ya s(strlit "body")(base+n2w 10)%w ->w2n base+20<dimword 64 ->
evaluate(YiKS,s)=(Some(panSem.Return ret),t) ->
(forall p,Ya s(strlit "p")p ->256<=w2n base ->w2n base+10<=w2n p<=heapEnd+225 ->Ycl0 base ret) /\
(globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & u & Sub & Run & ->).
destruct(Yxb _ _ _ _ Sub)as(len & ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s)in *.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & h & z & last & Args & Look & Measure & Next & ->).
cbn[OPT_MMAP eval]in Args;unfold s1 in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
change(code s1)with(code s)in Look;rewrite C in Look.
pose proof(YaAf YaRP Ya9J(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s1))z _ C Measure)as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(L:Ya entry(strlit "payload_len")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycro entry z len h C L Measure)as(width & Small & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(start & final & V & Tail & ->).
unfold s1 in V;cbn[eval loc OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as <-.
set(dst:=(base+n2w 10-n2w width)%w).
assert(B10:w2n(base+n2w 10)%w=w2n base+10)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+10-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st)in * end.
assert(S:Ya at_start(strlit "start")dst)by(unfold at_start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaB(Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"])_ _ _ _ eq_refl Tail)as(a & Call & After).
destruct(YbI _ _ _ _ _ Call Logic.I)as(args & hd & hs & sh & rv & done_ & A & Look & Header & _ & ->).
cbn[OPT_MMAP loc eval]in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len"))as[v|]in A;[injection A as <-|discriminate A].
assert(Ca:code at_start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
assert(Fh:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st)in * end.
assert(D:Ya he(strlit "dst")dst)by(unfold he,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybx2 he done_ dst rv Ca D ltac:(lia)Header)as(k & _ & _ & Gh & Mem).
destruct(Ydl YddC _ _ _ _ YlEv After)as(post & Tag & End).
destruct(YlEu(set_locals(locals at_start)done_)post base dst S ltac:(lia)Tag)as(Gt & Keep).
split.
{ intros p P Floor PosP.
assert(Ps:Ya at_start(strlit "p")p).
{ unfold at_start,s1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P. }
destruct(YlBf(set_locals(locals at_start)done_)post dst p S Ps Tag)as(Ppost & [AtDst|AtPrevious]).
- apply(YfYD post _ base dst p ret AtDst Ppost Floor ltac:(lia)PosP End).
- assert(Previous:w2n(dst-n2w 1)%w=w2n dst-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n dst);lia]).
apply(YfYD post _ base(dst-n2w 1)%w p ret AtPrevious Ppost Floor ltac:(lia)PosP End). }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval post _)as[res|]in End;[|discriminate End];destruct(_ <=? _)in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gt(eq_trans Gh(f_equal snd Data)))|intros addr Low].
change(memory post addr=memory s addr);rewrite Keep by exact Low.
assert(Safe:w2n addr+8<=w2n dst)by lia;exact(eq_trans(Mem addr(or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End QbIX.

Module QaUl.
Import QcfW.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq Qlt QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import QdB QbIX Q2I QMr QcJ.
Definition Ybek {F} cmd cap:=forall(s t:state 64 F) (base top p:word 64)ret,
mapped s ->Ya s(strlit "body")(base+n2w 10)%w ->Ya s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yy ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->w2n base+10<=w2n p ->Ycl0 base ret) /\
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma YgF6 {F} head tail a b:@YboH F head ->(forall(s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body")) ->
@YNK F head a b ->@Ybek F tail b ->@Ybek F(Seq head tail)a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(Ydl _ _ _ _ _ No E)as(u & H & End).
destruct(Head s u base top p M P Pos Hp Range H)as(q & Q & B & G & Mem).
assert(Bu:Ya u(strlit "body")(base+n2w 10)%w)by(unfold Ya;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret(YP _ _ _ _ H M)Bu Q ltac:(lia)ltac:(rewrite G;exact Hp)Range End)as(Value & Gt & K).
split;[intros Lo Start;apply Value;lia|].
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma Ykfe {F} head tail a b:@YboH F head ->framed(strlit "body")head=true ->
@YNK F head a b ->@Ybek F tail b ->@Ybek F(Seq head tail)a.
Proof. intros No Fr;apply YgF6;[exact No|intros s t E;exact(Ybl _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma Yb6P {F} head tail a b:falls_through head=true ->framed(strlit "body")head=true ->
@YNK F head a b ->@Ybek F tail b ->@Ybek F(Seq head tail)a.
Proof. intros Fh;apply Ykfe;intros s t v E;exact(Yih _ Fh _ _ _ E). Qed.
Lemma Ye6t {F} p q r(s:state 64 F):
evaluate(Seq p(Seq q r),s)=evaluate(Seq(Seq p q)r,s).
Proof.
rewrite(evaluate_eqn(Seq p _)),(evaluate_eqn(Seq(Seq p q)r));cbn[evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(Seq p q));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s))as[[v|]u];[reflexivity|rewrite(evaluate_eqn(Seq q r));cbn[evaluate_body];rewrite fix_clock_evaluate;reflexivity].
Qed.
Lemma Yc2p {F} call tail a b:falls_through call=true ->framed(strlit "body")call=true ->
@YNK F(Seq call cursor_advance)a b ->@Ybek F tail b ->@Ybek F(Seq call(Seq cursor_advance tail))a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite Ye6t in E.
eapply(Yb6P(Seq call cursor_advance)tail a b);[cbn[falls_through];rewrite Fall;reflexivity|cbn[framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Lemma YhYo {F} (s t:state 64 F):evaluate(Ydmo,s)=(None,t) ->
FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body").
Proof.
intro E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(YLT(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance Ydtu))Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[v]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;reflexivity. }
destruct(Ya3 _ _ _ _ E)as(a & Call & R);destruct(Ya3 _ _ _ _ R)as(b & Adv & Empty).
destruct(Ya3 _ _ _ _ Empty)as(c & Byte & Last);destruct(Ya3 _ _ _ _ Last)as(d & Byte2 & Inc).
rewrite(Ybl(strlit "body") (Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))eq_refl _ _ _ Inc Logic.I),
(YaEA _ _ _ _ Byte2),(YaEA _ _ _ _ Byte),(Ybl(strlit "body")cursor_advance eq_refl _ _ _ Adv Logic.I).
exact(Ybl(strlit "body") (YLT(strlit "rlp_encode_word")[loc "p";loc "chain_id"])eq_refl _ _ _ Call Logic.I).
Qed.
Lemma YiBc {F}:@Ybek F Yfoq(heapEnd+31).
Proof.
apply(Yb6P Yhtx _ _(heapEnd+40));[reflexivity|reflexivity|apply YcHt,YjSp;[lia|apply Yhtm]|].
apply(Yb6P YhKU _ _(heapEnd+82));[reflexivity|reflexivity| |].
- apply YcfC;[lia|];eapply(Ybnx(YaDe _)_);[apply YbCc;vm_compute;reflexivity|].
apply(Yfqi _ _ _(strlit "buf")(strlit "n")Yfvs);[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply YhKZ].
- apply(Yb6P YhEZ _ _(heapEnd+115));[reflexivity|reflexivity| |].
+ apply YcfC;[lia|];apply(Yfqi _ _ _(strlit "recs")(strlit "n")YfrQ);
[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply YhE0].
+ apply(Yb6P Yg7d _ _(heapEnd+214));[reflexivity|reflexivity|apply Ylb5|].
apply(YgF6 Ydmo _ _(heapEnd+225));[apply YhYp|apply YhYo|apply YhYn|].
intros s t base top p ret M B P Pos Hp Range E.
assert(Fit:w2n base+20<dimword 64)by(assert(w2n Yy+20<dimword 64)by(vm_compute;reflexivity);lia).
destruct(YiKs s t base ret(proj1 M)B Fit E)as[Result Frame].
split;[intros Low Start;apply(Result p P Low);lia|exact Frame].
Qed.
End QaUl.

Module Qa3T.
Import Base.
Import string.
Import words alignment.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ QU Qaw Qjm QvJ QlA QaYy Qwa QaUl.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Yj5A {F} (root:prog 64) (start s v u:state 64 F)a b tail tag:
YaXQ a b=Some tag -> code s=Yi ->Y7 s ->
reached root start(Seq a(Seq b tail))s ->
(forall scratch frame,
eval s(Yabx tag)=Some(ValWord scratch) ->eval s(YajJ tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ YU8 scratch frame) ->
evaluate(a,s)=(None,v) ->evaluate(b,v)=(None,u) ->
reached root start tail u /\Y7 u.
Proof.
intros Match Code Arenas Site Marks First Second.
split.
- eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- apply(Yei9 tag s u Code Arenas Marks).
rewrite <-(Ycvd a b tag Match);rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,First;exact Second.
Qed.

Lemma Yktd {F} root(start s:state 64 F)a b tail tag :
YaXQ a b=Some tag ->reached root start(Seq a(Seq b tail))s ->
reached root start(Y0g(strlit "scratch_release") (Yabx tag))s.
Proof.
intros Match Site.
pose proof(Ycvd a b tag Match)as Eq;unfold Ya8w in Eq;injection Eq as A _.
rewrite <-A;eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qa3T.

Module QdiY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QU Qaw QvJ QlA QjZ Qjm.
Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qcu QbL.

Lemma YgVc {F} f key arg(s t:state 64 F)r:
Yb8J f key ->code s=Yi ->
evaluate(Y0g f arg,s)=(r,t) ->Y5D r ->r=None.
Proof.
intros Decl Code Run Resumes.
unfold Y0g in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[values|]eqn:Args;[|injection Run as <- _;contradiction].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|injection Run as <- _;contradiction].
destruct(clock s=?0)eqn:Clock;[injection Run as <- _;contradiction|].
rewrite fix_clock_evaluate in Run.
rewrite Code in L;destruct(YdY _ _ _ _ _ _ _ _ Decl L)as(mark & _ & W & ->).
destruct(evaluate(Yb8K key,_))as[[result|]u]eqn:Body.
- rewrite(evaluate_eqn(Yb8K key))in Body;cbn[Yb8K evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body eval]in Body.
change(FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "m")=Some(ValWord mark))in W;rewrite W in Body.
destruct(is_valid_value _ _ _ _).
+ rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;destruct(_<=?_)in Body;
injection Body as <- _;cbn[shape_of]in Run;repeat(destruct(negb _)in Run);injection Run as <- _;try contradiction;reflexivity.
+ injection Body as <- _;injection Run as <- _;contradiction.
- injection Run as <- _;contradiction.
Qed.
End QdiY.

Module Qa3U.
Import Base.
Import panLang.
Import panSem panProps.
Import QN Qcu QvJ QaYy QdiY.
Local Opaque evaluate.

Lemma YgUL {F} tag(s t:state 64 F)r:
code s=Yi -> evaluate(Ya8w tag,s)=(r,t) ->Y5D r ->r=None.
Proof.
intros Code Run Resume.
unfold Ya8w in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y0g _ _,s))as[[first|]u]eqn:A.
- injection Run as <- <-;discriminate(YgVc _ _ _ _ _ _ scratch_release_decl Code A Resume).
- exact(YgVc _ _ _ _ _ _ frame_release_decl
(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)Run Resume).
Qed.
End Qa3U.

Module Qa5b.
Import Base.
Import words alignment.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QJ QU Qcu QqC QjC Qaw Qjm QlA QaYy Qwa Qa3T Qa3U QaUl.
Open Scope N_scope.
Local Opaque evaluate.




Lemma Yj5x {F} (s:state 64 F)a b tag lower:
YaXQ a b=Some tag ->code s=Yi ->
(forall scratch frame,eval s(Yabx tag)=Some(ValWord scratch) ->
eval s(YajJ tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ YU8 scratch frame) ->
YVZ Ya2a lower(Seq a b)s.
Proof.
intros Tag Code Words r t Run Resume _ Range.
rewrite(Ycvd _ _ _ Tag)in Run.
pose proof(YgUL _ _ _ _ Code Run Resume)as ->.
exact(Yei9 _ _ _ Code Range Words Run).
Qed.
End Qa5b.

Module Qai.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qp3.
Import QqC Qao Qn3 QaZE Qaw Qdw QbL QqB.
Import QjC QiB Qiq.
Import Qax.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import Qwj Qwa Qa3S QaYy Qa3T Qa5b QvJ QlA Qa3U QaUl Qjm.

Definition YC {F} root(start:state 64 F)lower:=forall p s f args b ls sh,
complete_pairs p=true ->
reached root start p s ->YJ p f args ->QJ.entry_call s f args b ls sh ->
lower<=clock s ->Y7 s ->YcyA f(set_locals ls(dec_clock s)).

Definition YB {F} root(start:state 64 F)lower:=forall tag s scratch frame,
reached root start(Y0g(strlit "scratch_release") (Yabx tag))s ->
lower<=clock s ->
eval s(Yabx tag)=Some(ValWord scratch) ->
eval s(YajJ tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ YU8 scratch frame.

Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YC root start lower.
Lemma YgBm p s q u:complete_pairs p=true ->reached root start p s ->YbYt p s q u ->
YVZ Ya2a lower q u.
Proof.
intros Complete Site(f & args & ls & sh & In & Here & Enter & ->)r t E Ok Low Arena.
pose proof(YN _ _ Code _ _ Site)as C;destruct Enter as(vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold Ycfq in X;rewrite D in X.
pose proof(YbSV _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YgGJ f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YOq _ _ _ _ Site)Base)Arena
(Release p s f args body ls sh Complete Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.

Hypothesis PairWords:YB root start lower.

Theorem YePQ x:
reached root start(fst x)(snd x) ->YpF(fst x) ->complete_pairs(fst x)=true ->
YVZ Ya2a lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal Complete;pose proof(YN _ _ Code _ _ Site)as C.
destruct(classical_dec(pair_prefix p))as[Pair|Unpaired].
- destruct Pair as[a b tag Match|a b tail tag Match].
+ intros r t Run Ok Low Range.
assert(Time:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(At:reached root start(Y0g(strlit "scratch_release")(Yabx tag))s).
{ pose proof(Ycvd _ _ _ Match)as Eq;unfold Ya8w in Eq;injection Eq as A _.
rewrite <-A;eapply reached_child;[exact Site|apply seq_left_run]. }
exact(Yj5x s a b tag lower Match C(fun scratch frame=>PairWords tag s scratch frame At Time)r t Run Ok Low Range).
+ intros r t Run Ok Low Range.
assert(Time:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(Yktd _ _ _ _ _ _ _ Match Site)as At.
rewrite Ye6t in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(Ycvd a b tag Match)as Forms.
destruct(evaluate(Seq a b,s))as[[err|]u]eqn:Both.
* injection Run as <- <-;rewrite Forms in Both;discriminate(YgUL _ _ _ _ C Both Ok).
* rewrite evaluate_eqn in Both;cbn[evaluate_body]in Both;rewrite fix_clock_evaluate in Both.
destruct(evaluate(a,s))as[[err|]v]eqn:A;[discriminate|].
destruct(Yj5A _ _ _ _ _ _ _ _ _ Match C Range Site(fun scratch frame=>PairWords tag s scratch frame At Time)A Both)as[R Arenas].
assert(Decreases:eval_lt(tail,u)(Seq a(Seq b tail),s)).
{ pose proof(YLd _ _ _ _(seq_right_run a(Seq b tail)s v A)).
pose proof(YLd _ _ _ _(seq_right_run b tail v u Both)).
unfold eval_lt in *;cbn[fst snd]in *;lia. }
assert(Safe:YpF tail).
{ intros k In;specialize(Normal k In);cbn[keeps_key]in Normal;apply Bool.andb_true_iff in Normal as[_ N];apply Bool.andb_true_iff in N;tauto. }
cbn[complete_pairs]in Complete;rewrite Match in Complete.
exact(IH(tail,u)Decreases R Safe Complete r t Run Ok Low Arenas).
- apply(YbZW YHv Ya2a Yg0d lower p s C Normal).
intros q u Edge;destruct(YaiG p s q u Edge C Normal)as[Safe|W].
+ exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe
(Yei7 _ _ _ _ C Complete Unpaired Edge)).
+ exact(YgBm _ _ _ _ Complete Site W).
Qed.
End Post.
End Qai.

Module QdiZ.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qp3.
Import QqC Qao Qn3 QaZE Qaw Qdw QbL QqB.
Import QjC QiB Qiq.
Import Qax.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import Qwj Qwa Qa3S QaYy Qa3T Qa5b QvJ QlA Qa3U QaUl Qjm.

Import Qai.

Section Child.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:YC root start lower.
Hypothesis Saved:YB root start lower.

Lemma YdI6 p s q u:
reached root start p s ->YpF p ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->YVZ Ya2a lower q u.
Proof.
intros Site Safe Complete Ordinary Edge.
pose proof(YN _ _ Code _ _ Site)as C.
destruct(YaiG p s q u Edge C Safe)as[Child|Writer].
- exact(YePQ root start lower Code Base Standalone Saved(q,u)
(reached_child _ _ _ _ _ _ Site Edge)Child(Yei7 _ _ _ _ C Complete Ordinary Edge)).
- exact(YgBm root start lower Code Base Standalone _ _ _ _ Complete Site Writer).
Qed.

Lemma YjUw p s q u:
reached root start p s ->YpF p ->complete_pairs p=true ->~pair_prefix p ->
(lower<=clock s ->Y7 s) ->child_run p s q u ->
lower<=clock u ->Y7 u.
Proof.
intros Site Pure Checked Ordinary Range Edge Low.
specialize(Range(N.le_trans _ _ _ Low(YA8 _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YdI6 _ _ _ _ Site Pure Checked Ordinary(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdI6 _ _ _ _ Site Pure Checked Ordinary(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdI6 _ _ _ _ Site Pure Checked Ordinary(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdI6 _ _ _ _ Site Pure Checked Ordinary(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
End Child.
End QdiZ.

Module Qw7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qp3.
Import QqC Qao Qn3 QaZE Qaw Qdw QbL QqB.
Import QjC QiB Qiq.
Import Qax.
Local Opaque Yi guestAst evaluate.
Import alignment.
Import Qwj Qwa Qa3S QaYy Qa3T Qa5b QvJ QlA Qa3U QaUl Qjm.

Import Qai.

Import QdiZ QbG.

Section PairedObserver.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Variable observer:prog 64->bool.
Hypothesis Closed:forallb(YaE observer YlE)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:YC root start lower.
Hypothesis Saved:YB root start lower.
Hypothesis FrameCall:forall tag,observer(Ya4t tag)=false.
Hypothesis FrameSeq:forall tag tail,observer(Seq(Ya4t tag)tail)=false.
Let Good(s:state 64 F):=lower<=clock s ->Y7 s.
Let Outside p:=excludes_site observer YlE p=true.
Inductive arena_path_state:prog 64->state 64 F->Prop:=
|arena_ordinary p s:YpF p ->complete_pairs p=true ->Good s ->arena_path_state p s
|arena_excluded p s:Outside p ->arena_path_state p s
|arena_scratch tag s:Good s ->arena_path_state(YahH tag)s
|arena_frame tag s:arena_path_state(Ya4t tag)s
|arena_between tag tail before s:
reached root start(YahH tag)before ->
evaluate(YahH tag,before)=(None,s) ->
Good before ->YpF tail ->complete_pairs tail=true ->
arena_path_state(Seq(Ya4t tag)tail)s.

Lemma Yfq0 tag(s u:state 64 F)q:
code s=Yi ->
(child_run(YahH tag)s q u \/ child_run(Ya4t tag)s q u) ->
Outside q.
Proof.
intros C[A|B].
- destruct(YgRS _ _ _ _ _ A)as(ls & sh & Enter).
exact(Yeh observer YlE Closed _ _ _ _ _ _ C Enter eq_refl).
- destruct(YgRS _ _ _ _ _ B)as(ls & sh & Enter).
exact(Yeh observer YlE Closed _ _ _ _ _ _ C Enter eq_refl).
Qed.

Lemma YhDm p s q u:
reached root start p s ->arena_path_state p s ->child_run p s q u ->arena_path_state q u.
Proof.
intros At Track Step;pose proof(YN _ _ Code _ _ At)as C.
destruct Track as[p s Safe Complete Range|p s X|tag s Range|tag s|tag tail before s Scratch First Range Safe Complete].
- destruct(classical_dec(pair_prefix p))as[Pair|Ordinary].
+ destruct(Yj5B _ Pair)as(tag & [->|(tail & ->)]).
* destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[-> _]].
-- exact(arena_scratch tag s Range).
-- apply arena_frame.
* destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[-> First]].
-- exact(arena_scratch tag s Range).
-- apply(arena_between tag tail s u).
++ eapply reached_child;[exact At|apply seq_left_run].
++ exact First.
++ exact Range.
++ intros k In;specialize(Safe k In);cbn[keeps_key]in Safe;apply Bool.andb_true_iff in Safe as[_ R];apply Bool.andb_true_iff in R;tauto.
++ cbn[complete_pairs]in Complete;rewrite Yj5t in Complete;exact Complete.
+ destruct(YaiG p s q u Step C Safe)as[Child|Writer].
* refine(arena_ordinary q u Child(Yei7 _ _ _ _ C Complete Ordinary Step)_).
exact(YjUw root start lower Code Base Standalone Saved p s q u At Safe Complete Ordinary Range Step).
* destruct Writer as(f & args & ls & sh & W & _ & Enter & _).
apply arena_excluded;exact(Yeh observer YlE Closed _ _ _ _ _ _ C Enter(YbnA f W)).
- apply arena_excluded;exact(YDk observer YlE Closed _ _ _ _ C Step X).
- apply arena_excluded;apply(Yfq0 tag s u q C);auto.
- apply arena_excluded;apply(Yfq0 tag s u q C);auto.
- destruct(seq_child_cases _ _ _ _ _ Step)as[[-> ->]|[-> Second]].
+ apply arena_frame.
+ apply(arena_ordinary tail u Safe Complete).
intros Low.
assert(Le:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ First);pose proof(evaluate_clock _ _ _ _ Second);lia. }
apply(Yei9 tag before u(YN _ _ Code _ _ Scratch) (Range Le)).
* intros a b A B;exact(Saved tag before a b Scratch Le A B).
* unfold Ya8w;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;unfold YahH in First;rewrite First;exact Second.
Qed.

Theorem Yj5z:
YpF root ->complete_pairs root=true ->Y7 start ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->Y7 s.
Proof.
intros Safe Complete Init p s Path Mark Low.
assert(Track:arena_path_state p s).
{ clear Mark Low;induction Path;[exact(arena_ordinary root start Safe Complete(fun _=>Init))|eapply YhDm;eassumption]. }
destruct Track as[p s _ _ V|p s X|tag s V|tag s|tag tail before s _ _ _ _ _];try exact(V Low).
- pose proof(YaT observer YlE Closed p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
- rewrite FrameCall in Mark;discriminate.
- rewrite FrameSeq in Mark;discriminate.
Qed.
End PairedObserver.
End Qw7.

Module QcL.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Lemma Yhzi:complete_pairs YpC=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YkX {F} observer(s u:state 64 F)p lower:
(forallb(YaE observer YlE)(functions guestAst)=true) ->
(forallb(YaE observer Yjl)(functions guestAst)=true) ->
observer QG.entry_call=false ->
observer(Seq Yf2 YpC)=false ->
excludes_site observer Yjl Yf2=true ->
(forall tag,observer(Ya4t tag)=false) ->
(forall tag tail,observer(Seq(Ya4t tag)tail)=false) ->
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->
YB QG.entry_call s lower ->
observer p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
intros Closed InitClosed Entry Top InitExcluded Frame Slice M Base Standalone Saved Mark Path Low.
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[congruence|].
inversion Edge2;subst.
- pose proof(YaT observer Yjl InitClosed Yf2(set_locals ls(dec_clock s))p u(proj1 M)InitExcluded More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as A;
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
refine(Yj5z YpC a lower observer Closed(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base)_ _ Frame Slice Ykcf Yhzi A p u More Mark Low)end.
+ intros sub v f args b ls0 sh Check Site Here Enter Before Range;eapply(Standalone sub v f args b ls0 sh Check);[|exact Here|exact Enter|exact Before|exact Range].
refine(Yn _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
+ intros tag v scratch frame Site Before Scratch Fm;eapply(Saved tag v scratch frame);[|exact Before|exact Scratch|exact Fm].
refine(Yn _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
Qed.
Import QxK QyF Qzx.
Definition Yf0x(p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "frame_mem_release")|_=>false end.
Definition YdK6 p:=
match p with Seq a _=>negb(Yf0x a) | _=>negb(Yf0x p)end &&
(YcQ9 p || Yhkc p || Yh0W p).
Example consumer_excludes_writers:forallb(YaE YdK6 YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example consumer_excludes_initializers:forallb(YaE YdK6 Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlZ {F}(s u:state 64 F)p lower:
mapped s ->base_addr s=n2w sourceBase ->
YC QG.entry_call s lower ->
YB QG.entry_call s lower ->
YdK6 p=true ->reached QG.entry_call s p u ->lower<=clock u ->Y7 u.
Proof.
apply(YkX YdK6 s u p lower consumer_excludes_writers consumer_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End QcL.

Module Qde.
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
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QeM Qdv Qbt Qat Qrv Qae QlA.
Import alignment.

Definition YaPt(p:prog 64):bool:=match p with
|Seq panLang.Skip(DecCall k One f[panLang.Const n]_)=>
bool_decide(k=strlit "out") && bool_decide(f=strlit "alloc") && bool_decide(n=n2w 96)
|_=>false end.
Example message_entry_excludes_writers:forallb(YaE YaPt YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_entry_excludes_setup:forallb(YaE YaPt Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdGE {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Ybe s ->lower<=clock s ->Y7 s.
Proof.
intros M B U P At Bound.
refine(YkX YaPt start s Ybe lower message_entry_excludes_writers message_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Lemma YYy {F} key shape f args body(s t:state 64 F)value:
evaluate(DecCall key shape f args body,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock s=?0)eqn:Tick;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]u]eqn:Alloc;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(body,_))as[r fin]eqn:Tail;intros Run;injection Run as _ <-.
pose proof(evaluate_clock _ _ _ _ Alloc)as A;pose proof(evaluate_clock _ _ _ _ Tail)as B.
cbn[set_locals set_var clock dec_clock set_clock]in *;lia.
Qed.

Lemma YcX8 {F} (s t:state 64 F)value:
evaluate(Ybe,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
intro Run;rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
eapply YYy;exact Run.
Qed.
End Qde.

Module QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QU QJ Qao QbO QaN Qlb QcI Qdg Qct Qcu Qax QpR QfC Qdv Qbt QbL Qae Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.

Example output_suffix_floor_checks:
YjK[]Y0I=true /\ YhO Y0I=true /\
excludes_site YlV YC7 Y0I=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YkOo {F} (start t:state 64 F)value low:
code start=Yi ->YjF(Ykk low)start ->
evaluate(Y0I,start)=(Some(panSem.Return value),t) ->
YjF(Ykk low)t.
Proof.
intros C Init Run;destruct output_suffix_floor_checks as(Marks & Pure & NoInitCode).
assert(NoInit:forall p s args,reached Y0I start p s ->YJ p(strlit "mem_init")args ->False).
{ intros p s args At Here.
pose proof(YaT _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInitCode At)as Absent.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Saved:Yao0 Y0I start low 0).
{ apply(YaMc _ _ _ C Marks);intros lower Earlier k sh tail u At Bound.
exact(YadY Y0I start lower(Ykk low)C
(Y1P Y0I start low C NoInit lower Earlier)
heap_observer observer_table Init Pure _ _ At eq_refl Bound). }
exact(YaX7 Y0I start 0(Ykk low)C
(Y1P Y0I start low C NoInit 0 Saved)
(Y0I,start) (reached_root _ _)Pure _ _ Run Logic.I(N.le_0_l _)Init).
Qed.

Theorem Ye1z {F}(s t:state 64 F)out:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) ->
w2n out<=scratchStart ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord out)),t) ->
YjF(Ykk(w2n out+96))t.
Proof.
intros C Heap Limit Run.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Alloc & Tail & ->).
rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & Vals & Arg & ->).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;rewrite Vals in Args;injection Args as <-.
destruct(YdK(set_locals ls(dec_clock s))u(n2w 96)val C Arg Alloc)
as(base & At & Fits & Hi & -> & _ & Changed).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Heap in At;injection At as Eq;subst base.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Entry:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Above:YjF(Ykk(w2n out+96))entry).
{ unfold YjF,Ykk,entry;cbn[set_locals set_var globals];rewrite Changed,FLOOKUP_UPDATE.
exists(Yaa out(n2w 96));split;[reflexivity|].
apply Fits in Limit;exact(conj Limit Hi). }
exact(YkOo entry fin(ValWord out) (w2n out+96)Entry Above Tail).
Qed.

Import Qde QlA QbG Qai Qaf QQ.
Import alignment.
End QxU.

Module QCl.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QJ Qaf QU QbB QbG QlA QaYy QG QBB QaP.
Local Opaque evaluate Yi.

Example system_frame_pair_exact:YblI=Ya8w system_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_copy_is_not_pair:Yat8<>YblI.
Proof. vm_compute;discriminate. Qed.
Example system_copy_keeps_out:framed(strlit "out")Yat8=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YktN {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start(YahH system_pair)s ->
exists before,reached QG.entry_call start Yat8 before /\
reached QG.entry_call start Ybab before /\
evaluate(Yat8,before)=(None,s) /\
FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals before)(strlit "out").
Proof.
intros C At;destruct system_pair_ancestry as[Pair Copy].
destruct(Yks _ _ _ _ _ Pair C At eq_refl)as(u & PairAt & Edge).
rewrite system_frame_pair_exact in Edge;unfold Ya8w in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Yks _ _ _ _ _ Copy C PairAt eq_refl)as(v & AtCopy & Move).
rewrite system_copy_pair_shape in Move.
destruct(seq_child_cases _ _ _ _ _ Move)as[[Eq _]|[_ Run]].
- exfalso;apply system_copy_is_not_pair;symmetry;exact Eq.
- exists v;split.
+ rewrite system_copy_pair_shape in AtCopy;eapply reached_child;[exact AtCopy|apply seq_left_run].
+ split;[exact AtCopy|split;[exact Run|exact(Ybl _ _ system_copy_keeps_out _ _ _ Run Logic.I)]].
Qed.
End QCl.

Module QBU.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QJ QQ QnG Qatr QcE Qbc Qdl QBB QaC Qae Qat QZ Qak Qav QaY QaF QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ya8E:=Var Local(strlit "system_ret_n"):exp 64.
Definition Ybj5:=Var Local(strlit "system_ret"):exp 64.
Definition Yb9i off:=Op Add[Var Local(strlit "out");panLang.Const(n2w off)]:exp 64.
Definition YkMY:=panLang.Call(Some(None,None))(strlit "memcpy")
[Ybj5;panLang.Load One(Yb9i 40);Ya8E].
Definition YkM0:=Store(Yb9i 40)Ybj5.
Definition YkMZ:=DecCall(strlit "system_ret")One(strlit "alloc")
[Op Add[Ya8E;panLang.Const(n2w 8)]] (Seq YkMY YkM0).
Example retention_checked:Yat8=
If(Cmp asm.Lower(panLang.Const(n2w 0))Ya8E)YkMZ panLang.Skip.
Proof. vm_compute;reflexivity. Qed.

Lemma YeHk(table:fmap funname(list(varname*shape)*(prog 64*shape)))params body rt f(dst:word 64)(src:panSem.v 64)(len:word 64)ls sh p:
FLOOKUP table f=Some(params,(body,rt)) ->
lookup_code table f[ValWord dst;src;ValWord len]=Some(p,(ls,sh)) ->
p=body /\ls=FUPDATE_LIST FEMPTY(List.combine(List.map fst params)[ValWord dst;src;ValWord len]).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros[= <- <- _];split;reflexivity.
Qed.

Example installed_retention_memcpy:
FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YfF5 {F} dst_exp src_exp len_exp(s t:state 64 F)dst len:
mapped s ->eval s dst_exp=Some(ValWord dst) ->eval s len_exp=Some(ValWord len) ->
w2n dst<=scratchStart ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[dst_exp;src_exp;len_exp],s)=(None,t) ->
YdA s t(w2n dst)(w2n len) /\locals t=locals s.
Proof.
intros M D N Size Run;pose proof(proj1 M)as C.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
cbn[OPT_MMAP]in Args;rewrite D,N in Args;destruct(eval s src_exp)as[src|];[injection Args as <-|discriminate].
rewrite C in Look.
destruct(YeHk _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dst:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(ME:mapped entry)by exact M.
assert(Fit:YUm dst+32<dimword 64).
{ assert(Hi:scratchStart<=heapEnd+31)by(vm_compute;discriminate || reflexivity).
assert(Max:YUm dst<=heapEnd+31)by(unfold YUm;apply N.max_lub;lia).
assert(Cap:heapEnd+63<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(Ybpv entry z dst len val ME Dst Len ltac:(lia)Call)as End.
split;[|reflexivity];change(YdA entry z(w2n dst)(w2n len)).
apply(YVH entry z dst(w2n len)val Dst);[rewrite n2w_w2n;exact Len|lia|lia|exact Call].
Qed.

Import QbL.
Theorem Ylui {F}(s t:state 64 F)out hp:
mapped s ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(Yat8,s)=(None,t) ->
forall off,off=80 \/off=88 ->Yj t out off=Yj s out off.
Proof.
intros M Out Heap Before High Run off Off.
rewrite retention_checked,evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(eval s Ya8E)as[[[len]| | ]|]eqn:Len;try discriminate Run.
cbn[ValWord]in Run;destruct(negb _)eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. }
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Alloc & Rest & ->).
pose proof(proj1 M)as Code.
rewrite Code in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & _ & Arg & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as CZ.
destruct(YdK(set_locals ls(dec_clock s))z bytes val Code Arg Alloc)
as(dst & H & Fits & Bound & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst))in H;rewrite Heap in H;injection H as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st)in * end.
destruct(Ya3 _ _ _ _ Rest)as(mid & Copy & Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(YP _(set_locals ls(dec_clock s))_ _ Alloc);exact M. }
assert(Dst:eval copy_start Ybj5=Some(ValWord hp)).
{ unfold copy_start;cbn[Ybj5 eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start Ya8E=Some(ValWord len)).
{ unfold copy_start;cbn[Ya8E eval lookup_kvar set_var set_locals locals]in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(YfF5 Ybj5 _ Ya8E copy_start mid hp len Mcopy Dst Ln High Copy)
as(Outside & Loc).
assert(OutM:Ya mid(strlit "out")out).
{ unfold Ya;rewrite Loc;unfold copy_start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(Yb9i 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold Yb9i;exact(Ybc mid _ _(n2w 40)OutM). }
assert(Value:eval mid Ybj5=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(YbE _ _ _ _ _ _ OutAt Value Store)as(_ & _ & Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
unfold Yj;change(memory u(out+n2w off)%w=memory s(out+n2w off)%w).
rewrite Other.
- rewrite Outside.
+ unfold copy_start;change(memory z(out+n2w off)%w=memory s(out+n2w off)%w);exact(f_equal(fun m=>m(out+n2w off)%w)Mem).
+ left;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QBU.

Module QcG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbJ Qct QaN Qae Qaa.
Lemma Yo8 {F} observer tail(caller s:state 64 F)p low:
(forallb(YaE observer Qct.writer_family)(functions guestAst)=true) ->
code caller=Yi ->YBT tail=true ->
YjF(Ykk low)caller ->reached tail caller p s ->
observer p=true ->YjF(Ykk low)s.
Proof.
intros Table C Q Init At Observe;unfold YBT in Q.
apply Bool.andb_true_iff in Q as[Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(Ym0 tail caller low C _ observer
Table Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(YaT _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInit Site)as Absent.
destruct sub;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.


Definition YdzW(p:prog 64):bool:=match p with
|DecCall key One f[Const _]_=>bool_decide(f=strlit "alloc") &&
(bool_decide(key=strlit "t") || bool_decide(key=strlit "l") || bool_decide(key=strlit "nd"))
|_=>false end.
Example factory_excludes_heap_primitives:
forallb(YaE YdzW Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QcG.

Module Qao6.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaC QbL Qae QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ybbj {F} key sh args tail(s t:state 64 F)ret:
code s=Yi ->evaluate(DecCall key sh(strlit "alloc")args tail,s)=(Some(panSem.Return ret),t) ->
exists base size(allocated final:state 64 F),
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) /\
(w2n base<=w2n Yy ->w2n base+w2n size<=w2n(Yaa base size)) /\
w2n(Yaa base size)<=w2n Yy /\
memory allocated=memory s /\code allocated=Yi /\
globals allocated=globals s |+ (strlit "heap_ptr",ValWord(Yaa base size)) /\
extra.OPT_MMAP(eval s)args=Some[ValWord size] /\
evaluate(tail,set_var key(ValWord base)(set_locals(locals s)allocated))=(Some(panSem.Return ret),final) /\
t=YcP s final key.
Proof.
intros C Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & r & mid & fin & Args & Look & Alloc & Tail & Exit).
rewrite C in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(size & -> & N & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as B.
destruct(YdK(set_locals ls(dec_clock s))mid size r C N Alloc)as(base & H & Reserve & Limit & -> & Mem & Globals).
exists base,size,mid,fin;repeat split;try assumption;exact(eq_trans B C).
Qed.

Definition YcRr:=match Yh guestFn_lst_new with
|DecCall _ _ _ _(DecCall _ _ _ _ tail)=>tail
|_=>panLang.Skip end.
Definition YdwU:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64.
Example fresh_list_syntax:
Yh guestFn_lst_new=
DecCall(strlit "l")One(strlit "alloc") [panLang.Const(n2w 24)]
(DecCall(strlit "p")One(strlit "alloc") [YdwU]YcRr).
Proof. reflexivity. Qed.
Example fresh_list_fields_checked:init_fields(strlit "l") [strlit "p";strlit "cap"]24 YcRr=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YiSg {F} (s t:state 64 F)hp cap ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->Ya s(strlit "cap")cap ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Cap Run Owned Saved.
rewrite fresh_list_syntax in Run.
destruct(Ybbj _ _ _ _ _ _ _ C Run)
as(header & bytes & init & fin & H & Room & Hi & Mem & Code & G & Arg & Tail & ->).
rewrite Heap in H;injection H as Same;subst header.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as Same;subst bytes.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(body:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)init))in *.
destruct(Ybbj _ _ _ _ body fin ret Code Tail)
as(buffer & len & u & v & Hp & R & Top & M & Cu & Gu & A & Fields & ->).
set(fields:=set_var(strlit "p")(ValWord buffer)(set_locals(locals body)u))in *.
assert(L:Ya fields(strlit "l")hp).
{ unfold fields,body,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(S:YBo[strlit "p";strlit "cap"]fields).
{ intros key[<-|[<-|[]]];unfold fields,body;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
[exists(panSem.Word buffer);reflexivity|exists(panSem.Word cap);exact Cap]. }
assert(Fit:w2n hp+24<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YeAh(strlit "l") [strlit "p";strlit "cap"]24 YcRr
fresh_list_fields_checked fields v hp ret L S Fit Fields)as(_ & _ & Except).
change(holds frame(memory v)).
apply(YaHi frame hp(memory s) (memory v));[|exact Owned|exact Saved].
intros a Below;rewrite(Except a ltac:(left;lia)).
unfold fields;change(memory u a=memory s a);rewrite M;unfold body;change(memory init a=memory s a);now rewrite Mem.
Qed.
End Qao6.

Module QcTs.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaC QbL Qae QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qao6 QbD QaX Qap Qhj Qdr Qav Qne Qee Qbc.
Import Parameters.

Definition Ya4v {F} (header:mlstring)size names p:=
forall(s t:state 64 F)base hp ret frame,
code s=Yi ->Ya s header base ->YBo names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
owned_below frame base ->holds frame(memory s) ->holds frame(memory t).

Lemma YbPk {F} names key(s:state 64 F)w:
YBo names s ->YBo(key::names)(set_var key(ValWord w)s).
Proof.
intros Old k In;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k))as[->|Different].
- exists(panSem.Word w);reflexivity.
- destruct In as[Same|In];[contradiction|exact(Old k In)].
Qed.
Lemma YcoB {F} header key(s:state 64 F)base val:
key<>header ->Ya s header base ->Ya(set_var key val s)header base.
Proof.
intros Diff V;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=header));congruence.
Qed.
Lemma YgV8 {F} key e p(s t:state 64 F)ret:
evaluate(Dec key One e p,s)=(Some(panSem.Return ret),t) ->
exists w u,evaluate(p,set_var key(ValWord w)s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:Shape;[|discriminate];apply bool_decide_spec in Shape.
destruct(Ye4 v(eq_sym Shape))as[w ->].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists w,u;split;[exact B|reflexivity].
Qed.
Lemma YiSF {F} header size names key e p:
key<>header ->@Ya4v F header size(key::names)p ->
@Ya4v F header size names(Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(YgV8 _ _ _ _ _ _ Run)as(w & u & Tail & Mem);rewrite Mem.
apply(Next(set_var key(ValWord w)s)u base hp ret frame C
(YcoB _ _ _ _ _ Diff Pointer) (YbPk _ _ _ _ Scalars)Hp Floor Limit Tail Below Saved).
Qed.
Lemma YiSD {F} header size names key args p:
key<>header ->@Ya4v F header size(key::names)p ->
@Ya4v F header size names(DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(Ybbj _ _ _ _ s t ret C Run)as(fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc)in *;set(entry:=set_var key(ValWord hp)v)in *.
change(holds frame(memory u)).
apply(Next entry u base(Yaa hp bytes)ret frame Ca
(YcoB _ _ _ _ _ Diff Pointer) (YbPk _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(Yaa hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma YiSH {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@Ya4v F header size names p ->
@Ya4v F header size names(Seq(Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(Yc7S _ _ _ Scalar Names)as(v & V).
assert(A:eval s(Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w))by exact(Ybc s header base off Ptr).
destruct(Ydl _ _ _ _ _(YlT(Store(Op Add[Var Local header;Const off])e)eq_refl)Run)
as(u & Store & Tail).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord flatten mem_stores]in Store;unfold mem_store in Store.
destruct(classical_dec _)in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE(base+off)%w v(memory s))s)in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt Yy);lia].
Qed.
Lemma YiSG {F} header size names e:@Ya4v F header size names(panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma YiSE {F} header size names key g(constant:word 64)p:
key<>header ->@Ya4v F header size names p ->
@Ya4v F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try discriminate Run.
destruct(negb _)in Run.
- rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate].
assert(Scalars:YBo names(set_var key(ValWord constant)s)).
{ intros k In;apply(YbPk names key s constant Names k);right;exact In. }
exact(Next(set_var key(ValWord constant)s)t base hp ret frame C
(YcoB _ _ _ _ _ Diff Ptr)Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip)in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.




Lemma YiSa {F} header names bytes tail(s t:state 64 F)hp ret frame:
@Ya4v F header(w2n bytes)names tail ->
code s=Yi ->YBo names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(Ybbj _ _ _ _ s t ret C Run)
as(base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size])in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid)in *;set(entry:=set_var header(ValWord hp)v)in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp(Yaa hp bytes)ret frame Code);try assumption.
- unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(YbPk names header v hp Names k);right;exact In.
- unfold entry,v;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
End QcTs.

Module QcB7.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat QaC QbL Qae QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qao6 QbD QaX Qap Qhj Qdr Qav Qne Qee Qbc.
Import Parameters.

Import QcTs.

Definition YcDk:=match Yh guestFn_htab_new with
|DecCall _ _ _[panLang.Const n]_=>n
|_=>n2w 0 end.
Definition YbZB:=match Yh guestFn_htab_new with
|DecCall _ _ _ _ q=>q
|_=>panLang.Skip end.
Example new_table_entry:
Yh guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[panLang.Const YcDk]YbZB.
Proof. reflexivity. Qed.

Lemma YjMc {F}:
@Ya4v F(strlit "t") (w2n YcDk)[strlit "key_len";strlit "cap"]YbZB.
Proof.
cbv[YbZB Yh guestFn_htab_new body].
repeat first[solve[apply YiSG]|
apply YiSE;[discriminate|]|
apply YiSF;[discriminate|]|
apply YiSD;[discriminate|]|
apply YiSH;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem YiSA {F} (s t:state 64 F)hp key_len cap ret frame:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->Ya s(strlit "key_len")key_len ->Ya s(strlit "cap")cap ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(YiSa(strlit "t") [strlit "key_len";strlit "cap"]YcDk YbZB s t hp ret frame
YjMc C);try assumption.
intros k[<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End QcB7.

Module Qg0.
Import Base.
Import words.
Import panSem.
Import QaL QY QZ.
Open Scope N_scope.

Definition YWM(out scratch frame:word 64):heap_assertion:=
Yayp(Yij(out+n2w 80)%w(Word scratch))
(Yij(out+n2w 88)%w(Word frame)).

Lemma Ye4b {F} (s:state 64 F)out scratch frame:
w2n out+96<=dimword 64 ->
holds(YWM out scratch frame)(memory s) <->
Yj s out 80=Word scratch /\Yj s out 88=Word frame.
Proof.
intro Fit;cbn[YWM Yayp Yij holds cells];split;[tauto|].
intros[Scratch Frame];split;[|exact(conj Scratch Frame)].
intros a L R;rewrite L in R;apply(f_equal w2n)in R;rewrite !Yq in R by lia;lia.
Qed.

Lemma Yc7M out scratch frame frontier:
w2n out+96<=w2n frontier ->owned_below(YWM out scratch frame)frontier.
Proof.
intros Fits a In;cbn[YWM Yayp Yij cells]in In.
destruct In as[->| ->];rewrite Yq by(pose proof(w2n_lt frontier);lia);lia.
Qed.
End Qg0.

Module Qb1M.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YgwM {F} tail(caller s:state 64 F)p low:
code caller=Yi ->YBT tail=true ->
YjF(Ykk low)caller ->reached tail caller p s ->
YdJN p=true ->YjF(Ykk low)s.
Proof.
intros C Q Init At Observe;unfold YBT in Q.
apply Bool.andb_true_iff in Q as[Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(Ym0 tail caller low C _ YdJN
(proj2 output_retention_observer_checked)Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(YaT _ _(proj1(proj2 output_floor_checks))_ _ _ _ C NoInit Site)as Absent.
destruct sub;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Lemma YhfT flag:output_flow flag Ybab=true ->flag=true.
Proof. destruct flag;[reflexivity|vm_compute;discriminate]. Qed.

Theorem YkMH {F} (start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(YahH system_pair)s ->
YC QG.entry_call start(clock s+1) ->
YB QG.entry_call start(clock s+1) ->
exists before out entry returned,
reached QG.entry_call start Ybe entry /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\
clock before<=clock returned /\
reached QG.entry_call start Ybab before /\
reached QG.entry_call start Yat8 before /\
evaluate(Yat8,before)=(None,s) /\
Ya before(strlit "out")out /\Ya s(strlit "out")out /\
(forall off,off=80 \/off=88 ->Yj s out off=Yj before out off).
Proof.
intros M B At Earlier Saved;pose proof(proj1 M)as C.
destruct(YktN start s C At)as(before & CopyAt & ParentAt & Copy & Slots).
destruct(Ygw9 QG.entry_call start C eq_refl eq_refl _ _ ParentAt)as(flag & Check & Trace).
destruct(Trace(YhfT flag Check))as(out & entry & returned & tail & caller & Out & Entry & Return & Time & Code & Global & Conditions & Tail).
pose proof(evaluate_clock _ _ _ _ Copy)as ClockCopy.
pose proof(YcX8 _ _ _ Return)as ClockWrapper.
destruct(YdGE start entry(clock s+1)M B Earlier Saved Entry ltac:(lia))
as(hp & fp & sp & (Heap & _) & _ & High & _).
pose proof(YCf entry returned(ValWord out) (YN _ _ C _ _ Entry)Return)as(base & Same & Hp & _).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:YjF(Ykk(w2n out+96))caller).
{ unfold YjF;rewrite Global.
exact(Ye1z entry returned out(YN _ _ C _ _ Entry)Heap High Return). }
assert(TailCopy:reached tail caller Yat8 before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(YgwM tail caller before Yat8(w2n out+96)Code Conditions Init TailCopy(proj1 output_retention_observer_checked))
as(floor & AtFloor & Lower & Upper).
exists before,out,entry,returned;repeat split;try assumption.
- unfold Ya;rewrite Slots;exact Out.
- exact(Ylui before s out floor(path_mapped _ _ _ _ M CopyAt)Out AtFloor Lower Upper Copy).
Qed.
End Qb1M.

Module QkH.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QN QT QU QJ Qaf Qaa QQ QG Qao QbJ QcG Qai Qao6 QcB7 QaL Qg0.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.

Inductive fresh_constructor:=ListHeader|HashTableHeader|TrieBranch.
Definition Yf1n k:=Yh(match k with
|ListHeader=>guestFn_lst_new
|HashTableHeader=>guestFn_htab_new
|TrieBranch=>guestFn_node_new_branch end).
Definition YiRW {F} k(s:state 64 F):=
match k with
|ListHeader=>exists cap,Ya s(strlit "cap")cap
|HashTableHeader=>exists keylen cap,Ya s(strlit "key_len")keylen /\Ya s(strlit "cap")cap
|TrieBranch=>True end.






Import Qb1M QBB QlA QbG QY.




Import list.
Import QbD Qam.

Definition Yf1p k:=strlit(match k with
|ListHeader=>"lst_new"
|HashTableHeader=>"htab_new"
|TrieBranch=>"node_new_branch" end).

Lemma YeHs(tab:fmap funname(list(varname*shape)*(prog 64*shape)))f key1 key2 expected ret
(args:list(panSem.v 64))body ls sh:
key1<>key2 ->
FLOOKUP tab f=Some([(key1,One);(key2,One)],(expected,ret)) ->
lookup_code tab f args=Some(body,(ls,sh)) ->
body=expected /\exists a b,FLOOKUP ls key1=Some(ValWord a) /\FLOOKUP ls key2=Some(ValWord b).
Proof.
intros Diff D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shape];apply bool_decide_spec in Shape.
destruct args as[|v args];[inversion Shape|].
inversion Shape as[|x y xs ys V Tail];subst.
destruct args as[|u rest];[inversion Tail|].
inversion Tail as[|x y xs ys U End];subst;inversion End;subst.
destruct(Ye4 v(eq_sym V))as[a ->].
destruct(Ye4 u(eq_sym U))as[b ->].
split;[reflexivity|exists a,b;split];cbn[ZIP MAP List.map FUPDATE_LIST].
- change(FLOOKUP((FEMPTY |+ (key1,ValWord a)) |+ (key2,ValWord b))key1=Some(ValWord a)).
rewrite !FLOOKUP_UPDATE;destruct(decide(key2=key1)),(decide(key1=key1));congruence.
- change(FLOOKUP((FEMPTY |+ (key1,ValWord a)) |+ (key2,ValWord b))key2=Some(ValWord b)).
rewrite FLOOKUP_UPDATE;destruct(decide(key2=key2));congruence.
Qed.

Lemma Yf1o {F} k(s:state 64 F)args p ls sh:
code s=Yi ->QJ.entry_call s(Yf1p k)args p ls sh ->
p=Yf1n k /\YiRW k(set_locals ls(dec_clock s)).
Proof.
intros C(values & Eval & Look & Tick);rewrite C in Look;destruct k;cbn[Yf1p Yf1n]in Look|-*.
- assert(D:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct(YeHs Yi(strlit "lst_new") (strlit "esz") (strlit "cap")
(Yh guestFn_lst_new)One values p ls sh ltac:(discriminate)D Look)as[-> (esz & cap & A & B)].
exact(conj eq_refl(ex_intro _ cap B)).
- assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeHs Yi(strlit "htab_new") (strlit "key_len") (strlit "cap")
(Yh guestFn_htab_new)One values p ls sh ltac:(discriminate)D Look)as[-> (len & cap & A & B)].
exact(conj eq_refl(ex_intro _ len(ex_intro _ cap(conj A B)))).
- assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
rewrite <-C in Look.
exact(conj(Yai s(strlit "node_new_branch")values[] (Yh guestFn_node_new_branch)One p ls sh C D Look)Logic.I).
Qed.
End QkH.

Module QfO.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ.

Open Scope N_scope.
Local Opaque evaluate.

Lemma Yerp {F} p(s : state 64 F) :
clock(snd(evaluate(p,s))) <= clock s.
Proof.
destruct(evaluate(p,s))as[r t]eqn:Run. exact(evaluate_clock _ _ _ _ Run).
Qed.

Local Ltac resume_entry H :=
destruct H as(vs & Args & Lookup & Nonzero);
rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.

Local Ltac later_clock :=
lazymatch goal with
| |- clock(snd(evaluate(?p,?s))) <= ?bound =>
etransitivity; [apply(Yerp p s)|cbn[snd clock set_var set_locals set_clock];reflexivity]
end.

 
Lemma YDd {F} p(s : state 64 F)q u :
child_run p s q u -> clock(snd(evaluate(p,s))) <= clock(snd(evaluate(q,u))).
Proof.
intros Edge. destruct Edge;
rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H. rewrite(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s |+ (x,val))s).
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));reflexivity.
- destruct(evaluate(p,s))as[[res|]next].
+ reflexivity.
+ apply(Yerp q next).
- now rewrite H.
- rewrite H. cbn[ValWord]. now destruct(negb _).
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];
[destruct res|];try reflexivity.
+ destruct(negb _); [reflexivity|].
destruct kind as[[[[k name]|]handler]|];try reflexivity.
destruct(is_valid_value _ _ _ _);destruct k;reflexivity.
+ destruct kind as[[dst[[tag[key handler]]|]]|];try reflexivity.
destruct(bool_decide _); [|reflexivity].
destruct(FLOOKUP(eshapes s)_); [|reflexivity].
destruct(_ && _)%bool; [|reflexivity].
later_clock.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];
[destruct res|];try reflexivity.
destruct(_ && _)%bool; [|reflexivity].
destruct(evaluate(q,_))as[rr finish]eqn:Tail.
pose proof(evaluate_clock _ _ _ _ Tail)as Clock.
exact Clock.
- rewrite H. cbn[ValWord]. assert(Nonzero : bool_decide(w = n2w 0) = false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1).
cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next]; [destruct res|];
try reflexivity;apply(Yerp _ next).
- rewrite H. cbn[ValWord]. assert(Nonzero : bool_decide(w = n2w 0) = false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1).
cbn[negb]. rewrite H2. destruct H3 as[->| ->];reflexivity.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1.
rewrite(proj2(bool_decide_spec _)H2),H3. reflexivity.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
destruct(evaluate(q,_));reflexivity.
Qed.

Theorem YwH {F} root(start : state 64 F)p s :
reached root start p s -> clock(snd(evaluate(root,start))) <= clock s.
Proof.
intros Path.
assert(Bound : clock(snd(evaluate(root,start))) <= clock(snd(evaluate(p,s)))).
{ induction Path; [reflexivity|].
eapply N.le_trans; [exact IHPath|exact(YDd _ _ _ _ H)]. }
eapply N.le_trans; [exact Bound|].
destruct(evaluate(p,s))as[r t]eqn:Run. exact(evaluate_clock _ _ _ _ Run).
Qed.
End QfO.

Module Qg7.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation Ygz := (Yh guestFn_alloc).

Lemma Yex0 {F} key sh args tail(s t : state 64 F)r :
code s = Yi ->
evaluate(DecCall key sh(strlit "alloc")args tail,s) = (r,t) ->
(forall a,memory t a = memory s a) \/
exists size ls v mid last,
extra.OPT_MMAP(eval s)args = Some[ValWord size] /\
Ya(set_locals ls(dec_clock s)) (strlit "n")size /\
evaluate(Ygz,set_locals ls(dec_clock s)) = (Some(panSem.Return v),mid) /\
evaluate(tail,set_var key v(set_locals(locals s)mid)) = (r,last) /\
memory t = memory last /\ (forall a,memory mid a = memory s a).
Proof.
intros Code Run. rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args; [|injection Run as <- <-;now left].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup;
[|injection Run as <- <-;now left].
destruct(clock s =? 0); [injection Run as <- <-;now left|].
rewrite fix_clock_evaluate in Run.
rewrite Code in Lookup.
destruct(YdY _ _ _ _ _ _ _ _ Yet Lookup)as(size & -> & Param & ->).
destruct(evaluate(Ygz,_))as[res mid]eqn:Allocated.
assert(Mem : forall a,memory mid a = memory s a).
{ intro a. apply(YeWJ Ygz(set_locals ls(dec_clock s))mid res a).
- exact Code.
- vm_compute;reflexivity.
- reflexivity.
- exact Allocated. }
destruct res as[[]|];try solve[injection Run as <- <-;now left].
destruct(_ && _)%bool in Run; [|injection Run as <- <-;now left].
destruct(evaluate(tail,_))as[rr last]eqn:Tail. injection Run as <- <-.
right. exists size,ls,v,mid,last. repeat split;try assumption.
Qed.

Section RecordPrefix.
Variables(Yalq:mlstring) (width:N).
Definition YaYR {F} p :=
forall(s t : state 64 F)tab r,
mapped s -> Ya s Yalq tab -> w2n tab + width <= dimword 64 ->
evaluate(p,s) = (r,t) -> forall a,w2n a+8 <= w2n tab -> memory t a = memory s a.

Lemma YgOY {F} e : @YaYR F(panLang.Return e).
Proof.
intros s t tab r _ _ _ Run a _.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(eval s e); [destruct(_ <=? _)in Run|];injection Run as _ <-;reflexivity.
Qed.

Lemma YkzI {F} k sh e q :
k <> Yalq -> @YaYR F q -> @YaYR F(Dec k sh e q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]; [|injection Run as _ <-;reflexivity].
destruct(bool_decide _); [|injection Run as _ <-;reflexivity].
destruct(evaluate(q,_))as[rr last]eqn:Body. injection Run as <- <-.
exact(Tail(set_var k v s)last tab rr Map(Yav _ _ _ _ _ Name Ptr)
Fit Body a Below).
Qed.

Lemma YgOX {F} k sh args q :
k <> Yalq -> @YaYR F q ->
@YaYR F(DecCall k sh(strlit "alloc")args q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
destruct(Yex0 k sh args q s t r(proj1 Map)Run)
as[Keep|(size & ls & v & mid & last & _ & _ & Alloc & Execute & Memory & Keep)].
- exact(Keep a).
- rewrite Memory.
set(entry := set_var k v(set_locals(locals s)mid))in *.
assert(EPtr : Ya entry Yalq tab)by(apply Yav; [exact Name|exact Ptr]).
assert(EMap : mapped entry)by
exact(YP _(set_locals ls(dec_clock s))_ _ Alloc Map).
rewrite(Tail entry last tab r EMap EPtr Fit Execute a Below).
exact(Keep a).
Qed.

Lemma YgOZ {F} e off q :
off < width -> @YaYR F q ->
@YaYR F(Seq(Store(increment Yalq(n2w off))e)q).
Proof.
intros Offset Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(Store(increment Yalq(n2w off))e,s))as[rr next]eqn:Write.
destruct rr as[res|].
- injection Run as <- <-. rewrite evaluate_eqn in Write. cbn[evaluate_body]in Write.
rewrite(Ybc _ _ _ _ Ptr)in Write. cbn[ValWord]in Write.
destruct(eval s e); [|injection Write as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in Write; [discriminate Write|].
injection Write as _ <-. reflexivity.
- assert(NextPtr : Ya next Yalq tab)by
(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Write));exact Ptr).
rewrite(Tail next t tab r(YP _ _ _ _ Write Map)NextPtr Fit Run a Below).
eapply(Ysh s next _ _(tab + n2w off)%w(w2n tab)Map
(Ybc _ _ _ _ Ptr)); [rewrite Yq by lia;lia|exact Write|lia].
Qed.

Lemma YkzJ {F} head q :
Ylk no_reads head = true -> QaP.framed Yalq head = true ->
@YaYR F q -> @YaYR F(Seq head q).
Proof.
intros Read Frame Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(head,s))as[rr next]eqn:First.
pose proof(f_equal fst(Yf6 _(@YgZ F)_ Read
_ _ _(proj1 Map)First))as Same.
destruct rr.
- injection Run as <- <-. exact(f_equal(fun m => m a)Same).
- assert(NextPtr : Ya next Yalq tab)by
(unfold Ya;rewrite(QaP.Ybl _ _ Frame _ _ _ First Logic.I);exact Ptr).
rewrite(Tail next t tab r(YP _ _ _ _ First Map)NextPtr Fit Run a Below).
exact(f_equal(fun m => m a)Same).
Qed.

End RecordPrefix.

Definition Ya4P {F}:=@YaYR(strlit "t")88 F.
Lemma Yi1G {F} e : @Ya4P F(panLang.Return e).
Proof. exact(@YgOY(strlit "t")88 F e). Qed.

Lemma Yi1E {F} k sh e q :
k <> strlit "t" -> @Ya4P F q -> @Ya4P F(Dec k sh e q).
Proof. exact(@YkzI(strlit "t")88 F k sh e q). Qed.

Lemma Yi1D {F} k sh args q :
k <> strlit "t" -> @Ya4P F q ->
@Ya4P F(DecCall k sh(strlit "alloc")args q).
Proof. exact(@YgOX(strlit "t")88 F k sh args q). Qed.

Lemma Yi1H {F} e off q :
off < 88 -> @Ya4P F q ->
@Ya4P F(Seq(Store(increment(strlit "t") (n2w off))e)q).
Proof. exact(@YgOZ(strlit "t")88 F e off q). Qed.

Lemma Yi1F {F} head q :
Ylk no_reads head = true -> QaP.framed(strlit "t")head = true ->
@Ya4P F q -> @Ya4P F(Seq head q).
Proof. exact(@YkzJ(strlit "t")88 F head q). Qed.

Lemma YhZR {F} : @Ya4P F constructor_tail.
Proof.
unfold constructor_tail,Yh. cbn[guestFn_htab_new body].
repeat first[apply Yi1G|apply Yi1E; [discriminate|]|
apply Yi1D; [discriminate|]|
lazymatch goal with |- Ya4P(Seq(Store(Op asm.Add[_;Const(n2w ?off)]) ?e) ?q) =>
apply(Yi1H e off q); [vm_compute;reflexivity|]end|
apply Yi1F; [reflexivity|reflexivity|]].
Qed.

Theorem Ybfa {F} (s t : state 64 F)hp r a :
mapped s -> Yo s hp -> w2n hp <= w2n Yy ->
w2n a + 8 <= w2n hp ->
evaluate(Yh guestFn_htab_new,s) = (r,t) ->
memory t a = memory s a.
Proof.
intros Map Heap Limit Below Run.
change(evaluate(DecCall(strlit "t")One(strlit "alloc")
[Const(n2w 88)]constructor_tail,s) = (r,t))in Run.
destruct(Yex0 _ _ _ _ s t r(proj1 Map)Run)
as[Keep|(size & ls & val & mid & last & Args & Param & Alloc & Tail & Memory & Keep)].
- exact(Keep a).
- change(Some[ValWord(n2w 88 : word 64)] = Some[ValWord size])in Args.
injection Args as <-.
destruct(YdK(set_locals ls(dec_clock s))mid(n2w 88)val
(proj1 Map)Param Alloc)as(base & Base & Size & _ & -> & _ & _).
change(Yo s base)in Base. unfold Yo in Heap,Base.
rewrite Heap in Base. injection Base as <-.
specialize(Size Limit).
change(w2n(n2w 88 : word 64))with 88 in Size.
assert(Fit : w2n hp + 88 <= dimword 64)by
(pose proof(w2n_lt(Yaa hp(n2w 88)));lia).
rewrite Memory.
set(entry := set_var(strlit "t") (ValWord hp) (set_locals(locals s)mid))in *.
rewrite(YhZR entry last hp r
(YP _(set_locals ls(dec_clock s))_ _ Alloc Map)
(YaS _ _ _)Fit Tail a Below).
exact(Keep a).
Qed.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.




Import QfO Qcg.
End Qg7.

Module Qlf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbJ Qct QaN Qae Qaa.
Import QcG QT.
Definition YaLs(p:prog 64) :=
match p with Dec key _ _ _ => bool_decide(key=strlit "klen") | _=>false end.
Example setter_floor_checked :
forallb(YaE YaLs Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qlf.

Module QcpT.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qak1 QwH.
Import QkX.
Lemma Yjri {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size :
code s=Yi -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w -> Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) -> Ya s(strlit "stride") (n2w stride) -> Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(Y5R,s)=(None,t) ->
forall a,(w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YXU=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc & O).
intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Theorem Yejf {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & Upper & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside Out Dist CountDist.
transitivity(memory u a).
2:{ exact(Yjri two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy a Outside). }
exact(YcqY u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.

Import Qki.
Theorem Yh8b {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V Layout Run a Before Count.
pose proof Layout as((H & NRoom & ORoom) & Ix & Pos & Low & Space & _).
apply(Yejf s t tab idx size stride keys nodes order pos cap value ret Code T I V Layout Run a);[left;lia| | |exact Count].
- intros(off & Off & Eq). apply(f_equal w2n)in Eq.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite(YqO nodes idx _ cap)in Eq by
(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n Yy)with 2952790016 in ORoom;lia]);lia.
- intros Eq. apply(f_equal w2n)in Eq. rewrite(YMs _ _ cap ORoom Pos)in Eq;lia.
Qed.
End QcpT.

Module QcpU.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX Q2i.
Import QkX.
Import QcpT QwH.
Theorem YfgP {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n a) ->
~YTo nodes next a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell KeyOut NodeOut OrderOut CountOut NextOut.
pose proof(YZS pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
transitivity(memory pre cell);[exact(Yejf pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell KeyOut NodeOut OrderOut CountOut)|].
change(memory z cell=memory entry cell);apply Outside.
exact NextOut.
Qed.
End QcpU.

Module QcfX.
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
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Qd0 QaJB.
Import QaoI.
Lemma Yjm7 {F} (s t:state 64 F)tab heap old cap stride lanes q ret:
stride=8*lanes ->
YJc s tab heap cap stride ->Yj s tab 32=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+(cap+1)*stride<=w2n heap ->
(2*cap+1)*stride<dimword 64 ->(cap+1)*stride+32<dimword 64 ->
evaluate(YacV(strlit "keys")32(Var Local(strlit "stride"))q,s)=(Some(panSem.Return ret),t) ->
exists(w fin:state 64 F)next,YJc w tab next cap stride /\w2n heap+(2*cap+1)*stride<=w2n next /\Yj w tab 32=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i,w2n i<(cap+1)*lanes ->memory w(Ye8 heap i)=memory s(Ye8 old i).
Proof.
intros Str(Code & T & Loc & N & Hp & Below & Limit)Old As Ad Apart Large Small E.
destruct(Ydy4(strlit "keys")_ _ s t heap _ ret Code Hp Limit(Ya4G s _(Var Local(strlit "stride"))_ stride N(proj2 Loc))E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:YwB u cap stride)by(destruct Loc as(I & K);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:Ya u(strlit "keys")heap)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt next);nia).
assert(Source:eval u(YeB 32)=Some(ValWord old))by(eapply Yejw;[exact Tu|unfold Yj;rewrite Mu;exact Old|exact Copy]).
pose proof(YaVN u(Var Local(strlit "stride"))cap stride(proj1 Locu) (proj2 Locu))as Bytes.
assert(BytesEq:(cap+1)*stride=8*((cap+1)*lanes))by nia.
rewrite BytesEq in Bytes,Room,Small,Apart.
pose proof(YeM1 u v(Var Local(strlit "keys"))_ _ old heap((cap+1)*lanes)Cu Dest Source Bytes ltac:(lia)As Ad Apart Room Copy)as Moved.
pose proof(proj1(YxW _ _ _ _ Copy))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v(strlit "keys")heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local(strlit "keys"))_ _(Ybc v _ _(n2w 32)Tv)Dv Put)as(_ & Slot & Other).
assert(Global:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Ew:YJc w tab next cap stride).
{ unfold YJc;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold Ya;rewrite Lw;exact Tv|split;[unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold Ya;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold Yo;rewrite Gw,Global;exact Hu|split;nia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n)in Eq;rewrite YagQ,!Yq in Eq by lia;lia.
Qed.
End QcfX.

Module QcB8.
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
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaoI Qd0.
Import QcfX.
Theorem YiXL {F} (s t:state 64 F)tab heap old cap stride lanes ret:
stride=8*lanes -> aligned 3 heap ->
YJc s tab heap cap stride ->Yj s tab 32=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
YjO cap stride ->YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
forall idx,w2n idx<(cap+1)*lanes ->memory t(Ye8 heap idx)=memory s(Ye8 old idx).
Proof.
intros Str Ah Entry Old Align Low End Fit Large Run;unfold YN9 in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(Yjm7 s t tab heap old cap stride lanes _ ret Str Entry Old Align Ah End(Large stride ltac:(auto)) (Fit stride ltac:(auto))Run)as(w & fin & nodes & Ew & KeyRoom & Ptr & R1 & F1 & Copied).
destruct(Ybxv(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order & x & z & Ex & NodeRoom & _ & AO & KeepN & R2 & F2).
destruct(Ybxv(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop & y & last & Ey & OrderRoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(YcR2 y last tab cap ret Ty Ny R3)as Finish.
intros idx Ix.
assert(Dst:w2n(Ye8 heap idx)=w2n heap+8*w2n idx)by(rewrite YagQ;apply Yq;pose proof(w2n_lt nodes);nia).
assert(Header:forall f:N,f<=80 ->w2n(tab+n2w f)%w=w2n tab+f)by(intros;apply Yq;pose proof(w2n_lt heap);lia).
rewrite <-F1,<-F2,<-F3,Finish,KeepO,KeepN;try solve[exact(Copied idx Ix)|nia|intro Eq;apply(f_equal w2n)in Eq;rewrite Header in Eq by lia;lia].
Qed.

Theorem YiXV {F} (s t:state 64 F)tab heap old cap stride lanes ret:
stride=8*lanes -> aligned 3 heap ->
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
Yj s tab 32=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> forall idx,w2n idx<(cap+1)*lanes ->memory t(Ye8 heap idx)=memory s(Ye8 old idx).
Proof.
intros Str Ah Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YiXL st last tab heap old cap stride lanes ret Str Ah);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QcB8.

Module QcpV.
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
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaoI Qd0.
Import QcfX.
Import Parameters SourceSemantics.
Import QAb QaZF Q2w QcfN QbRI Qjd Qk3 QkU QcB8.
Lemma YgSd {F} (s t:state 64 F)old fresh words:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 fresh ->
sourceBase<=w2n old ->w2n old+8*words<=scratchStart ->
sourceBase<=w2n fresh ->w2n fresh+8*words<=scratchStart ->
(forall i,w2n i<words ->memory t(Ye8 fresh i)=memory s(Ye8 old i)) ->
forall off,off<8*words ->Yg7 t(byte_offset fresh off)=Yg7 s(byte_offset old off).
Proof.
intros Ms Mt End Ao Af Lo Ro Lf Rf Cells off B.
set(i:=off/8);set(j:=off mod 8).
assert(I:i<words)by(unfold i;lia).
assert(J:j<8)by(unfold j;apply N.mod_lt;discriminate).
assert(Off:off=8*i+j)by(apply N.div_mod;discriminate).
assert(Small:scratchStart<dimword 64)by reflexivity.
assert(Lane:forall(p:word 64),aligned 3 p ->sourceBase<=w2n p ->w2n p+8*words<=scratchStart ->
aligned 3(byte_offset p(8*i)) /\ ordinaryDomain(byte_offset p(8*i))).
{ intros p A LoP Room.
assert(Al:aligned 3(byte_offset p(8*i)))by(apply Ycfl;[exact A|lia|lia]).
split;[exact Al|apply Y5E;try rewrite Yzo by lia;lia || assumption]. }
destruct(Lane old Ao Lo Ro)as(A1 & D1);destruct(Lane fresh Af Lf Rf)as(A2 & D2).
assert(Iw:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
specialize(Cells(n2w i)ltac:(rewrite Iw;exact I));rewrite !YagQ,Iw in Cells.
change(memory t(byte_offset fresh(8*i))=memory s(byte_offset old(8*i)))in Cells.
destruct(memory s(byte_offset old(8*i)))as[w]eqn:Src.
rewrite Off,<-!offset_add.
unfold byte_offset at 1 3.
rewrite(Ycfk t _ w j A2 ltac:(rewrite(proj2 Mt);exact D2)Cells J),
(Ycfk s _ w j A1 ltac:(rewrite(proj2 Ms);exact D1)Src J),End;reflexivity.
Qed.
Theorem YiXU {F} (s t:state 64 F)tab heap old cap stride lanes size ret:
stride=8*lanes ->size<=stride ->mapped s ->Ya s(strlit "t")tab ->Yo s heap ->
sourceBase<=w2n old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 heap ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=Word(n2w stride) ->Yj s tab 32=Word old ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->
Yc6 t(slot_address heap i stride)q=Yc6 s(slot_address old i stride)q.
Proof.
intros Str Width Map T Hp Base Header SrcEnd Limit Ao Ah D C Ds S Old Fit Large Run.
assert(Before:w2n tab+88<=w2n heap)by lia.
pose proof(YiXV s t tab heap old cap stride lanes ret Str Ah(proj1 Map)T Hp Before Limit D C Ds S Old Ao Header SrcEnd Fit Large Run)as Cells.
destruct(Yewz s t tab heap cap stride ret(proj1 Map)T Hp Before Limit D C Ds S Fit Large Run)as((nodes & order & (_ & NodeEnd & OrdEnd) & _ & KeyEnd & _) & _).
change(w2n Yy)with scratchStart in *.
assert(Suffix:w2n heap+8*((cap+1)*lanes)<=scratchStart)by nia.
pose proof(YgSd s t old heap((cap+1)*lanes)Map(YP _ _ _ _ Run Map)
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Ao Ah Base ltac:(nia)ltac:(lia)Suffix Cells)as Bytes.
intros i q I Q;set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
unfold Yc6;fold j;unfold slot_address;change(Yg7 t(byte_offset(byte_offset heap(w2n i*stride))j))with(Yg7 t(byte_offset heap(w2n i*stride)+n2w j)%w).
change(byte_offset heap(w2n i*stride)+n2w j)%w with(byte_offset(byte_offset heap(w2n i*stride))j).
change(byte_offset old(w2n i*stride)+n2w j)%w with(byte_offset(byte_offset old(w2n i*stride))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End QcpV.

Module QcfY.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1.
Import alignment.
Lemma YiKr {F} (s t:state 64 F)cap stride tab order ret:
YJc s tab order cap stride ->
evaluate(YacV(strlit "order")48(Const(n2w 8))Yarj,s)=(Some(panSem.Return ret),t) ->
forall stop,Yo t stop ->aligned 3 stop.
Proof.
intros(C & T & L & N & Hp & Room & Lim)Run stop Read.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Body & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Ya4G _ _ _ _ _ N(eq_refl:eval s(Const(n2w 8))=Some(ValWord(n2w 8))))in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YdK entry z _ val C ltac:(reflexivity)Call)as(base & _ & _ & _ & -> & _ & G)end.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(globals_check_sound _ YzT q eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Same end.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord stop))in Read;rewrite Same in Read;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord stop))in Read.
rewrite G,FLOOKUP_UPDATE in Read;injection Read as <-;apply aligned_align.
Qed.
Lemma YkGf {F} (s t:state 64 F)tab heap cap stride ret:
YJc s tab heap cap stride -> YjO cap stride -> YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
(Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24) /\
exists ord stop,Yj t tab 48=Word ord /\Yo t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n Yy /\aligned 3 stop.
Proof.
intros Entry Fit Large E;unfold YN9 in E.
pose proof Entry as(_ & _ & _ & _ & _ & Low & _).
destruct(YcyF(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)
as(nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result & G1).
destruct(YcyF(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)
as(order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2 & G2).
destruct(YcyF(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)
as(stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3 & G3).
assert(Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(YcR4 cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Ybfj,Yj in *;rewrite <-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
assert(Heap:exists ord stop,Yj t tab 48=Word ord /\Yo t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n Yy /\aligned 3 stop).
{ assert(H:Yo z stop)by(unfold Yo;rewrite <-G3,(globals_check_sound _ YzT Yarj eq_refl y last _ Cy Run3);exact Hp).
exists order,stop;split;[rewrite(Last 48 ltac:(auto));exact Ord|split;[unfold Yo;rewrite <-G1,<-G2;exact H|]].
split;[exact OrderRoom|split;[exact Limit|exact(YiKr x z cap stride tab order ret Ex Run2 stop H)]]. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold YlR;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem Yf4h {F} (s t:state 64 F)tab heap cap stride ret:
code s=Yi -> Ya s(strlit "t")tab -> Yo s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w -> Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w -> Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride -> YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (Ybxu t tab heap cap stride /\ Yj t tab 24=Yj s tab 24) /\
exists ord stop,Yj t tab 48=Word ord /\Yo t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n Yy /\aligned 3 stop.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YkGf st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QcfY.

Module Qacg.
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
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import QlN QlD Qvx Qki QHa.
Import QbcW.
Lemma YaNU {F} (s t:state 64 F)tab idx ret:
Ya s(strlit "t")tab ->Yaj s tab 64 idx ->
evaluate(Yan2,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a.
Proof.
intros T[D64 Next]Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Writes & ->).
change(eval s(YeB 64)=Some v)in Read;rewrite(Ydn _ _ _ _ T D64 Next)in Read;injection Read as <-.
set(pre:=set_var(strlit "n")(ValWord idx)s)in *.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Np:Ya pre(strlit "n")idx)by apply YaS.
destruct(YcM _ _ _ _ _ _ Writes)as(z & Put & End).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 64)Tp) (Ybc _ _ _(n2w 1)Np)Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(L & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Np in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
exact Other.
Qed.
Theorem Yf4c {F} (s t:state 64 F)tab heap old cap stride:
code s=Yi ->Ya s(strlit "t")tab ->YZu s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
Yj s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
exists nodes,Yj t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i lane,w2n i<=cap ->lane<4 ->memory t(YbJ nodes i(n2w(8*lane)))=memory s(YbJ old i(n2w(8*lane))).
Proof.
intros C T(Hp & D & Cap & Ds & S)Low Lim Old Al Lo Hi Fit Large E;unfold Yt0 in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as <-.
exact(YiXW entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
End Qacg.

Module Qabf.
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
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaZG Qa0O.
Import QaL.
Definition YFK(off:N) := off=16 \/ off=32 \/ off=40 \/ off=48 \/ off=80.
Theorem YiWS {F}(s t:state 64 F)tab heap cap stride ret:
YJc s tab heap cap stride ->YjO cap stride ->YjW cap stride ->
evaluate(YN9,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold YN9 in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(Ybxv(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry Run)as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(Ybxv(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w fin tab nodes ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew R1)as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(Ybxv(strlit "order")48(panLang.Const(n2w 8))_ cap stride 8 x z tab order ret
ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex R2)as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(YcR2 y last tab cap ret Ty Ny R3)as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try(apply Apart;unfold YFK;tauto);lia.
Qed.
Theorem YiXf {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(oldcap & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YiWS st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJc;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qabf.

Module QbB5.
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
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import QaoI Qd0.
Import QcfX.
Import Parameters SourceSemantics.
Import QAb QaZF Q2w QcfN QbRI Qjd Qk3 QcB8.
Import QaI QcpV QbcW QHy Qmi Qc9 Qja.
Import QcfY QfJ QBA Qds.

Import QagC QlN QkU QaF.
Import Qk9 Qid.
Import Qabf Qacg QkN Qse Qa7.
Lemma YiW3 {F}(s t:state 64 F)tab heap cap stride idx:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->Yaj s tab 64 idx ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
Yaj t tab 64 idx /\(forall cell,w2n cell+8<=w2n heap ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim(Dc & Cap) (Ds & Str) (Dn & Idx)Fit Large E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- split;[change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(Yewx en mid tab heap cap stride 64 ret ltac:(auto)Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body)as Keep.
change(Yj mid tab 64=panSem.Word idx);change(Yj mid tab 64=Yj en tab 64)in Keep;exact(eq_trans Keep Idx).
- exact(YiXf en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem YgrS {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,(YFK off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(Test:eval two Yza=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(YiW3 two u tab heap cap stride next Code T2 Hp Low Lim(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot & Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
exact(eq_trans(YaNU u finish tab next ret Tu Slot End cell Dist)(Frame cell Below(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(YaNU two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.
End QbB5.

Module QcB9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbB5 QaL Qg0 Qabf QT QN Qds Qad Qae QZ Qfi QkN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YfpW {F} (s t:state 64 F)
tab heap cap stride next ret out scratch frame:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->cap<dimword 64 ->
YjO cap stride ->YjW cap stride ->
w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall a,cells(YWM out scratch frame)a -> memory t a=memory s a.
Proof.
intros Code Table Header Heap Fits Limit Cap Small Large Room Apart Run a Owned.
apply(YgrS s t tab heap cap stride next ret Code Table Header Heap Fits
Limit Cap Small Large Run a(Yc7M _ _ _ _ Room a Owned)).
intros off Offset Clash. unfold YFK in Offset.
cbn[YWM Yayp Yij cells]in Owned.
apply(f_equal w2n)in Clash. destruct Owned as[->| ->];
rewrite !Yq in Clash by(pose proof(w2n_lt heap);lia);lia.
Qed.
End QcB9.

Module QcpW.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QbbG.
Import QbB5 Q2i QkX QanN QBA.
Import QcpT QcB9 Qg0 QaL.
Theorem Yf4k {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret out scratch frame :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> Yo s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->
2<=cap -> cap<w2n next<=cap+1 -> YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.


assert(Fit:YjO cap stride /\ YjW cap stride).
{ unfold YjO,YjW;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YaHB entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbHz entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(YaSt entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> & Header).
unfold YaXi in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

intros Fits Apart cell Owned.
pose proof(Yc7M out scratch frame heap Fits cell Owned)as Below.
pose proof(YZS pre tab heap ns ord pos size stride(2*cap)next Lz ltac:(lia))as Lp.
transitivity(memory pre cell).
- apply(Yh8b pre fin tab next size stride heap ns ord pos(2*cap)value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell Below).
intros Eq;apply(f_equal w2n)in Eq;cbn[YWM Yayp Yij cells]in Owned.
destruct Owned as[->| ->];rewrite !Yq in Eq by(pose proof(w2n_lt heap);lia);lia.
- exact(YfpW entry z tab heap cap stride next _ out scratch frame(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Fits Apart Node cell Owned).
Qed.
End QcpW.

Module Qzl.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX Q2i.
Import QkX.
Import QcpT QwH.
Import QcpU QcpW QaL Qg0 Qki.
Definition Yu4(cell base:word 64) (size:N) :=
w2n cell+8<=w2n base \/ w2n base+size<=w2n cell.

Lemma YaPR tab nodes order cap idx a :
YlR tab nodes order cap ->w2n idx<=cap ->Yu4 a nodes((cap+1)*32) ->
~YTo nodes idx a.
Proof.
intros(_ & NR & ORoom)Ix N;unfold Yu4 in N.
intros(off & Field & Eq). apply(f_equal w2n)in Eq.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];
rewrite(YqO nodes idx _ cap)in Eq by
(first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n Yy)with 2952790016 in ORoom;lia]);
rewrite w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite N.mod_small in Eq by lia;destruct N;lia.
Qed.

Theorem YeEI {F} (s t:state 64 F)
tab heap next size stride keys nodes order pos cap value ret out scratch frame :
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->
w2n heap<=w2n Yy ->2<=cap ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->
YdP s tab keys nodes order pos size stride cap ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
(forall a,cells(YWM out scratch frame)a ->
Yu4 a keys((cap+1)*stride) /\Yu4 a nodes((cap+1)*32) /\
Yu4 a order((cap+1)*8)) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,cells(YWM out scratch frame)a ->memory t a=memory s a.
Proof.
intros M T V Head Hp Low Lim Min Max Pos Layout Fits Apart Arrays Run a Owned.
destruct(N.le_gt_cases(w2n next)cap)as[InCap|Grow].
2:{ exact(Yf4k s t tab heap next size stride keys nodes order pos cap
value ret out scratch frame M T V Head Hp Low Lim Min(conj Grow Max)Layout Run Fits Apart a Owned). }
destruct(Arrays a Owned)as[K[N O]];unfold Yu4 in *.
pose proof Layout as((TH & NR & ORoom) & KL & KR & P & W & _).
assert(Header:forall off,off<88 ->a<>(tab+n2w off)%w).
{ intros off Bound Eq;apply(f_equal w2n)in Eq.
cbn[YWM Yayp Yij cells]in Owned.
destruct Owned as[->| ->];rewrite !Yq in Eq by(pose proof(w2n_lt heap);lia);lia. }
apply(YfgP s t tab next size stride keys nodes order pos cap value ret
M T V Head InCap(Pos InCap)Layout Run a).
- destruct K as[K|K];[left;lia|right].
pose proof(N.mul_le_mono_r _ _ stride InCap)as Step. rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YaPR tab nodes order cap next a);[exact(proj1 Layout)|exact InCap|exact N].
- intro Eq. apply(f_equal w2n)in Eq. rewrite(YMs _ _ cap ORoom P)in Eq;destruct O;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qzl.

Module QcfZ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import Qvx Q1D.
Import QHa.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import QBA Qc9.
Import QKv Qbji QkX QanN Q8E QZa Q1g QwH.
Import Qzl.
Lemma Yc5h {F}(s t:state 64 F)tab nodes order cap ni nl n p ret cell:
YlR tab nodes order cap ->cell<>(tab+n2w 56)%w -> Yu4 cell nodes((cap+1)*32) ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yus,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R Header A BI BL BN BP T Read I L N P Run.
destruct(YaOL _ _ _ _ _ _ _ _ _ T Read I L N P Run cell)as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->cell<>YbJ nodes i(n2w off))by(intros i off Ix Off Eq;apply(YaPR tab nodes order cap i cell R Ix A);exists off;auto).
cbn[YOz List.In]in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem YgcE {F} (s t:state 64 F)tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->forall cell,cell<>(tab+n2w 56)%w ->cell<>(tab+n2w 64)%w ->Yu4 cell nodes((cap+1)*32) ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yeal entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call)as(-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof New as((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes))by(exact(Ydn pre tab 40 nodes Tp(proj1 Ns)(proj2 Ns))).
intros cell Root Count Apart;transitivity(memory pre cell).
- eapply(Yc5h pre fin tab nodes order cap ni nl n p ret cell Range Root Apart BI BL BN BP Tp Read(YaS _ _ _));[apply Yav;[discriminate|exact L]|apply Yav;[discriminate|exact N]|apply Yav;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia]).
assert(H:YC0 entry tab ni(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(Ya08 entry z tab nodes ni(n2w cap)d _ Code eq_refl eq_refl H Bound Ns0 Call)as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,YUG by exact(YaPR tab nodes order cap ni cell R BI Apart);destruct(decide _);[exfalso;apply Count;congruence|reflexivity].
Qed.
End QcfZ.

Module QiA.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qbfy QKv QBA QbV5.
Import QbIT QanN QkX.
Import Qzl QcfZ Qg0 QaL QcpW.
Definition Ybh0 out scratch frame keys nodes order stride cap :=
forall a,cells(YWM out scratch frame)a ->
Yu4 a keys((cap+1)*stride) /\Yu4 a nodes((cap+1)*32) /\Yu4 a order((cap+1)*8).
Lemma YdKx out scratch frame tab(heap:word 64) :
w2n tab+88<=w2n heap ->w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall a,cells(YWM out scratch frame)a ->forall off,off<88 ->a<>(tab+n2w off)%w.
Proof.
intros Low Fits Apart a Owned off Bound Eq;apply(f_equal w2n)in Eq;
cbn[YWM Yayp Yij cells]in Owned.
destruct Owned as[->| ->];rewrite !Yq in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem Ylgn {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay & Head)Room Pos BN BP Hp Low Lim Min M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;
pose proof(YdKx _ _ _ _ _ Low Fits Apart cell Owned)as Header;
transitivity(memory pre cell).
- exact(YgcE pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)BN BP(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail cell(Header 56 ltac:(lia)) (Header 64 ltac:(lia)) (proj1(proj2(Arrays cell Owned)))).
- exact(YeEI entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos)Lay Fits Apart Arrays Call cell Owned).
Qed.
End QiA.

Module QcTt.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY.
Import Qa0 Qex.
Import Q7t.
Import QwX QbbG.
Import QbB5 Q2i QkX QanN QBA.
Import QwH QabF QLC QbIT Q27.
Import QcB9 Qzl Qg0 QaL.
Theorem YiXn {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret out scratch frame:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
2<=cap ->cap<w2n idx<=cap+1 ->YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,YlR tab ns ord(2*cap) /\w2n heap<=w2n ns /\Yaj t tab 40 ns) /\
(w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.


assert(Fit:YjO cap stride /\ YjW cap stride).
{ unfold YjO,YjW;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YaHB entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbHz entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(YaSt entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> & Header).
unfold YaXi in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
pose proof Lz as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(YbsV pre fin tab ns idx bit ret Tp(YaS _ _ _)Bp Ns Tail)as(Id & Domains & Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_ & _ & Space & _);lia|split].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ pose proof(YdBr pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia)
(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(_ & _ & Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros Fits Apart cell Owned.
pose proof(Yc7M out scratch frame heap Fits cell Owned)as Below.
transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,YUG;[reflexivity|].
apply(YaPR tab ns ord(2*cap)idx cell Range ltac:(lia)).
left;pose proof Lz as(_ & _ & Space & _);lia.
+ exact(YfpW entry z tab heap cap stride idx _ out scratch frame(proj1 M)
eq_refl Head Hp Low Lim ltac:(lia)Fit Large Fits Apart Node cell Owned).
Qed.



Import Qbji.
End QcTt.

Module QcTu.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qbfy QKv QBA QbV5.
Import QbIT QanN QkX.
Import Qzl QcfZ Qg0 QaL QcpW.
Import QiA QbvL QcTt Qse.
Theorem YiXz {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay & Head)Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YiXs entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call)as(ns & ord & stop & -> & _ & _ & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart cell Owned;
pose proof(YdKx _ _ _ _ _ Low Fits Apart cell Owned)as Header;
pose proof(Yc7M _ _ _ _ Fits cell Owned)as Below;
transitivity(memory pre cell).
- assert(NodeOut:Yu4 cell ns((2*cap+1)*32))by(left;pose proof Layout as(_ & _ & Room & _);lia).
exact(YgcE pre fin tab heap ns ord(pos+n2w 1)%w size stride(2*cap)(next+n2w 1)%w next n p d ret
(conj Layout Next)BI ltac:(lia)ltac:(lia)ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail cell(Header 56 ltac:(lia)) (Header 64 ltac:(lia))NodeOut).
- exact(Yf4k entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call Fits Apart cell Owned).
Qed.
Theorem YjhW {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap ni ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Layout & Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YiXn entry z tab heap keys nodes order pos size stride cap ni d id out scratch frame M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros Fits Apart cell Owned;
pose proof(YdKx _ _ _ _ _ Low Fits Apart cell Owned)as Header;
pose proof(Yc7M _ _ _ _ Fits cell Owned)as Below;
transitivity(memory pre cell).
- assert(NodeOut:Yu4 cell ns((2*cap+1)*32))by(left;lia).
eapply(Yc5h pre fin tab ns ord(2*cap)ni nl n p ret cell Range(Header 56 ltac:(lia))NodeOut ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaS _ _ _));[apply Yav;[discriminate|exact L]|apply Yav;[discriminate|exact N]|apply Yav;[discriminate|exact P]|exact Tail].

- exact(Frame Fits Apart cell Owned).
Qed.
Theorem Yizg {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros(Lay & Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;transitivity(memory pre cell).
- assert(Heap:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Globals;exact Hp).
exact(YjhW pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret out scratch frame
(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YP _ _ _ _ Call M)
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Tail Fits Apart cell Owned).
- exact(YeEI entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos)Lay Fits Apart Arrays Call cell Owned).
Qed.
End QcTu.

Module QcTv.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import QBA Qaii.
Import QcBU QkX.
Import QcTu QiA QaL Qg0.
Theorem Yk4o {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros Fits Apart Arrays cell Owned;change(memory(Yl t)cell=memory(Yl s)cell);rewrite <-Final,<-Fr.
assert(Hpu:Yo u heap)by(change(Yo(Yl u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
destruct(N.lt_trichotomy(w2n next)cap)as[Free|[Edge|Full]].
- exact(Ylgn u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU ltac:(lia) (Pos ltac:(lia))BN BP Hpu Low Lim Min Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(Yizg u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min Edge(Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(YiXz u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min(conj Full Room)BN BP Mu Tu Du Vu I P Tail Fits Apart cell Owned).
Qed.
End QcTv.

Module QcTw.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU Qgn QaL Qbfy QKv Qea.

Open Scope N_scope.
Local Opaque evaluate.

Theorem YfVB {F} (s t : state 64 F)nodes idx value result a :
eval s(YeB 40) = Some(ValWord nodes) -> Ya s(strlit "leaf")idx ->
eval s(Var Local(strlit "value")) = Some(panSem.Val value) ->
a <> YbJ nodes idx(n2w 8) ->
evaluate(YPV,s) = (result,t) -> memory t a = memory s a.
Proof.
intros Nodes Leaf Value Disjoint Run.
change(evaluate(Seq(Store Yajy(Var Local(strlit "value")))
(panLang.Return(Const(n2w 0))),s) = (result,t))in Run.
rewrite evaluate_eqn in Run. cbn[evaluate_body]in Run. rewrite fix_clock_evaluate in Run.
destruct(evaluate(Store Yajy(Var Local(strlit "value")),s))
as[r next]eqn:StoreRun.
assert(Address : eval s Yajy =
Some(ValWord(YbJ nodes idx(n2w 8)))).
{ unfold Yajy. cbn[eval extra.OPT_MMAP].
rewrite Nodes,Leaf. reflexivity. }
assert(Keep : memory next a = memory s a).
{ rewrite evaluate_eqn in StoreRun. cbn[evaluate_body]in StoreRun.
rewrite Address,Value in StoreRun.
cbn[ValWord flatten mem_stores]in StoreRun. unfold mem_store in StoreRun.
destruct(classical_dec _)in StoreRun;injection StoreRun as _ <-; [|reflexivity].
cbn[set_memory memory]. rewrite combin.APPLY_UPDATE_THM.
destruct(decide _);congruence. }
destruct r.
- injection Run as _ <-. exact Keep.
- rewrite evaluate_eqn in Run. cbn[evaluate_body eval]in Run.
destruct(_ <=? _)in Run;injection Run as _ <-;exact Keep.
Qed.
End QcTw.

Module QlQ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QfJ QBA.
Import QcBV QkX QbIT.
Import QcTv QiA Qzl QcTw Qdk QaL Qg0.
Theorem Yh7h {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros Fits Apart Arrays cell Owned;change(memory(Yl t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(YfVB pre fin nodes leaf value(Some(panSem.Return ret))cell).
+ apply(Ydn pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(YaPR tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) (proj1(proj2(Arrays cell Owned))));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros Fits Apart Arrays cell Owned;change(memory(Yl t)cell=memory s cell);rewrite Frame.
exact(Yk4o pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)Side Opp Path New Fits Apart Arrays cell Owned).
Qed.
Theorem YkjK {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret out scratch frame:
YxL s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros((Lay & Head) & root & live & tag & Routed & Before)Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros Fits Apart Arrays cell Owned;change(memory last cell=memory(Yl s)cell);rewrite <-F0.
apply(Yh7h st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Fits.
- exact Apart.
- exact Arrays.
- exact Owned.
Qed.
End QlQ.

Module QlR.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QiA Qzl Qg0 QaL.
Lemma YiMM {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> Yo s heap ->w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory post cell=memory s cell);rewrite Else.
- exact(YeEI entry z tab heap idx size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Bound)Layout Fits Apart Arrays Call cell Owned).
- exact(YdKx _ _ _ _ _ Low Fits Apart cell Owned 56 ltac:(lia)).
Qed.
Theorem YiAP {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> Yo s heap ->w2n tab+88<=w2n heap -> w2n heap<=w2n Yy ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
Ybh0 out scratch frame keys nodes order stride cap ->
forall cell,cells(YWM out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory fin cell=memory s cell);rewrite <-Mem.
assert(Heap:Yo st0 heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
exact(YiMM st0 fin tab heap idx size stride keys nodes order pos cap value ret out scratch frame(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R Heap Low Lim Min Fits Apart Arrays cell Owned).
Qed.
End QlR.

Module Qlh.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA QfJ Qdk QcD Qc9 Qds Qad.
Definition Yk7H {F} (s:state 64 F)out scratch frame(heap:word 64) :=
exists tab keys nodes order pos size stride cap next value,
Ya s(strlit "t")tab /\ FLOOKUP(locals s)(strlit "value")=Some(Val value) /\
w2n tab+88<=w2n heap /\ 2<=cap /\ (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) /\
Ybh0 out scratch frame keys nodes order stride cap /\
((Yd5 s tab /\Ydj s tab(n2w 0)next cap stride /\w2n next<=cap /\
w2n pos<cap /\YdP s tab keys nodes order pos size stride cap) \/
(exists key,Ya s(strlit "key")key /\YkQ size /\
YxL s tab keys nodes order size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))).

Lemma Yg4F {F} (s t:state 64 F)out scratch frame heap ret:
mapped s ->Yo s heap ->w2n out+96<=w2n heap ->w2n heap<=w2n Yy ->
Yk7H s out scratch frame heap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,cells(YWM out scratch frame)a ->memory t a=memory s a.
Proof.
intros M Hp Floor Limit(tab & keys & nodes & order & pos & size & stride & cap & next & value &
T & V & Low & Min & Apart & Arrays & [Empty|Live])Run.
- destruct Empty as(E & Head & Ix & P & Lay).
exact(YiAP s t tab heap next size stride keys nodes order pos cap value ret
out scratch frame M T V E Head Ix P Lay Run Hp Low Limit Min Floor Apart Arrays).
- destruct Live as(key & K & Width & Lay & NZ & Room & Pos).
exact(YkjK s t tab heap keys nodes order pos size stride cap next value key ret
out scratch frame Lay NZ Room Pos Min Hp Low Limit M T V K Width Run Floor Apart Arrays).
Qed.
End Qlh.

Module Qi5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QaU Qo2 Qah Qak Qdu.
Open Scope N_scope.

Definition YjFR(p : prog 64) :=
match p with
| Call _ f _ | DecCall _ _ f _ _ =>
bool_decide(f = strlit "htab_set") || bool_decide(f = strlit "htab_union_into")
| _ => false
end.

Inductive merge_destination :=
| BlockStateField(offset : N)
| OuterStorageTable
| InnerStorageTable
| UnionParameter.

Definition destination_key(route : merge_destination) : mlstring + N :=
match route with
| BlockStateField offset => inr offset
| OuterStorageTable => inl(strlit "bouter")
| InnerStorageTable => inl(strlit "binner")
| UnionParameter => inl(strlit "dst")
end.







Definition YhDu(dst : exp 64) : option(mlstring + N) :=
match dst with
| Var Local name => Some(inl name)
| panLang.Load One(Op asm.Add[head;tail]) =>
match head,tail with
| Var Global name,Const off =>
if bool_decide(name = strlit "bs")then Some(inr(w2n off))else None
| _,_ => None
end
| _ => None
end.




Definition YjE1 :=
let merge := strlit "merge_tx_into_block" in
let union := strlit "htab_union_into" in
let insert := strlit "htab_set" in
map(fun offset => (merge,union,1%nat,BlockStateField offset)) [8;16;24;40;48] ++
[(merge,union,1%nat,InnerStorageTable);
(merge,insert,2%nat,OuterStorageTable);
(union,insert,2%nat,UnionParameter)].

Definition YjDL(caller callee : funname) (dst : exp 64) (args : list(exp 64))
(site : funname * funname * nat * merge_destination) :=
let '(scope,name,arity,route) := site in
bool_decide(caller = scope /\ callee = name /\ List.length args = arity /\
YhDu dst = Some(destination_key route)).

Definition YfOU(caller : funname) (p : prog 64) : option merge_destination :=
match p with
| Call(Some(None,None))callee(dst :: args) =>
option_map snd(find(YjDL caller callee dst args)YjE1)
| _ => None
end.




Definition Yish name p :=
match YfOU name p with Some _ => true | None => false end.

Definition YjE2
(decl : funname * (list(varname * shape) * (prog 64 * shape))) :=
negb(merge_name(fst decl)) ||
forallb(Yish(fst decl)) (Ya23 YjFR decl).







Local Opaque merge_name YfOU YjE2 FLOOKUP FUPDATE_LIST.
End Qi5.

Module Qh3.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qch Qi5.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition YF5(p:prog 64) :=
match p with Dec a One _(Dec b One _(DecCall k One f _(Dec _ One _ _))) =>
bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf")
| _=>false end.
Definition YJk f := bool_decide(f=strlit "htab_set").
Example setter_incoming_checked :
forallb(YqF YF5 YJk)(functions guestAst)=true /\
forallb(YaE(YhI YF5(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.




Import list.
Import QU QbD Qac.
Example setter_decl : FLOOKUP Yi(strlit "htab_set") =
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YYK vals ls rt:
lookup_code Yi(strlit "htab_set") (vals:list(panSem.v 64))=Some(setter,(ls,rt)) ->
exists tab key value,vals=[ValWord tab;ValWord key;ValWord value] /\
FLOOKUP ls(strlit "t")=Some(ValWord tab) /\FLOOKUP ls(strlit "key")=Some(ValWord key) /\
FLOOKUP ls(strlit "value")=Some(ValWord value).
Proof.
unfold lookup_code;rewrite setter_decl;destruct(_ && _)%bool eqn:Good;[|discriminate].
intros E;injection E as <- <-.
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
repeat match goal with H: snd(_,One)=shape_of ?v |- _=>destruct(Ye4 v(eq_sym H))as(? & ->);clear H end.
do 3 eexists;repeat split;reflexivity.
Qed.
End Qh3.

Module Qda.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA QfJ Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Definition YfOV {F} (s:state 64 F)out scratch frame(heap tab:word 64) :=
let mem:=Yl s in
exists keys nodes order pos size stride cap next,
w2n tab+88<=w2n heap /\ 2<=cap /\ (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) /\
Ybh0 out scratch frame keys nodes order stride cap /\
((Yd5 mem tab /\Ydj mem tab(n2w 0)next cap stride /\w2n next<=cap /\
w2n pos<cap /\YdP mem tab keys nodes order pos size stride cap) \/
(YkQ size /\
YxL mem tab keys nodes order size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))).
End Qda.

Module QlS.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.

Import Qlx Qaec Qaii QBA QfJ.
Definition YewD {F}(t:state 64 F)tab heap keys nodes order size stride cap pos next:=
YxL t tab keys nodes order size stride cap pos next \/exists ns ord,
YxL t tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\YSK t tab(2*cap).
Import Qdk.
End QlS.
