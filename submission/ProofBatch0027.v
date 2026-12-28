From Candidate Require Import ProofBatch0023 ProofBatch0022 ProofBatch0011 ProofBatch0006 ProofBatch0009 ProofBatch0000 ProofBatch0016 ProofBatch0019 ProofBatch0005 ProofBatch0007 ProofBatch0003 ProofBatch0004 ProofBatch0026 ProofBatch0014 ProofBatch0012 ProofBatch0017 ProofBatch0018 ProofBatch0020 ProofBatch0021 ProofBatch0010 ProofBatch0015 ProofBatch0008 ProofBatch0001 ProofBatch0013.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module QHl.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun QiV Qa1 Qek QJ QQ QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Lemma Ylk6 {F} (s t:state 64 F)ev j:
code s=Yi -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Ysm(dec_clock s)t(opcode_returned(n2w 0)j) ->Ybh t ev 104=0.
Proof.
intros C Ev(pc & z & rv & _ & _ & Work & Run & End).
set(en:=YaY(Ybj(Ya2(dec_clock s))pc)(w2w(n2w 0:word 8)))in Run,Work.
assert(Op:Ya en(strlit "op")(n2w 0))by reflexivity.
destruct(YfRd en z ev rv j C Op Ev Run Work)as(_ & Zero & _).
pose proof(f_equal(@memory 64 F)End)as M;change(memory t=memory z)in M.
unfold Ybh,Yj;rewrite M,Zero;reflexivity.
Qed.
Lemma Yhba ev i:(i=64 \/i=192) ->Ygxo ev(ev+n2w i)%w.
Proof.
intros D;destruct D as[->| ->];intros j[<-|[<-|[]]]Eq;
lazymatch type of Eq with(ev+n2w ?a)%w=(ev+n2w ?b)%w=>pose proof(proj1(Ydg ev a b ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq);discriminate end.
Qed.
Theorem Ylk9 {F} (s t:state 64 F)ev rec tail k:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n ev+280<=dimword 64 ->
spill_chain s ev rec((ev,rec)::tail) ->YcA4 ev rec tail ->YgO s ev rec=1 ->
Ysm(dec_clock s)t(opcode_returned(n2w 0)k) ->
exists n,Yfv t n /\ n+1=Ygp s((ev,rec)::tail).
Proof.
intros C Ev Cur Room Chain Sep Ready Step;pose proof(Ylk7 s t ev k C Ev Room Step)as Eff.
destruct(Yd8q s t ev rec tail Chain Sep Eff)as(Next & Equal).
destruct(Yha8 s t k ev C Ev Step)as(Glob & Keep).
pose proof(Ylk6 s t ev k C Ev Step)as Halt.
assert(Off:YgO t ev rec=0)by(unfold YgO;rewrite Halt;destruct(_=?_);reflexivity).
exists(Ygp t((ev,rec)::tail));split.
- exists ev,rec,((ev,rec)::tail);rewrite Glob;auto.
- change(YG7 t(ev,rec)+Ygp t tail+1=YG7 s(ev,rec)+Ygp s tail).
rewrite Equal;unfold YG7;cbn[fst snd];rewrite Ready,Off;unfold Ybh,Yj.
rewrite(Keep _(Yhba ev 64(or_introl eq_refl))),(Keep _(Yhba ev 192(or_intror eq_refl)));lia.
Qed.
End QHl.

Module QkS.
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
Definition Y6H {F} root(start:state 64 F):=
forall s t n,reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->
Yfv s n ->evaluate(YU,dec_clock s)=(None,t) ->Yoc t ->
exists m,Yfv t m /\ m<n.
Definition Yg9a {F} root(start s:state 64 F)j:=
reached root start Ycc s /\ mapped s /\ ((~Yoc s /\ j=0) \/ Yfv s j).


Import Qdx Qu6 QA7 Qrp.
End QkS.

Module QgS.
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
Import Qbh Qyf Qak QT.
Definition spendable {F} (s:state 64 F)ev:=Ybh s ev 64+Ybh s ev 192.
Lemma YaE0(a b:word 64):w2n(a+b)%w<=w2n a+w2n b.
Proof. unfold word_add;rewrite w2n_n2w;apply N.mod_le;discriminate. Qed.
Lemma YkBl {F} (s t:state 64 F)ev reg spill ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord reg) ->
eval s(Ya7(strlit "ev")192)=Some(ValWord spill) ->
evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=w2n reg+w2n spill.
Proof.
intros Ev G S E;destruct(YdQK s t ev reg spill ret Ev G S E)as(Sum & Zero & _).
unfold spendable,Ybh,Yj;rewrite Sum,Zero;change(w2n(reg+spill)%w+0<=w2n reg+w2n spill).
rewrite N.add_0_r;apply YaE0.
Qed.
End QgS.

Module QHd.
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

Import Qap Qr7 QcZ QY Qhz QZ Qdr.
Import Qyf QgS.
Lemma Yf5i {F} (s t:state 64 F)ev spent left err ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "err")err ->
eval s(Ya7(strlit "ev")184)=Some(ValWord spent) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord left) ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
Yj t ev 192=Yj s ev 192.
Proof.
intros Ev Err Spent Left Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Burn & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Clear & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Flag & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
pose proof(Ydy s _ ev 184 Ev)as A.
destruct(YbE _ _ _ _ _ _ A(Yapq s _ _ _ _ Spent Left)Burn)as(_ & Charged & OtherBurn).
destruct(Ybi _ _ _ _ Burn)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_ & Zero & Other).
destruct(Ybi _ _ _ _ Clear)as(Lv & Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 160 Evv)Er Flag)as(_ & Error & Rest).
destruct(Ybi _ _ _ _ Flag)as(_ & Gz).
change(memory z(ev+n2w 192)%w=memory s(ev+n2w 192)%w);rewrite Rest,Other,OtherBurn by frame_offsets;reflexivity.
Qed.
Lemma YdU3 {F} (s t:state 64 F)ev addr value ptr w:
eval s addr=Some(ValWord ptr) ->eval s value=Some(ValWord w) ->(ev+n2w 192)%w<>ptr ->
evaluate(Store addr value,s)=(None,t) ->Yj t ev 192=Yj s ev 192.
Proof. intros A V D E;exact(proj2(proj2(YbE _ _ _ _ _ _ A V E))_ D). Qed.
Lemma YfRP {F} (s t:state 64 F)ev rec ret:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->(ev+n2w 192)%w<>(rec+n2w 32)%w ->
evaluate(Ycmj,s)=(Some(panSem.Return ret),t) ->Yj t ev 192=Yj s ev 192.
Proof.
intros C D E;destruct(YcM _ _ _ _ _ _ E)as(u & W & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as _ <-|discriminate].
exact(YdU3 s u ev _(panLang.Const(n2w 1))_(n2w 1) (Ydy s _ rec 32 C)eq_refl D W).
Qed.
Theorem Yf5r {F} (s t:state 64 F)ev rec empty err left spill spent ret :
code s=Yi -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
Ya s(strlit "err")err -> eval s(Yf3 64)=Some(ValWord left) ->
eval s(Yf3 192)=Some(ValWord spill) -> Yj s ev 184=panSem.Word spent ->
memaddrs s(ev+n2w 64)%w -> memaddrs s(ev+n2w 184)%w ->
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
Yj t ev 192=panSem.Word(n2w 0).
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YdQK(set_locals(FEMPTY |++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit & Clear & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yj v ev 184=Yj s ev 184)in Same.
assert(Reg:Ybeu v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/ i=184 \/ i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qap.YlT write eq_refl _ _ _ Store). }
destruct(Ybkv v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(Ydy _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots & Gz).
rewrite(YfRP z t ev rec ret ltac:(rewrite Gz,G;exact Rec) (Apart 192 ltac:(auto))Body).
rewrite(YdU3 v z ev _(Var Local(strlit "err"))_ err(Ydy _ _ _ 160 Eu)Uerr ltac:(frame_offsets)Store);exact Clear.
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch Ycmj,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite YcxY in Run.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as <-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Ydyb entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero & Charged & _ & Gz).
+ apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+ apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite YcxY in Clean.
destruct(YcM _ _ _ _ _ _ Clean)as(x & Put & Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Ybkv w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(Ydy _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx & Gx).
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put2 & End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Ybkv x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (Ydy _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy & Gy).
rewrite(YfRP y t ev rec ret ltac:(rewrite Gy,Gx,Gz,G;exact Rec) (Apart 192 ltac:(auto))End).
rewrite(YdU3 x y ev _(panLang.Const(n2w 0))_(n2w 0) (Ydy _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)Put2).
rewrite(YdU3 w x ev _(Var Global(strlit "evm_empty"))_ empty(Ydy _ _ _ 120 Ew)Em ltac:(frame_offsets)Put).
change(Yj z ev 192=panSem.Word(n2w 0)).
rewrite(Yf5i entry z ev spent(left+spill)%w err rv' Eu eq_refl).
* exact Clear.
* apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
* apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
* exact Halt.
Qed.

Theorem Ycoq {F} (s t:state 64 F)ev rec empty err left spill spent ret :
code s=Yi -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
Ya s(strlit "err")err -> eval s(Yf3 64)=Some(ValWord left) ->
eval s(Yf3 192)=Some(ValWord spill) -> Yj s ev 184=panSem.Word spent ->
memaddrs s(ev+n2w 64)%w -> memaddrs s(ev+n2w 184)%w ->
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=w2n left+w2n spill.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run.
pose proof(Yf0d s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run)as Result.
pose proof(Yf5r s t ev rec empty err left spill spent ret C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 Run)as Clear.
unfold Yduk in Result;destruct(bool_decide _)in Result;destruct Result as[Reg _];
unfold spendable,Qbh.Ybh;rewrite Reg,Clear.
- change(w2n(left+spill)%w+0<=w2n left+w2n spill);rewrite N.add_0_r;apply YaE0.
- change(0<=w2n left+w2n spill);lia.
Qed.
End QHd.

Module QafL.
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


Import QY QcZ Q4S Qac QaC QdQ.
Local Opaque Yi.


Definition YljX := match Yh guestFn_charge_state_gas with
| Dec _ _ _(Dec _ _ _ q)=>q | _=>panLang.Skip end.
Definition YlgC := match YljX with
| Seq _(DecCall _ _ _ _(Seq(If _(Dec _ _ _ q)_)_))=>q | _=>panLang.Skip end.
Definition YbQM {F} (s:state 64 F)ev reg bank debt :=
Yj s ev 64=panSem.Word reg /\ Yj s ev 72=panSem.Word bank /\ Yj s ev 192=panSem.Word debt.

Lemma Ylkl {F} (s t:state 64 F)ev gl rem debt ret :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Ya s(strlit "gl")gl -> Ya s(strlit "rem")rem ->
eval s(Yf3 192)=Some(ValWord debt) ->
evaluate(YlgC,s)=(Some(panSem.Return ret),t) ->
YbQM t ev(gl-rem)%w(n2w 0) (debt+rem)%w.
Proof.
intros G Gas Rem D Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Reset & More).
destruct(YcM _ _ _ _ _ _ More)as(v & Pay & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(z & Owe & End).
pose proof(Ydy s _ ev 72 G)as P.
assert(Z:eval s(Const(n2w 0))=Some(ValWord(n2w 0)))by reflexivity.
destruct(YbE _ _ _ _ _ _ P Z Reset)as(_ & Zero & _).
destruct(Ybi _ _ _ _ Reset)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact G).
assert(Du:eval u(Yf3 192)=Some(ValWord debt))by
(eapply Yb5b;[exact G|exact P|exact D|exact Reset|frame_offsets|eauto]).
assert(X:eval u(Op Sub[Var Local(strlit "gl");Var Local(strlit "rem")])=Some(ValWord(gl-rem)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lu,Gas,Rem;reflexivity).
pose proof(Ydy u _ ev 64 Eu)as Q.
destruct(YbE _ _ _ _ _ _ Q X Pay)as(_ & Paid & Keep).
destruct(Ybi _ _ _ _ Pay)as(Lv & Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Dv:eval v(Yf3 192)=Some(ValWord debt))by
(eapply Yb5b;[exact Eu|exact Q|exact Du|exact Pay|frame_offsets|eauto]).
assert(V:eval v(Var Local(strlit "rem"))=Some(ValWord rem))by(cbn[eval];rewrite Lv,Lu;exact Rem).
pose proof(Yapq v _ _ _ _ Dv V)as Sum.
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 192 Ev)Sum Owe)as(_ & Added & Keep').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
unfold YbQM,Yj;change(memory(empty_locals z))with(memory z).
split;[rewrite Keep' by frame_offsets;exact Paid|split;[rewrite Keep',Keep by frame_offsets;exact Zero|exact Added]].
Qed.

Lemma YdgR {F} (s t:state 64 F)x y out :
Ya s(strlit "a")x -> Ya s(strlit "b")y -> w2n x+w2n y<dimword 64 ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) -> out=ValWord(x+y)%w.
Proof.
intros X Y Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & V & B & _).
cbn[eval extra.OPT_MMAP]in V;rewrite X,Y in V;injection V as <-;rewrite(proj1 WORD_ADD_0)in B.
set(st:=set_var(strlit "s") (ValWord(x+y)%w)s)in *.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+y)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Sum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w,N.mod_small by assumption;reflexivity).
assert(G:eval st(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite S,A;cbn[ValWord word_cmp];rewrite word_lo_w2n,Sum;destruct(N.ltb_spec(w2n x+w2n y) (w2n x));[lia|reflexivity]. }
pose proof(guard_return _ _ _ _ _ _ _ G B)as R.
change(evaluate(panLang.Return(Var Local(strlit "s")),st)=(Some(panSem.Return out),u))in R.
apply Yuw in R;change(FLOOKUP(locals st)(strlit "s")=Some out)in R;rewrite S in R;congruence.
Qed.

Fixpoint always_leaves(p:prog 64):bool:=match p with
| panLang.Return _|Raise _ _=>true|Seq _ b|Dec _ _ _ b=>always_leaves b|_=>false end.
Lemma Yfp9 {F} p:always_leaves p=true -> forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Q st t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e)as[v|];[|discriminate];destruct(bool_decide _);[|discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;eapply IHp;eauto.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st))as[[r|]u];[discriminate|eapply IHp2;eauto].
- repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
- repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? in E end;discriminate E.
Qed.

Lemma YfBy {F} yes tail k a(s t:state 64 F)x y ret :
Ya s k x ->Ya s a y ->always_leaves yes=true ->
evaluate(Seq(If(Cmp NotLower(Var Local k) (Var Local a))yes panLang.Skip)tail,s)=(Some(panSem.Return ret),t) ->
if w2n x <? w2n y then evaluate(tail,s)=(Some(panSem.Return ret),t)
else evaluate(yes,s)=(Some(panSem.Return ret),t).
Proof.
intros X Y Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n x <? w2n y);cbn iota in E.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(evaluate(yes,s))as[[r|]u]eqn:B;[exact E|exfalso;exact(Yfp9 _ Q _ _ B)].
Qed.
End QafL.

Module Qae0.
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


Import QY QcZ Q4S Qac QaC.
Local Opaque Yi.

Definition YkBE := match Yh guestFn_credit_state_gas_refund with
| Dec _ _ _(DecCall _ _ _ _ q)=>q | _=>panLang.Skip end.
Definition local_word k : exp 64:=Var Local(strlit k).

Lemma YkBD {F} (s t:state 64 F)ev reg bank spill amount part ret :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Ya s(strlit "amount")amount -> Ya s(strlit "spilled")spill ->
Ya s(strlit "from_gl")part -> eval s(Yf3 64)=Some(ValWord reg) ->
eval s(Yf3 72)=Some(ValWord bank) ->
evaluate(YkBE,s)=(Some(panSem.Return ret),t) ->
Yj t ev 64=panSem.Word(reg+part)%w /\
Yj t ev 192=panSem.Word(spill-part)%w /\
Yj t ev 72=panSem.Word(bank+(amount-part))%w /\
(forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 192)%w -> a<>(ev+n2w 72)%w -> memory t a=memory s a).
Proof.
intros G A S P R B Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Pay & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(v & Clear & Later).
destruct(YcM _ _ _ _ _ _ Later)as(z & Save & End).
assert(X:eval s(Op Add[Yf3 64;local_word "from_gl"])=Some(ValWord(reg+part)%w))
by(apply Yapq;[exact R|exact P]).
pose proof(Ydy s _ ev 64 G)as Ptr.
destruct(YbE _ _ _ _ _ _ Ptr X Pay)as(_ & Up & Keep).
destruct(Ybi _ _ _ _ Pay)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact G).
assert(Bu:eval u(Yf3 72)=Some(ValWord bank))by
(eapply Yb5b;[exact G|exact Ptr|exact B|exact Pay|frame_offsets|eauto]).
assert(Y:eval u(Op Sub[local_word "spilled";local_word "from_gl"])=Some(ValWord(spill-part)%w))
by(cbn[local_word eval extra.OPT_MMAP];rewrite Lu,S,P;reflexivity).
pose proof(Ydy u _ ev 192 Eu)as Pu.
destruct(YbE _ _ _ _ _ _ Pu Y Clear)as(_ & Down & Keep').
destruct(Ybi _ _ _ _ Clear)as(Lv & Gv).
assert(Ev:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Bv:eval v(Yf3 72)=Some(ValWord bank))by
(eapply Yb5b;[exact Eu|exact Pu|exact Bu|exact Clear|frame_offsets|eauto]).
assert(Diff:eval v(Op Sub[local_word "amount";local_word "from_gl"])=Some(ValWord(amount-part)%w))
by(cbn[local_word eval extra.OPT_MMAP];rewrite Lv,Lu,A,P;reflexivity).
pose proof(Yapq v _ _ _ _ Bv Diff)as Z.
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 72 Ev)Z Save)as(_ & Added & Keep'').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
unfold Yj;change(memory(empty_locals z))with(memory z);split;[rewrite Keep'',Keep' by frame_offsets;exact Up|].
split;[rewrite Keep'' by frame_offsets;exact Down|split;[exact Added|]].
intros a D1 D2 D3;rewrite Keep'',Keep',Keep by assumption;reflexivity.
Qed.

Theorem YbjC {F} (s t:state 64 F)ev reg bank spill amount ret :
code s=Yi -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Ya s(strlit "amount")amount -> (forall i,List.In i[64;72;192] -> memaddrs s(ev+n2w i)%w) ->
Yj s ev 64=panSem.Word reg -> Yj s ev 72=panSem.Word bank -> Yj s ev 192=panSem.Word spill ->
evaluate(Yh guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->
let part:=YVb true amount spill in
Yj t ev 64=panSem.Word(reg+part)%w /\ Yj t ev 192=panSem.Word(spill-part)%w /\
Yj t ev 72=panSem.Word(bank+(amount-part))%w /\
(forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 192)%w -> a<>(ev+n2w 72)%w -> memory t a=memory s a).
Proof.
intros C Ev Amount Dom Reg Bank Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Bind & ->).
pose proof(YeC s ev 192 spill Ev(Dom _ ltac:(cbn;auto))Spill)as S.
change(eval s(Yf3 192)=Some v)in Read;rewrite S in Read;injection Read as <-.
set(entry:=set_var(strlit "spilled") (ValWord spill)s)in *.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & b & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert(A:Ya entry(strlit "amount")amount)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amount).
assert(Sp:Ya entry(strlit "spilled")spill)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,Sp in Args;injection Args as <-.
change(code entry)with(code s)in Look;rewrite C in Look.
pose proof(YbZ9 true _ _ _ _ _(dec_clock entry)z _ Look Call)as ->.
change(strlit "min")with(YbPw true)in Look;unfold lookup_code in Look;rewrite Ycas in Look;
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(@YBX F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yh guestFn_min)eq_refl(set_locals ls(dec_clock entry))z _ C Call)as Fr.
lazymatch type of Body with evaluate(_,?st)=_=>set(st0:=st)in Body end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(D:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(G:FLOOKUP(globals st0)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
destruct(YkBD st0 u ev reg bank spill amount(YVb true amount spill)ret G)
as(R & Down & B & Other).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sp.
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- apply(YeC _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold Yj;rewrite Mem;exact Reg].
- apply(YeC _ _ _ _ G);[rewrite D;apply Dom;cbn;auto|unfold Yj;rewrite Mem;exact Bank].
- exact Body.
- split;[exact R|split;[exact Down|split;[exact B|]]].
intros addr X Y Z;change(memory u addr=memory s addr);rewrite(Other _ X Y Z),Mem;reflexivity.
Qed.
End Qae0.

Module QGL.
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
Import Qbh Qyf Qak QT.
Import QgS QafL Qae0 Q4S QN QU.
Lemma Yb3A {F} (s:state 64 F)ev reg spill:Yj s ev 64=panSem.Word reg ->Yj s ev 192=panSem.Word spill ->
spendable s ev=w2n reg+w2n spill.
Proof. intros A B;unfold spendable,Ybh;rewrite A,B;reflexivity. Qed.
Theorem YgQb {F} (s t:state 64 F)ev reg bank spill amount ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
(forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w) ->
YbQM s ev reg bank spill ->
evaluate(Yh guestFn_credit_state_gas_refund,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom(Reg & Bank & Spill)Run.
destruct(YbjC s t ev reg bank spill amount ret C Ev A Dom Reg Bank Spill Run)as(Up & Down & _).
rewrite(Yb3A s ev _ _ Reg Spill),(Yb3A t ev _ _ Up Down).
set(part:=YVb true amount spill)in *.
assert(L:w2n part<=w2n spill)by(unfold part;rewrite Ya9i;apply N.le_min_r).
pose proof(YaE0 reg part);rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End QGL.

Module QfF.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Definition Ymd:=Yh guestFn_frame_exception.
Lemma Yduj:
(call_global_check(strlit "ev")(preserves_key(strlit "ev")2)Ymd,
call_global_check(strlit "cur_cont")(preserves_key(strlit "cur_cont")2)Ymd)=(true,true).
Proof. vm_compute;reflexivity. Qed.
Lemma YJQ {F} (s t:state 64 F)ev rec rv:
code s=Yi -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ YgO t ev rec=0.
Proof.
intros C E R Run.
pose proof(YbD _ _(Ybw(strlit "ev")2)_(f_equal fst Yduj)s t _ C Run)as Et.
pose proof(YbD _ _(Ybw(strlit "cur_cont")2)_(f_equal snd Yduj)s t _ C Run)as Rt.
rewrite E in Et;rewrite R in Rt;split;[exact Et|split;[exact Rt|]].
pose proof(Ydui s t rv Run)as D;unfold Y5A,Ya7 in D;cbn[eval]in D.
rewrite(Ydy t _ _ 32 Rt)in D;cbn[ValWord mem_load mem_load_f is_wf_shape]in D.
destruct(classical_dec _)in D;[|discriminate D];destruct(memory t(rec+n2w 32)%w)as[w]eqn:W;injection D as ->.
unfold YgO,Ybh,Yj;rewrite W;reflexivity.
Qed.
End QfF.

Module Qel.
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

Import Qap Qr7 QcZ QY Qhz QZ Qdr.
Import Qyf.
Lemma Ycyn {F} (s t:state 64 F)ev left spill ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord left) ->
eval s(Ya7(strlit "ev")192)=Some(ValWord spill) ->
evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Left Spill Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(msg & last & _ & Body & ->).
set(entry:=set_var(strlit "msg")msg s)in *.
destruct(YcM _ _ _ _ _ _ Body)as(u & Add & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Copy & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Clear & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
assert(L:eval entry(Ya7(strlit "ev")64)=Some(ValWord left))by exact Left.
assert(S:eval entry(Ya7(strlit "ev")192)=Some(ValWord spill))by exact Spill.
destruct(YbE _ _ _ _ _ _(Ydy entry _ ev 64 Ev) (Yapq entry _ _ _ _ L S)Add)as(_ & Credit & OtherAdd).
destruct(Ybi _ _ _ _ Add)as(_ & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(Ybi _ _ _ _ Copy)as(_ & Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 192 Evv) (eq_refl:eval v(panLang.Const(n2w 0))=_)Clear)as(_ & Zero & Other).
destruct(Ybi _ _ _ _ Clear)as(_ & Gz).
assert(G:globals z=globals s)by(rewrite Gz,Gv,Gu;reflexivity).
pose proof(YbpH _ _ _ _ _(Ydy u _ ev 72 Eu)Copy)as OtherCopy.
intros addr Sep;change(memory z addr=memory s addr).
rewrite Other by(apply Sep;cbn;auto).
rewrite(YbpH _ _ _ _ _(Ydy u _ ev 72 Eu)Copy)by(apply Sep;cbn;auto).
rewrite OtherAdd by(apply Sep;cbn;auto);reflexivity.
Qed.
Lemma Ycon {F} (s t:state 64 F)ev spent left err ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "err")err ->
eval s(Ya7(strlit "ev")184)=Some(ValWord spent) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord left) ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall i,List.In i[64;160;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros Ev Err Spent Left Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Burn & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Clear & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Flag & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
pose proof(Ydy s _ ev 184 Ev)as A.
destruct(YbE _ _ _ _ _ _ A(Yapq s _ _ _ _ Spent Left)Burn)as(_ & Charged & OtherBurn).
destruct(Ybi _ _ _ _ Burn)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_ & Zero & Other).
destruct(Ybi _ _ _ _ Clear)as(Lv & Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 160 Evv)Er Flag)as(_ & Error & Rest).
destruct(Ybi _ _ _ _ Flag)as(_ & Gz).
intros addr Sep;change(memory z addr=memory s addr);rewrite Rest,Other,OtherBurn by(apply Sep;cbn;auto);reflexivity.
Qed.
Definition Yen(ev rec addr:word 64):=
(forall i,List.In i[64;72;120;128;160;184;192] ->addr<>(ev+n2w i)%w) /\ addr<>(rec+n2w 32)%w.
Lemma YfRO {F} (s t:state 64 F)rec ret addr:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
addr<>(rec+n2w 32)%w ->evaluate(Ycmj,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros Cur D E;destruct(YcM _ _ _ _ _ _ E)as(u & W & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as _ <-|discriminate].
exact(proj2(proj2(YbE _ _ _ _ _ _(Ydy s _ rec 32 Cur) (eq_refl:eval s(panLang.Const(n2w 1))=_)W))addr D).
Qed.
Theorem YcSn {F} (s t:state 64 F)ev rec empty err left spill spent ret :
code s=Yi -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
Ya s(strlit "err")err -> eval s(Yf3 64)=Some(ValWord left) ->
eval s(Yf3 192)=Some(ValWord spill) -> Yj s ev 184=panSem.Word spent ->
memaddrs s(ev+n2w 64)%w -> memaddrs s(ev+n2w 184)%w ->
evaluate(Yh guestFn_frame_exception,s)=(Some(panSem.Return ret),t) ->
forall addr,Yen ev rec addr ->memory t addr=memory s addr.
Proof.
intros C Ev Rec Empty Sep Room Err Left Spill Spent D64 D184 E addr(Outside & DoneAway).
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & u & [= <-] & Look & Refill & Body).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(YdQK(set_locals(FEMPTY |++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill)as(Credit & Clear & G & Same).
lazymatch type of Body with evaluate(_,?st)=_=>set(v:=st)in Body end.
assert(D:memaddrs v=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Refill)).
assert(Cu:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Refill)C).
change(globals v=globals s)in G;change(Yj v ev 184=Yj s ev 184)in Same.
assert(Initial:memory v addr=memory s addr).
{ exact(Ycyn(set_locals(FEMPTY |++ []) (dec_clock s))u ev left spill rv Ev Left Spill Refill addr ltac:(intros i H;apply Outside;cbn[List.In]in H |- *;tauto)). }
assert(Reg:Ybeu v ev(left+spill)%w spent)by(split;[exact Credit|rewrite Same;exact Spent]).
assert(Eu:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
assert(Uerr:Ya v(strlit "err")err)by exact Err.
assert(Apart:forall i,i=64 \/ i=184 \/ i=192 -> (ev+n2w i)%w<>(rec+n2w 32)%w).
{ intros i Range Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body.
cbn[evaluate_body eval]in Body;rewrite Uerr in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(err=n2w 1))eqn:Eq.
- cbn[negb]in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(write:=p)in Body end.
destruct(evaluate(write,v))as[[r|]z]eqn:Store in Body.
{ injection Body as -> ->;exfalso;exact(Qap.YlT write eq_refl _ _ _ Store). }
destruct(Ybkv v z ev(left+spill)%w spent _(Var Local(strlit "err"))_ err(Ydy _ _ _ 160 Eu)Uerr ltac:(frame_offsets)ltac:(frame_offsets)Reg Store)as(Slots & Gz).
rewrite(YfRO z t rec ret addr ltac:(rewrite Gz,G;exact Rec)DoneAway Body).
rewrite(proj2(proj2(YbE _ _ _ _ _ _(Ydy v _ ev 160 Eu) (Uerr:eval v(Var Local(strlit "err"))=Some(ValWord err))Store))addr ltac:(apply Outside;cbn;auto 10));exact Initial.
- cbn[negb]in Body;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
lazymatch type of Body with context[evaluate(?p,v)]=>set(branch:=p)in Body end.
assert(Run:evaluate(Seq branch Ycmj,v)=(Some(panSem.Return ret),t)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;exact Body. }
unfold branch in Run;rewrite YcxY in Run.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv' & z & A & L & Halt & Clean).
cbn[extra.OPT_MMAP eval]in A;rewrite Uerr in A;injection A as <-.
assert(H:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,H in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Halt with evaluate(_,?st)=_=>set(entry:=st)in Halt end.
destruct(Ydyb entry z ev spent(left+spill)%w err rv' Eu eq_refl)as(Zero & Charged & _ & Gz).
+ apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
+ apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
+ exact Halt.
+ lazymatch type of Clean with evaluate(_,?st)=_=>set(w:=st)in Clean end.
change(globals w=globals v)in Gz.
rewrite YcxY in Clean.
destruct(YcM _ _ _ _ _ _ Clean)as(x & Put & Tail).
assert(Ew:FLOOKUP(globals w) (strlit "ev")=Some(ValWord ev))by(rewrite Gz;exact Eu).
assert(Em:eval w(Var Global(strlit "evm_empty"))=Some(ValWord empty))by(cbn[eval];rewrite Gz,G;exact Empty).
destruct(Ybkv w x ev(n2w 0)_ _(Var Global(strlit "evm_empty"))_ empty(Ydy _ _ _ 120 Ew)Em ltac:(frame_offsets)ltac:(frame_offsets) (conj Zero Charged)Put)as(Sx & Gx).
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put2 & End).
assert(Ex:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Gx;exact Ew).
destruct(Ybkv x y ev _ _ _(panLang.Const(n2w 0))_(n2w 0) (Ydy _ _ _ 128 Ex)eq_refl ltac:(frame_offsets)ltac:(frame_offsets)Sx Put2)as(Sy & Gy).
rewrite(YfRO y t rec ret addr ltac:(rewrite Gy,Gx,Gz,G;exact Rec)DoneAway End).
rewrite(proj2(proj2(YbE _ _ _ _ _ _(Ydy x _ ev 128 Ex) (eq_refl:eval x(panLang.Const(n2w 0))=_)Put2))addr ltac:(apply Outside;cbn;auto 10)).
rewrite(proj2(proj2(YbE _ _ _ _ _ _(Ydy w _ ev 120 Ew)Em Put))addr ltac:(apply Outside;cbn;auto 10)).
change(memory z addr=memory s addr).
rewrite(Ycon entry z ev spent(left+spill)%w err rv' Eu eq_refl).
* exact Initial.
* apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 184)%w);rewrite D;exact D184|exact(proj2 Reg)].
* apply(YeC _ ev);[exact Eu|change(memaddrs v(ev+n2w 64)%w);rewrite D;exact D64|exact(proj1 Reg)].
* exact Halt.
* intros i I;apply Outside;cbn[List.In]in I |- *;tauto.
Qed.
End Qel.

Module Qjp.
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
Import QiV QfD.
Import Qbh Qeq QcW QY.
Import QjL QgS.
Definition YaWI:list N:=[0;8;16;40].
Lemma Yo4 {F} (s t:state 64 F)ev rec fs P:
spill_chain s ev rec fs ->
(forall f,List.In f fs ->Ybwq(snd f)YaWI P) ->
(forall a,P a ->memory t a=memory s a) ->spill_chain t ev rec fs.
Proof.
intros Chain;induction Chain;intros Fields Safe.
- constructor;unfold Yj in *;rewrite Safe;[assumption|exact(Fields(ev,rec)(or_introl eq_refl)16 ltac:(cbv[YaWI List.In];tauto))].
- apply(spill_child t ev rec parent prev kind msg tail);[assumption| |apply IHChain;[intros f I;exact(Fields f(or_intror I))|exact Safe]].
unfold Yiq,Yj in *;specialize(Fields(ev,rec) (or_introl eq_refl));cbn[snd]in Fields.
assert(R:memory t rec=memory s rec).
{ apply Safe;specialize(Fields 0 ltac:(left;reflexivity));now rewrite(proj1 WORD_ADD_0)in Fields. }
rewrite R;repeat rewrite Safe by(apply Fields;cbv[YaWI List.In];tauto);assumption.
Qed.
Theorem Yllb {F} (s t:state 64 F)ev rec tail:
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
spill_chain s ev rec((ev,rec)::tail) ->
(forall i,List.In i YaWI ->Yj t rec i=Yj s rec i) ->
YUg tail(fun a=>memory t a=memory s a) ->
spendable t ev<=spendable s ev ->YgO s ev rec=1 ->YgO t ev rec=0 ->
exists m,Yfv t m /\m<Ygp s((ev,rec)::tail).
Proof.
intros E C Ch Head Tail Sum On Off.
assert(Keep:spill_chain t ev rec((ev,rec)::tail)).
{ apply(Yo4 s t ev rec _(fun a=>memory t a=memory s a)Ch);[|auto].
intros f[<-|I]i J;[exact(Head i J)|].
apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[YasX List.In];tauto. }
assert(T:Ygp t tail=Ygp s tail)by exact(Y4E s t tail _ Tail(fun a H=>H)).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|].
change(YG7 t(ev,rec)+Ygp t tail<YG7 s(ev,rec)+Ygp s tail).
unfold YG7;cbn[fst snd];rewrite T,On,Off;unfold spendable in Sum;lia.
Qed.
End Qjp.

Module QQK.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Definition Yfng {F} (s:state 64 F):=forall ev rec tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
spill_chain s ev rec((ev,rec)::tail) ->w2n ev+280<=dimword 64 /\ YcA4 ev rec tail /\YgO s ev rec=1.
Lemma Ybis {F} (s:state 64 F)n:Yfv s n ->exists ev rec tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
spill_chain s ev rec((ev,rec)::tail) /\ n=Ygp s((ev,rec)::tail).
Proof.
intros(ev & rec & fs & E & R & C & ->);inversion C;subst;eexists _,_,_;repeat split;eassumption.
Qed.
Lemma Yftf {F} (s t:state 64 F)b k n:code s=Yi ->
(b=n2w 0 \/b=n2w 91) ->Yfng s ->Yfv s n ->
Ysm(dec_clock s)t(opcode_returned b k) ->exists m,Yfv t m /\m<n.
Proof.
intros C Kind L P Step;destruct(Ybis s n P)as(ev & rec & tail & Ev & Cur & Ch & ->).
destruct(L ev rec tail Ev Cur Ch)as(Room & Sep & Ready);destruct Kind as[->| ->].
- destruct(Ylk9 s t ev rec tail k C Ev Cur Room Ch Sep Ready Step)as(m & Next & Paid);exists m;split;[exact Next|lia].
- destruct(Yjl0 s t ev rec tail k C Ev Cur Room Ch Sep Step)as(m & Next & Paid);exists m;split;[exact Next|lia].
Qed.
End QQK.

Module Qbjh.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qa1 Qek Qac Qbp Qay QaC.
Import extra.
Import Qek Qbp Qay QaH.
Import QFP Qac Qbj Qdi Qdu Qnr QAI.
Lemma Yiuw {F} (s t:state 64 F)op tag exn:
Ya s(strlit "op")(w2w op) ->YaDl op=true ->
evaluate(dispatcher,s)=(Some(Exception tag exn),t) ->Yl t=Yl s.
Proof.
intros Op;unfold YaDl;destruct(YfR(w2w op)dispatcher)as[[n[leaf|]]|]eqn:R;try discriminate.
destruct leaf;try discriminate;intros _ Run;destruct(YkK _ _ _ R s Op)as(_ & Route & _);rewrite Route in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;try discriminate;inversion Run;subst;reflexivity.
Qed.
Definition YbYS {F} (s t:state 64 F) (byte:word 8):=
exists pc u z exn,let at_call:=Ybj(Ya2 s)pc in
let entry:=YaY at_call(w2w byte)in
evaluate(dispatcher,entry)=(Some(Exception(strlit "EvmErr")exn),z) /\
evaluate(Yve,set_var(strlit "err")exn(set_locals(locals at_call)z))=(None,u) /\Yl t=Yl u.
Theorem YfPE {F} (s t:state 64 F)k:
code s=Yi ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YbM s t k \/ (exists b j,Ysm s t(opcode_returned b j)) \/
(exists b j h,Ysm s t(opcode_failed b j h) /\YbYS s t b).
Proof.
intros C E W;destruct(Ynt s t k C E W)as[Done|(pc & u & b & n & Pc & Byte & Call & N & End & ->)];[left;exact Done|right].
set(at_call:=Ybj(Ya2 s)pc)in *.
destruct(YgY at_call u _ n C Byte Call N)as(z & j & J & [(rv & Run & -> & ->)|(exn & h & Run & Handler & H & ->)]).
- left;exists b,j,pc,z,rv;auto.
- right;exists b,j,h;split.
+ exists pc,z,exn;split;[exact Pc|split;[exact Byte|split;[exact J|split;[exact Run|]]]].
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
split;[apply(Yf0H u t End);exact(Yeuy caught u Cz Handler)|].
exact(QG9.YZv YI 3 _ _ YajH caught h Cz H).
+ exists pc,u,z,exn;auto.
Qed.
End Qbjh.

Module QHG.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Definition Ydyj ev rec tail:=YUg tail(Yen ev rec).
Theorem YiZO {F} (s t:state 64 F)ev rec empty err reg spill spent ret tail:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->Ya s(strlit "err")err ->
Yj s ev 64=panSem.Word reg ->Yj s ev 192=panSem.Word spill ->Yj s ev 184=panSem.Word spent ->
(forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) ->
spill_chain s ev rec((ev,rec)::tail) ->Ydyj ev rec tail ->YgO s ev rec=1 ->
evaluate(Ymd,s)=(Some(panSem.Return ret),t) ->
exists m,Yfv t m /\m<Ygp s((ev,rec)::tail).
Proof.
intros C Ev Rec Empty Sep Room Err R S P Dom Ch Layout On Run.
pose proof(YeC s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeC s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(YcSn s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YJQ s t ev rec ret C Ev Rec Run)as(Et & Ct & Off).
apply(Yllb s t ev rec tail Et Ct Ch).
- intros i In;unfold Yj;apply Safe;split.
+ intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !YvO in Eq by lia;lia.
+ intros Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !YvO in Eq by lia;lia.
- intros f I;destruct(Layout f I)as[A B];split;intros j J;apply Safe;[exact(A j J)|exact(B j J)].
- rewrite(Yb3A s ev _ _ R S);exact(Ycoq s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run).
- exact On.
- exact Off.
Qed.
End QHG.

Module QY9.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import QHG Qbjh Qnr.
Lemma YOs {F} (s t:state 64 F)n:globals t=globals s ->memory t=memory s ->Yfv s n ->Yfv t n.
Proof.
intros G M(ev & rec & fs & E & C & Ch & ->);exists ev,rec,fs;rewrite G;split;[exact E|split;[exact C|split]].
- apply(Yo4 s t ev rec fs(fun _=>True)Ch);[intros f I i J;exact Logic.I|intros a _;rewrite M;reflexivity].
- symmetry;apply(Y4E s t fs(fun _=>True));[intros f I;split;intros j J;exact Logic.I|intros a _;rewrite M;reflexivity].
Qed.
Definition Ydi2 {F} (s:state 64 F):=forall n,Yfv s n ->exists ev rec empty reg spill spent tail,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) /\w2n rec+104<=w2n ev /\w2n ev+280<=dimword 64 /\
Yj s ev 64=panSem.Word reg /\Yj s ev 192=panSem.Word spill /\Yj s ev 184=panSem.Word spent /\
(forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) /\spill_chain s ev rec((ev,rec)::tail) /\
Ydyj ev rec tail /\YgO s ev rec=1.
Lemma YiZN {F} (s t:state 64 F)n err ret:
code s=Yi ->Ydi2(Yl s) ->Ya s(strlit "err")err ->Yfv s n ->
evaluate(Ymd,s)=(Some(panSem.Return ret),t) ->exists m,Yfv t m /\m<n.
Proof.
intros C Ready Err Pot E.
destruct(Ready n(YOs s(Yl s)n eq_refl eq_refl Pot))
as(ev & rec & empty & reg & spill & spent & tail & Ev & Cur & Empty & Sep & Room & R & S & P & Dom & Ch & Layout & On).
assert(Chain:spill_chain s ev rec((ev,rec)::tail)).
{ apply(Yo4(Yl s)s ev rec _(fun _=>True)Ch);[intros f I j J;exact Logic.I|auto]. }
destruct(YiZO s t ev rec empty err reg spill spent ret tail C Ev Cur Empty Sep Room Err R S P Dom Chain Layout On E)as(m & Next & Less).
assert(Weight:Yfv s(Ygp s((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto).
rewrite(YJn s n _ Pot Weight);exists m;auto.
Qed.
Import QeO.
Theorem YgcL {F} (s t:state 64 F)b n:
code s=Yi ->Ydi2(Yl s) ->Yfv s n ->
YaDl b=true ->YbYS s t b ->exists m,Yfv t m /\m<n.
Proof.
intros C Layout Initial Invalid(pc & u & z & exn & Run & Handler & End).
set(at_call:=Ybj(Ya2 s)pc)in *.
set(disp:=YaY at_call(w2w b))in *.
assert(Op:Ya disp(strlit "op")(w2w b))by reflexivity.
pose proof(Yiuw disp z b _ exn Op Invalid Run)as Frame.
change(Yl z=Yl s)in Frame.
set(caught:=set_var(strlit "err")exn(set_locals(locals at_call)z))in *.
assert(Cz:code caught=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
assert(Ex:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 caught u exn Cz Ex Handler)as(err & ls & fin & rv & _ & Slot & Body & Output).
set(inner:=set_locals ls(dec_clock caught))in *.
assert(Fr:Yl inner=Yl s)by exact Frame.
assert(Entry:Yfv inner n).
{ apply(YOs s inner n(f_equal(@globals 64 F)Fr) (f_equal(@memory 64 F)Fr)Initial). }
assert(Ready:Ydi2(Yl inner))by(rewrite Fr;exact Layout).
destruct(YiZN inner fin n err rv Cz Ready Slot Entry Body)as(m & Gas & Pay).
exists m;split;[|exact Pay];pose proof(eq_trans End Output)as Final.
exact(YOs fin t m(f_equal(@globals 64 F)Final) (f_equal(@memory 64 F)Final)Gas).
Qed.
End QY9.

Module QFm.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Definition YcEJ e:=match e with
|opcode_returned b _=>YaDl b=false /\b<>n2w 0 /\b<>n2w 91
|opcode_failed b _ _=>YaDl b=false
|frame_cleanup _=>True end.
End QFm.

Module QSU.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.

Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qbh Qca Qa1 Qyd Qek Qdi.
Lemma Yg3j {F} (s t:state 64 F)g p k:
evaluate(If g Ybuu p,s)=(None,t) ->source_work YI(If g Ybuu p)s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s /\k=1+operand_steps g+2) \/
(eval s g=Some(ValWord(n2w 0)) /\exists j,evaluate(p,s)=(None,t) /\source_work YI p s=Some j /\k=1+operand_steps g+j).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in W;cbn[work_layer]in W.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Br in E,W.
- destruct(YcU _ _ _ _ E)as(v & [= <-] & ->);left;split;[reflexivity|injection W as <-;change(1+operand_steps g+(2+0)=1+operand_steps g+2);lia].
- apply Bool.negb_false_iff in Br;apply bool_decide_spec in Br;subst w;right;split;[reflexivity|].
destruct(YaQ YI p s)as(j & J);rewrite <-Ybn,J in W;exists j.
split;[exact E|split;[exact J|injection W as <-;reflexivity]].
Qed.
Definition zero_guard(equal:bool)key off:=Cmp(if equal then asm.Equal else asm.NotEqual)(Ya7 key off)(Const(n2w 0)).
Lemma YdxV {F} (s:state 64 F)equal key base off:
FLOOKUP(globals s)key=Some(ValWord base) ->eval s(zero_guard equal key off)=Some(ValWord(n2w 0)) ->
(Ybh s base off=?0)=negb equal.
Proof.
intros Ptr;unfold zero_guard;cbn[eval];unfold Ya7;cbn[eval];rewrite(Ydy _ _ _ _ Ptr).
cbn[ValWord mem_load mem_load_f is_wf_shape];unfold Ybh,Yj;destruct(classical_dec _);[|discriminate].
destruct(memory s(base+n2w off)%w)as[w];destruct equal;cbn[word_cmp];unfold bool_decide;destruct(decide(w=n2w 0))as[->|Z];try discriminate;try reflexivity.
intros _;apply N.eqb_neq;intro H;apply Z;rewrite <- (n2w_w2n w)at 1;rewrite H;reflexivity.
Qed.
Lemma Yk5K {F} (s t:state 64 F)k:
evaluate(Ygf,s)=(None,t) ->source_work YI Ygf s=Some k ->
(t=set_var(strlit "done")(ValWord(n2w 1))s /\(k=9 \/k=16)) \/
forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YgO s ev rec=1.
Proof.
intros E W;destruct(Yg3j _ _ _ _ _ E W)as[(-> & ->)|(Done & j & Next & J & ->)].
- left;split;[reflexivity|left;reflexivity].
- destruct(Yg3j _ _ _ _ _ Next J)as[(-> & ->)|(Run & h & More & H & ->)].
+ left;split;[reflexivity|right;reflexivity].
+ right;intros ev rec Ev Rec;unfold YgO;rewrite(YdxV s false(strlit "cur_cont")rec 32 Rec Done),(YdxV s true(strlit "ev")ev 104 Ev Run);reflexivity.
Qed.
Theorem YHh {F} (s t:state 64 F)k:
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YbM s t k \/forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YgO s ev rec=1.
Proof.
intros E W;destruct(YatD _ _ _ _ _ _ _ E W)as(v & u & n & [= <-] & Body & N & -> & K).
destruct(YaaR _ _ _ _ _ Body N)as(mid & j & h & Sel & J & Fin & H & ->).
destruct(Yk5K(Ya2 s)mid j Sel J)as[(-> & Cases)|Live];[left|right;exact Live].
exists(set_var(strlit "done")(ValWord(n2w 1))(Ya2 s)),u,h.
split;[exact Sel|split;[apply Qbd.YaS|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
Qed.
End QSU.

Module Qcc.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Import QFm QSU QbF QHG.
Definition YaK {F} (s:state 64 F)ev rec tail:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\spill_chain s ev rec((ev,rec)::tail).
Definition Yeb6 {F} (s:state 64 F):=forall ev rec tail,YaK s ev rec tail ->
w2n ev+280<=dimword 64 /\YcA4 ev rec tail.
Definition Ydug {F} (s:state 64 F):=Ybd s /\forall ev rec tail,YaK s ev rec tail ->
w2n rec+104<=w2n ev /\w2n ev+280<=dimword 64 /\
(forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w) /\Ydyj ev rec tail.
Definition YfQG {F} (s:state 64 F):=forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=1.
Lemma Yftg {F} (s:state 64 F):YfQG s ->Yeb6 s ->Yfng s.
Proof.
intros Flags Geo ev rec tail E R Ch;destruct(Geo ev rec tail(conj E(conj R Ch)))as[Room Sep];auto.
Qed.
Lemma YfVb {F} (s:state 64 F):YfQG s ->Ydug s ->Ydi2 s.
Proof.
intros Flags((empty & Emp) & Geo)n Pot;destruct(Ybis s n Pot)as(ev & rec & tail & E & R & Ch & W).
destruct(Geo ev rec tail(conj E(conj R Ch)))as(Sep & Room & Dom & Stack).
destruct(Yj s ev 64)as[reg]eqn:Reg;destruct(Yj s ev 192)as[spill]eqn:Sp;destruct(Yj s ev 184)as[spent]eqn:Spent.
exists ev,rec,empty,reg,spill,spent,tail;repeat first[assumption|split|exact(Flags ev rec E R)].
Qed.
End Qcc.

Module Qbq.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QjL QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QQ QiV.
Import QQK.
Import Qbjh QY9.
Import QFm QSU QbF QHG.
Import alignment.

Import Parameters SourceSemantics.
Import QZ Qap Qcc Qel.
Lemma Yca {F} (s:state 64 F)parent i:
mapped s ->YG parent ->i<280 ->i mod 8=0 ->memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low & Hi & Al)Off Div;rewrite D.
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yq parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
Definition Yi9(ev rec:word 64)tail:=
YG ev /\w2n rec+104<=w2n ev /\YUg tail(fun a=>Yasi ev a /\w2n rec+104<=w2n a).
Definition YaN2 {F} (s:state 64 F):=forall ev rec tail,YaK s ev rec tail ->Yi9 ev rec tail.
Lemma YbeT fs(P Q:word 64->Prop):(forall a,P a->Q a) ->YUg fs P ->YUg fs Q.
Proof.
intros Imp Chain f In;destruct(Chain f In)as[E R];split;intros i I;apply Imp;[apply E|apply R];exact I.
Qed.
Lemma Yag3 ev rec tail:Yi9 ev rec tail ->w2n ev+280<=dimword 64 /\YcA4 ev rec tail.
Proof.
intros((_ & End & _) & Below & Stack);change(w2n ev+280<=2965299200)in End.
assert(Room:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split].
- intros i I;left;assert(i<=40)by(cbn[YasX List.In]in I;intuition lia);rewrite Yq by lia;lia.
- refine(YbeT _ _ _ _ Stack);intros a H;exact(proj1 H).
Qed.
Lemma YgDo {F} (s:state 64 F):mapped s ->Ybd s ->YaN2 s ->Ydug s.
Proof.
intros M Empty L;split;[exact Empty|intros ev rec tail Ch].
pose proof(L _ _ _ Ch)as Place;pose proof(proj1(Yag3 _ _ _ Place))as Room;destruct Place as(Frame & Bound & Stack).
split;[exact Bound|split;[exact Room|split]].
- intros i In;apply(Yca s ev i M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- unfold Ydyj;refine(YbeT _ _ _ _ Stack);intros a(Sep & Above);split.
+ intros i I;apply(YSA ev a i Sep Room);cbn[List.In]in I;intuition lia.
+ intro Eq;subst a;rewrite Yq in Above by lia;lia.
Qed.
End Qbq.

Module QJ5.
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
Import Qeq Qrd QwK Qak QY QN QT QU Qca QaK Qac Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Theorem Ydyi {F} (s t:state 64 F)ev rec tail err ret:
mapped s ->Ybd s ->YaK s ev rec tail ->Yi9 ev rec tail ->
Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+YgO s ev rec<=Ygp s((ev,rec)::tail).
Proof.
intros M[empty Empty] (Ev & Rec & Ch)Place Err Run.
pose proof(proj1 M)as C;pose proof(proj1(Yag3 _ _ _ Place))as Room.
destruct Place as(Frame & Sep & Anc).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i In;apply(Yca _ _ _ M Frame);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 192)as[spill]eqn:S;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeC s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeC s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(YcSn s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YJQ s t ev rec ret C Ev Rec Run)as(Et & Ct & Off).
assert(Head:forall i,List.In i YaWI ->Yj t rec i=Yj s rec i).
{ intros i In;unfold Yj;apply Safe;split.
+ intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];destruct J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !YvO in Eq by lia;lia.
+ intros Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !YvO in Eq by lia;lia.
}
assert(Tail:YUg tail(fun a=>memory t a=memory s a)).
{ refine(YbeT _ _ _ _ Anc);intros a(Outside & Above);apply Safe;split.
- intros i I;apply(YSA ev a i Outside Room);cbn[List.In]in I;intuition lia.
- intro Eq;subst a;rewrite Yq in Above by lia;lia. }
split.
- split;[exact Et|split;[exact Ct|]].
apply(Yo4 s t ev rec _(fun a=>memory t a=memory s a)Ch);[|auto].
intros f[<-|I]i J;[exact(Head i J)|apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[YasX List.In];tauto].
- change(YG7 t(ev,rec)+Ygp t tail+YgO s ev rec<=YG7 s(ev,rec)+Ygp s tail).
rewrite(Y4E _ _ _ _ Tail(fun a H=>H));unfold YG7;cbn[fst snd];rewrite Off.
pose proof(Ycoq s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Bound.
rewrite <-(Yb3A s ev _ _ R S)in Bound;unfold spendable in Bound;lia.
Qed.
End QJ5.

Module QbMF.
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
Import QEU Qt1.
Import QQ.
Import QbbD.
Lemma YcMb(fs:list(N*N)) (e msg a:word 64)mem:
(forall d i,List.In(d,i)fs ->a<>(e+n2w d)%w) ->Ycjm e msg fs mem a=mem a.
Proof.
revert mem;induction fs as[|[d i]rest IH];intros mem Sep;[reflexivity|].
change(Ycjm e msg rest(fun x=>if decide(x=(e+n2w d)%w)then mem(msg+n2w i)%w else mem x)a=mem a).
rewrite IH by(intros d' i' In;apply(Sep d' i');right;exact In).
destruct(decide _);[exfalso;apply(Sep d i(or_introl eq_refl));assumption|reflexivity].
Qed.
Theorem Yi2y {F} (s t:state 64 F)e msg sm fm ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "mem_mark")fm ->Yj s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(YcQ4,s)=(Some(panSem.Return ret),t) ->
exists u last,Yj u e 208=panSem.Word sm /\Yj u e 224=panSem.Word fm /\
Yj u e 192=Yj s e 192 /\(mapped s ->mapped u) /\Ya u(strlit "e")e /\Ya u(strlit "msg")msg /\Ycow s u /\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=YcP s last(strlit "mem") /\evaluate(YY0,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YdI1 in Call;[|exact C];destruct Call as(p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "mem_mark")fm /\ Ya entry(strlit "mem")p)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0 & Sr0 & Mk & Mp).
destruct(YcM _ _ _ _ _ _ Body)as(v & Put & T1).
destruct(Ybi _ _ _ _ Put)as[Lv Gv].
destruct(YbE entry v _(local_arg "mem_mark")_ fm(Ybc _ _ _(n2w 224)De0)Mk Put)as(_ & W224 & Ov).
assert(Dev:Ya v(strlit "e")e /\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev & Pv).
destruct(YaVY 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w & Lw & Gw & Ow & T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YaVY 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y & Ly & Gy & Oy & T3).
assert(Keys:Ya y(strlit "e")e /\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(Ycjg,y)=(Some(panSem.Return ret),last))in T3;rewrite YdgJ in T3.
destruct(YdGD Ya4N YY0 y last e msg ret DeY SrY T3)as(u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:Yj y e 208=panSem.Word sm).
{ unfold Yj in *;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:Yj y e 224=panSem.Word fm).
{ unfold Yj;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/j=192 ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;rewrite Mu;apply YcMb;intros d i In.
cbn[Ya4N List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail)as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Ld;split;congruence. }
assert(Change:Ycow s u)by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w)by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,YcMb.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a)M).
- intros d i In;cbn[Ya4N List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as <- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold Ya;rewrite Lu;assumption].
- unfold Yj;rewrite K by auto;exact C208.
- unfold Yj;rewrite K by auto;exact C224.
- unfold Yj;rewrite K by auto;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m(e+n2w 192)%w)M).
Qed.
End QbMF.

Module Qcpt.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QRS QaF QY.
Import Qid QbD QdQ.
Import QbF.
Definition release_slot(e a:word 64):= w2n e+280<=dimword 64 /\(a=(e+n2w 208)%w \/a=(e+n2w 224)%w \/a=(e+n2w 192)%w).
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros(Room & [->|[->| ->]]);rewrite Yq by lia;lia. Qed.
Definition tail_keeps_marks {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280 /\w2n off<>208 /\w2n off<>224 /\w2n off<>192) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Ycah _ _ _ _ K Empty Field V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _ off Ptr)V Store)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Store)as(L & G).
rewrite(Next u t fp e a ret(YP _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybd;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;destruct Sep as(Room & [->|[->| ->]]);intro Eq;apply(f_equal w2n)in Eq;unfold word_add in Eq;rewrite !w2n_n2w in Eq;rewrite !N.mod_small in Eq;cbn in Eq;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v :
k<>strlit "e" ->@YaBc F f args ->@tail_keeps_marks F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty(slot_above _ _ Sep)V L B)as(Au & Eu & Mem & w & ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in *.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YP _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(YlT c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem YiQw {F}:@tail_keeps_marks F[strlit "msg"]after_bitmap.
Proof.
apply(bind_mark_field_tail _(strlit "logs")_ _ _ ltac:(discriminate) (@YeFS F)).
do 3(apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "del")_ _ _ ltac:(discriminate) (@Yfdk F)).
do 3(apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto|].
apply(assign_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
do 4(apply mark_field_tail;[vm_compute;intuition discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YLD in Run;subst;reflexivity.
Qed.
End Qcpt.

Module Qb1v.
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
Import QEU Qt1.
Import Qag6 Qbtd Qbhr.
Definition after_bitmap:=match YY0 with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Import Qcpt QbF QRS.
Theorem YgVS {F} (s t:state 64 F)e msg fp sp len ret :
mapped s ->Ybd s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
forall i,i=208 \/i=224 \/i=192 ->Yj t e i=Yj s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room Len Fit E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybc s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e /\ Ya next(strlit "msg")msg /\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(YbE next u _(local_arg "jd")_ bm(Ybc next _ _(n2w 80)En)Jd Put)as(_ & New & Other).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Em:Ybd u).
{ destruct Empty as[v V];exists v;rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(K:word_locals[strlit "msg"]u)by(intros k[<-|[]];exists msg;unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YP _ _ _ _ Put(YP _ _ _ _ Call Map:mapped next))).
intros i I;assert(Slot:release_slot e(e+n2w i)%w)by(split;[exact Room|destruct I as[->|[->| ->]];auto]).
unfold Yj;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(YiQw u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem returned_frame_marks {F} (s t:state 64 F)e msg fp sp len sm fm ret :
mapped s ->Ybd s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s e 208=panSem.Word sm ->Yj s e 224=panSem.Word fm ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
Yj t e 208=panSem.Word sm /\Yj t e 224=panSem.Word fm.
Proof.
intros M Em E S Fp Sp O B Room Len Fit A B' Run.
pose proof(YgVS _ _ _ _ _ _ _ _ M Em E S Fp Sp O B Room Len Fit Run)as K.
rewrite !K by auto;auto.
Qed.
End Qb1v.

Module Qb72.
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
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbMF Qb1v QbF.
Import QaDg QaES.
Lemma YiR8 {F} (s z:state 64 F)base pc ls sh value:
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->Yj z base 192=panSem.Word(n2w 0).
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,YX1 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(YbBu 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E 24 ltac:(vm_compute;reflexivity)).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qb72.

Module QbRv.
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
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbMF Qb1v QbF.
Import Qb72.
Theorem Yjd9 {F} (s t:state 64 F)e msg sm fm len ret:
mapped s ->Ybd s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->(w2n msg+176<=w2n e \/w2n e+280<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(YaHk,s)=(Some(panSem.Return ret),t) ->
Yj t e 208=panSem.Word sm /\Yj t e 224=panSem.Word fm /\Yj t e 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds Sep Room Len Fit E;pose proof(proj1 Map)as C.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as <-.
pose proof(YiR8 _ _ _ _ _ _ _ C L Align Bounds Clear)as Fresh.
destruct(Y2T s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz & Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as <-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YyY in L2.
destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(Yya(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set(stack:=Ypx(n2w 1024)hi)in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\
Ya entry(strlit "mem_mark")fm /\ Ya entry(strlit "stack_mark")sm /\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(YcM _ _ _ _ _ _ Stores)as(x & Put & T1).
destruct(Ybi _ _ _ _ Put)as[Lx Gx].
destruct(YbE entry x _(local_arg "stack_mark")_ sm(Ybc _ _ _(n2w 208)De0)Sm0 Put)as(_ & W208 & Ox).
assert(Kx:Ya x(strlit "e")e /\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YaVY 8(local_arg "stk")_ _ _ e stack ret Ex Sx T1)as(y & Ly & Gy & Oy & T2).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YaVY 232(panLang.Const(n2w 32))_ _ _ e(n2w 32)ret Ey eq_refl T2)as(w & Lw & Gw & Ow & Tail).
assert(Keys:Ya w(strlit "e")e /\ Ya w(strlit "msg")msg /\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew & Sw & Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve[intro Eq;subst a;rewrite !Yq in Above by lia;lia].
change(memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert(Mw:mapped w)by(exact(Ybg6 _ _ _ _ Tail(YP _ _ _ _ E Map))).
destruct(Yi2y _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as(u & last & R208 & R224 & U192 & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Au:child_arena u e).
{ destruct Arena as(oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:Ybd u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
assert(Outside:w2n(msg+n2w 120)%w<w2n e \/w2n e+280<=w2n(msg+n2w 120)%w)by(rewrite Yq by lia;lia).
assert(LenU:Yj u msg 120=panSem.Word len)by(unfold Yj;rewrite Out,Far by exact Outside;exact Len).
destruct Au as(lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W192:Yj w e 192=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 192)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
pose proof(YgVS _ _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds LenU Fit End)as K.
change(Yj last e 208=panSem.Word sm /\Yj last e 224=panSem.Word fm /\Yj last e 192=panSem.Word(n2w 0)).
rewrite !K by auto;rewrite U192;auto.
Qed.
End QbRv.

Module QbRw.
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
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Theorem YiP3 {F} (s t:state 64 F)msg fp sp len ret:
mapped s ->Ybd s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\w2n fp<=w2n child /\w2n child+280<=w2n sp /\
Yj t child 208=panSem.Word sp /\Yj t child 224=panSem.Word fp /\Yj t child 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg Fp Sp Order Sep Bound Len Fit E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;pose proof(Ybg9 s _ _ _ _ _ _ _ SM Look M)as Mu.
destruct(Yar1 _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu & Cu & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof(Ybg9 mid _ _ _ _ _ _ _ FM Look' M')as Mv.
assert(FpM:FLOOKUP(globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp))by(change(globals mid)with(globals u);rewrite Gu;exact Fp).
destruct(Yar1 _ _ _ _ _ mid _ _ _ FM FpM Look' M')as(Gv & Cv & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YyY in Look''.
destruct(_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p & low & S0 & F0 & Above & Room & -> & Mz & Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as <-;injection F0 as <-.
specialize(Room Order);set(e:=Ypx(n2w 280)sp)in *;change(w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "stack_mark")sp /\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De & Sr & Stack & Mark).
assert(Al:aligned 3 e=true)by(unfold e,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
change(memory z=memory v)in Mz;change(memory v=memory u)in Mv.
assert(Memory:memory entry=memory s)by(change(memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert(Ret:ret=ValWord e)by(eapply(YWH _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry)by(exact(Ybg6 _ _ _ _ Rest(YP _ _ _ _ E Map))).
assert(Em:Ybd entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(L:Yj entry msg 120=panSem.Word len)by(unfold Yj;rewrite Memory;exact Len).
destruct(Yjd9 entry last'' e msg sp fp len ret Ma Em A0 De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia)
ltac:(change(w2n fp<=w2n e)in Above;lia)Bound L Fit Rest)as(S & Fm & Zero).
exists e;repeat split;assumption || reflexivity.
Qed.
End QbRw.

Module QZK.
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
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Import Qkw QbRv QbF.
Import Qmo QgB QXi Qa2.
Import QbRw QcW.
Theorem YcRc {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret :
mapped s ->Ybd s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yj t child 208=panSem.Word sp /\Yj t child 224=panSem.Word fp /\Yj t child 192=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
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
destruct(Yf0k entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New)as(child & -> & Gap & Ptr & Reg & Reserve & Arena).
destruct(YiP3 entry u msg fp sp len(ValWord child)Map Empty eq_refl Fp Sp Order Sep Room Len Fit New)as(actual & Eq & _ & _ & Smark & Fmark & Zero);injection Eq as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply(YcRe v z child parent kind msg ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(Position & Keep).
exists child;split;[exact Result|split;[exact Global|]];split;[|split];
[change(memory z(child+n2w 208)%w=panSem.Word sp)|change(memory z(child+n2w 224)%w=panSem.Word fp)|change(memory z(child+n2w 192)%w=panSem.Word(n2w 0))];
rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt sp);lia);lia.
Qed.
Theorem YiQb {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret :
mapped s ->Ybd s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yj t child 208=panSem.Word sp /\Yj t child 224=panSem.Word fp.
Proof.
intros Map Em Ev C K Msg Fp Sp O Sep Room Len Fit Gas Bank Run.
destruct(YcRc _ _ _ _ _ _ _ _ _ _ _ Map Em Ev C K Msg Fp Sp O Sep Room Len Fit Gas Bank Run)as(c & R & Active & S & Fm & _).
exists c;auto.
Qed.
End QZK.

Module QwQ.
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
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Definition Y9g:prog 64:=match Yh guestFn_frame_start with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Lemma YIT {F} (s t:state 64 F)rec ret:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(Y9g,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ ((memory t=memory s) \/
(Yj t rec 32=panSem.Word(n2w 1) /\forall a,a<>(rec+n2w 32)%w -> memory t a=memory s a)).
Proof.
intros Rec E;cbv[Y9g Yh guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|]in E;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))in E.
- lazymatch type of E with context[evaluate(?p,s)]=> destruct(evaluate(p,s))as[r u]eqn:Put end.
assert(NoneR:r=None).
{ destruct r as[out|];[injection E as -> _;lazymatch type of Put with evaluate(?p,_) = _ => exact(False_rect _(Yih p eq_refl _ _ _ Put))end|reflexivity]. }
subst r;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _ <-.
destruct(Ybi _ _ _ _ Put)as[_ G];split;[exact G|right].
destruct(YbE _ _ _ _ _ _(Ydy s _ rec 32 Rec) (eq_refl:eval s(panLang.Const(n2w 1))=_)Put)as(_ & Cell & Keep);auto.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;injection E as _ <-;auto.
Qed.
Import Qbq QHl Qjp Qbh QjL Qcc QBN QBM QHG.
Theorem YljP {F} (s t:state 64 F)ev rec tail ret:
YaK s ev rec tail ->Yi9 ev rec tail ->
evaluate(Y9g,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros(Ev & Cur & Ch)Place Run.
pose proof(proj1(Yag3 _ _ _ Place))as Room.
destruct Place as(_ & Gap & Anc).
destruct(YIT _ _ _ _ Cur Run)as(G & Effect).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory s a).
{ destruct Effect as[->|[_ Safe]];auto. }
assert(RecOff:forall i,List.In i YaWI -> (rec+n2w i)%w<>(rec+n2w 32)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
assert(Tail:YUg tail(fun a=>a<>(rec+n2w 32)%w)).
{ refine(YbeT _ _ _ _ Anc);intros a(_ & Bound) ->;rewrite Yq in Bound by lia;lia. }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
refine(Yo4 _ _ _ _ _ _ Ch _ Keep).
intros f[<-|I]i J;[exact(RecOff i J)|apply(proj2(Tail f I));destruct J as[<-|[<-|[<-|[<-|[]]]]];cbv[YasX List.In];tauto].
- change(YG7 t(ev,rec)+Ygp t tail<=YG7 s(ev,rec)+Ygp s tail).
rewrite(Y4E _ _ _ _ Tail Keep);unfold YG7;cbn[fst snd].
assert(Same:forall i,i<280 ->Ybh t ev i=Ybh s ev i).
{ intros i I;unfold Ybh,Yj;rewrite Keep;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]. }
rewrite !Same by lia.
assert(Bit:YgO t ev rec<=YgO s ev rec).
{ destruct Effect as[Mem|[Done _]];unfold YgO,Ybh,Yj;[rewrite Mem;lia|unfold Yj in Done;rewrite Done;apply N.le_0_l]. }
lia.
Qed.
End QwQ.

Module QdW.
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
Import Qag QgB QQ Qmo.
Import Qgg QcZ.
Definition prologue:=Yh guestFn_frame_prologue.
Definition Yug:=match prologue with Seq _(Dec _ _ _(Seq p _))=>p|_=>panLang.Skip end.
Definition YjT:=match prologue with Seq _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Definition YBV {F} (s:state 64 F)msg:=set_var(strlit "msg")(ValWord msg)s.






Lemma YUX {F} (s:state 64 F)ev msg:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->memaddrs s(ev+n2w 112)%w ->
Yj s ev 112=panSem.Word msg ->
eval s(Ya7(strlit "ev")112)=Some(ValWord msg).
Proof. exact(YeC s ev 112 msg). Qed.
Lemma YgrP {F} (s:state 64 F)msg:
memaddrs s(msg+n2w 136)%w ->Yj s msg 136=panSem.Word(n2w 0) ->
evaluate(Yug,YBV s msg)=(None,YBV s msg).
Proof.
intros Domain Cell;set(st:=YBV s msg).
assert(Read:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 136)eq_refl);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 136)%w))=Some(ValWord(n2w 0)));unfold Yj in Cell;rewrite Cell;reflexivity|contradiction]. }
assert(Guard:eval st(Cmp NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ change(match eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord(n2w 0:word 64)));rewrite Read;reflexivity. }
rewrite evaluate_eqn;cbn[Yug prologue Yh guestFn_frame_prologue body evaluate_body];unfold QU.increment in Guard;rewrite Guard.
change(evaluate(panLang.Skip,st)=(None,st));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem YeNi {F} (s t:state 64 F)ev msg r:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
memaddrs s(ev+n2w 112)%w ->Yj s ev 112=panSem.Word msg ->
memaddrs s(msg+n2w 136)%w ->Yj s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue,s)=(r,t) ->
exists last,evaluate(YjT,YBV s msg)=(r,last) /\Yx t=Yx last.
Proof.
intros Ev D Ptr T Zero E.
assert(Read:=YUX s ev msg Ev D Ptr).
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold Ya7,Yfl in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq Yug YjT,YBV s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(YgrP s msg T Zero)in E.
destruct(evaluate(YjT,YBV s msg))as[out last]eqn:Run;injection E as -> <-;exists last;auto.
Qed.

Lemma Ya44 {F} (s:state 64 F)e p:eval s e=Some(ValWord p) ->~memaddrs s p ->
eval s(panLang.Load One e)=None.
Proof. intros A Out;cbn[eval];rewrite A;cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[contradiction|reflexivity]. Qed.

Lemma Yaor {F} (s t:state 64 F)ev msg r :
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
memaddrs s(ev+n2w 112)%w /\memaddrs s(msg+n2w 136)%w.
Proof.
intros Ev Ptr E Good.
rewrite evaluate_eqn in E;cbn[prologue Yh guestFn_frame_prologue body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(classical_dec(memaddrs s(ev+n2w 112)%w))as[DP|Out].
2:{ pose proof(Ya44 s _ _(Ydy s _ _ 112 Ev)Out)as Bad;unfold Yfl in Bad;rewrite Bad in E;injection E as <- _;contradiction. }
split;[exact DP|].
pose proof(YUX s ev msg Ev DP Ptr)as Read;unfold Ya7,Yfl in Read;rewrite Read in E.
assert(Shape:bool_decide(One=shape_of(ValWord msg))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E.
change(match evaluate(Seq Yug YjT,YBV s msg)with
|(res,u)=>(res,set_locals(res_var(locals u)(strlit "msg",FLOOKUP(locals s)(strlit "msg")))u)end=(r,t))in E.
destruct(classical_dec(memaddrs s(msg+n2w 136)%w))as[DT|Out];[exact DT|].
set(st:=YBV s msg)in *.
pose proof(Ya44 st _ _(Ybc st(strlit "msg")msg(n2w 136)eq_refl)Out)as Bad.
assert(Err:evaluate(Yug,st)=(Some Error,st)).
{ rewrite evaluate_eqn;cbn[Yug prologue Yh guestFn_frame_prologue body evaluate_body].
unfold QU.increment in Bad.
lazymatch goal with |-context[eval st(Cmp NotEqual ?e ?z)]=>assert(Fail:eval st(Cmp NotEqual e z)=None)by(change(match eval st e with Some(Val(Word w))=>Some(ValWord(if word_cmp NotEqual w(n2w 0)then n2w 1 else n2w 0))|_=>None end=None :>option(panSem.v 64));rewrite Bad;reflexivity);rewrite Fail end;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Err in E;injection E as <- _;contradiction.
Qed.








Import QbF.
End QdW.

Module QAA.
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
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QwQ QdW QeO QaK Qac.
Definition Y6L:prog 64:=Call(Some(None,None)) (strlit "frame_exception") [Var Local(strlit "err")].
Theorem Ybe0 {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists(entry z before last:state 64 F),Yl entry=Yl s /\code entry=Yi /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\Yx before=Yx z) \/
(exists err(handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception(strlit "EvmErr")err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\Yl handler=Yl z /\code handler=Yi /\evaluate(Y6L,handler)=(None,before))) /\
evaluate(Y9g,before)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st)in B2 end.
cbn[evaluate_body extra.OPT_MMAP]in B2;unfold lookup_code in B2;cbn[set_var set_locals code]in B2.
assert(Fn:FLOOKUP Yi(strlit "frame_prologue")=Some([],(prologue,One)))by(vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0)in B2;[discriminate B2|].
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st)in B2 end.
destruct(evaluate(prologue,entry))as[r z]eqn:Run in B2.
destruct r as[res|];[destruct res|];try discriminate B2.
all:try(lazymatch type of B2 with context[if bool_decide(?tag=strlit "EvmErr")then _ else _] => destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2]end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k)in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[left;exists v;auto|auto]] ]end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st)in B2;change p with Y6L in B2 end.
destruct(evaluate(Y6L,handler))as[[o|]before]eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _(Yih Y6L eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[right|auto]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
End QAA.

Module QbK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ QT QbF QcW.
Open Scope N_scope.

Definition Yhq {F} (s:state 64 F)key:=exists w,FLOOKUP(globals s)key=Some(ValWord w).
Fixpoint declared_word key(prior:bool) (ds:list(decl 64)):=match ds with
| []=>prior
| panLang.Decl sh name _::tail=>declared_word key(if decide(key=name)then match sh with One=>true|_=>false end else prior)tail
| _::tail=>declared_word key prior tail end.
Lemma YZA {F} key ds(s t:state 64 F)prior:
(prior=true -> Yhq s key) ->evaluate_decls s ds=Some t ->declared_word key prior ds=true ->Yhq t key.
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E Quote.
- injection E as <-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_word]in Quote;
try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)eqn:Shape in E;[apply bool_decide_spec in Shape|discriminate E].
refine(IH _ _ _ E Quote);cbn[set_globals globals];unfold Yhq;cbn[set_globals globals].
destruct(decide _)as[->|Diff].
* rewrite Shape;intro OneShape.
destruct v as[[w]|fs|ty fs];try discriminate OneShape.
exists w;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Yes|No];[reflexivity|contradiction No;reflexivity].
* intro P;destruct(Before P)as[w W];exists w;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YsF {F} p(s t:state 64 F)r key:
Yhq s key -> evaluate(p,s)=(r,t) ->Yhq t key.
Proof. intros[old P]E;destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj E P))as([[w]|fs|nm fs] & G & Sh);try discriminate Sh;exists w;exact G. Qed.
Lemma Yqg {F} root(s t:state 64 F)p key:
reached root s p t ->Yhq s key ->Yhq t key.
Proof.
intros R B;induction R;[exact B|];destruct H;try exact IHR;
match goal with E:evaluate(_,?entry)=(_,?mid) |- _=> exact(YsF _ entry mid _ key IHR E)end.
Qed.
Example frame_word_declarations:List.forallb(fun key=>declared_word key false guestAst)
[strlit "evm_empty";strlit "cur_cont";strlit "ev";strlit "frame_mem_ptr";strlit "scratch_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeD input ctxt s0 k root p u key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached root(set_clock k s0)p u ->
List.In key[strlit "evm_empty";strlit "cur_cont";strlit "ev";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->
Yhq u key.
Proof.
intros D R Key;apply(Yqg _ _ _ _ key R);change(Yhq s0 key).
refine(YZA key guestAst _ s0 false _ D _);[discriminate|].
exact((proj1(List.forallb_forall _ _))frame_word_declarations key Key).
Qed.
End QbK.

Module Qs9.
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
Lemma YrG {F} (s t:state 64 F)ev rec tail:
Yx t=Yx s ->YaK s ev rec tail ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)=Ygp s((ev,rec)::tail).
Proof.
intros Eq(Ev & Cur & Ch).
pose proof(f_equal fst Eq)as M;change(memory t=memory s)in M.
pose proof(f_equal snd Eq)as G;change(globals t=globals s)in G.
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
apply(YaEM s t ev rec _(fun _=>True)Ch);[intros f H i In;exact I|intros;rewrite M;reflexivity].
- apply(Y4E s t _(fun _=>True));[intros f H;split;intros i In;exact I|intros;rewrite M;reflexivity].
Qed.
End Qs9.

Module Q6b.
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
Definition Ybzh:N:=200000000+2.




Import Qdx Qu6 QA7 Qrp.
End Q6b.
