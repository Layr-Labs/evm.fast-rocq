From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0007 ProofBatch0012 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0001 ProofBatch0010 ProofBatch0018 ProofBatch0011 ProofBatch0021 ProofBatch0023 ProofBatch0014 ProofBatch0022 ProofBatch0036 ProofBatch0019 ProofBatch0013 ProofBatch0035 ProofBatch0020 ProofBatch0025 ProofBatch0026 ProofBatch0029 ProofBatch0028 ProofBatch0032 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module QIu.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS.
Definition push_address:exp 64:=Op Add[Yba(strlit "ev")8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YbU8:prog 64:=match Yh guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition YbU9:prog 64:=match YbU8 with Seq _ p=>p|_=>panLang.Skip end.
Example push_tail_shape:YbU8=Seq(Store push_address(Var Local(strlit "v")))YbU9.
Proof. reflexivity. Qed.
Lemma YbUA {F} (s:state 64 F)base sp:
eval s(Yba(strlit "ev")8)=Some(ValWord base) ->Ya s(strlit "sp")sp ->
eval s push_address=Some(ValWord(base+n2w(32*w2n sp))%w).
Proof.
intros B Sp.
assert(P:eval s(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(sp*n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sp;reflexivity).
pose proof(QjK.YaL7 s _ _ _ _ B P)as Sum.
rewrite<-(n2w_w2n sp)in Sum at 1;rewrite word_mul_n2w,N.mul_comm in Sum;exact Sum.
Qed.
Theorem YbUB {F} (s t:state 64 F)ev rec tail base count sp r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->YbTz ev rec tail base count ->
Ya s(strlit "sp")sp ->w2n sp<count ->Yj s ev 8=panSem.Word base ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(YbU8,s)=(r,t) ->YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place Region Sp Less Base Width E.
assert(D:memaddrs s(ev+n2w 8)%w)by(apply(Ycf _ _ _ M(proj1 Place));vm_compute;congruence).
assert(A:=YbUA s base sp(YeI _ ev 8 base(proj1 Ch)D Base)Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;pose proof(proj1 Region);lia).
rewrite push_tail_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store push_address(Var Local(strlit "v")),s))as[o u]eqn:Put.
destruct(YbU0 s u ev rec tail base _ count(w2n sp)push_address(Var Local(strlit "v"))o Ch Region Less Addr A Width Put)as(Cu&W).
destruct o;[injection E as _<-;split;[exact Cu|lia]|].
set(cap:=Ygz s((ev,rec)::tail)).
assert(Q:cap_check YbSr[]YbU1 YbU9=true)by(vm_compute;reflexivity).
exact(YbSp ev rec tail cap YbSr YbU1 Place YbU2(YbSs _ _ _ _ Place)
_[]Q u t r(YQ _ _ _ _ Put M) (fun k In=>False_rect _ In) (conj Cu(N.eq_le_incl _ _ W))E).
Qed.
End QIu.

Module QaAT.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM.
Definition YbUC:prog 64:=Qgv.copy_call(Var Local(strlit "ns")) (Yba(strlit "ev")8)
(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]).
Definition YbUD:prog 64:=Seq YbUC(Seq(Store(Yfn(strlit "ev")8)(Var Local(strlit "ns")))
(Store(Yfn(strlit "ev")232)(Var Local(strlit "ncap")))).


Lemma YbUE ev rec tail base count:Yjf ev rec tail ->w2n base+32*count<=w2n rec ->
YbTz ev rec tail base count.
Proof.
intros Place Low;split;[pose proof(w2n_lt rec);lia|].
refine(Yayb _ _ _ _(YbTx _ _ _ _ Place(N.le_refl(w2n rec))));intros a A;right;lia.
Qed.
Lemma YbUF {F} (s:state 64 F)k w:Ya s k w ->
eval s(Panop Mul[Var Local k;panLang.Const(n2w 32)])=Some(ValWord(n2w(32*w2n w))).
Proof.
intros W;cbn[eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(w*n2w 32)%w)=Some(ValWord(n2w(32*w2n w)))).
rewrite<-(n2w_w2n w)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem YbUG {F} (s t:state 64 F)ev rec tail ns sp capacity:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->Ya s(strlit "ns")ns ->
Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n ns+32*w2n capacity<=w2n rec ->
evaluate(YbUD,s)=(None,t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail) /\
Yj t ev 8=panSem.Word ns/\Yj t ev 232=panSem.Word capacity/\locals t=locals s/\globals t=globals s.
Proof.
intros M Ch Place Ns Sp Cap Bigger Limit Low Run.
destruct(Ya4 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya4 _ _ _ _ Rest)as(v&Base&Size).
pose proof(proj1(Yayc _ _ _ Place))as Room.
destruct(Qgv.copy_call_range s u(Var Local(strlit "ns")) (Yba(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUF _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt rec);lia)Copy)as(Loc&Around).
pose proof(globals_check_sound _ YAF YbUC eq_refl s u _(proj1 M)Copy)as G.
pose proof(YbTx ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a A;apply Around;right;lia).
destruct Ch as(Ev&Cur&C).
assert(Cu:YaK u ev rec tail).
{ split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact(Yaxa _ _ _ _ _ _ C(fun f I=>proj2(Cells f I))Keep)]]. }
pose proof(Y6o s u _ _ Cells Keep)as W.
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbH _ _ _ _ _ _(Ydx u _ ev 8(proj1 Cu)) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&O1).
destruct(Ybj _ _ _ _ Base)as(Lv&Gv).
destruct(YbSd u v ev rec tail 8 Cu Place ltac:(lia)ltac:(cbn[YaxW List.In];intuition lia)Gv O1)as(Cv&W1).
assert(CapV:Ya v(strlit "ncap")capacity)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbH _ _ _ _ _ _(Ydx v _ ev 232(proj1 Cv)) (CapV:eval v(Var Local(strlit "ncap"))=Some(ValWord capacity))Size)as(_&NewCap&O2).
destruct(Ybj _ _ _ _ Size)as(Lt&Gt).
destruct(YbSd v t ev rec tail 232 Cv Place ltac:(lia)ltac:(cbn[YaxW List.In];intuition lia)Gt O2)as(Ct&W2).
split;[exact Ct|split;[lia|split;[unfold Yj;rewrite O2;[exact New|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|split;[exact NewCap|split;congruence]]]].
Qed.
End QaAT.

Module QRl.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD.
Definition YbUH:prog 64:=DecCall(strlit "ns")One(strlit "scratch_alloc")
[Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]]YbUD.
Lemma YbUI {F} key sh f es body(s t:state 64 F):
evaluate(DecCall key sh f es body,s)=(None,t) ->
exists vs b ls rt val u z,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\
evaluate(body,set_var key val(set_locals(locals s)u))=(None,z) /\ t=YcQ s z key.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[o|]u]eqn:B;[destruct o|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(body,_))as[r z]eqn:Run;injection E as -> <-.
exists vs,b,ls,rt,v,u,z;auto.
Qed.
Lemma YbUJ(lc:fmap mlstring(panSem.v 64))k v:
res_var(lc|+ (k,v)) (k,FLOOKUP lc k)=lc.
Proof. apply fmap_eq_flookup;intro x;rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence. Qed.
Import Qk4.
Definition YbUK {F} (s t:state 64 F)ev rec tail capacity:=
YaK t ev rec tail/\Ygz t((ev,rec)::tail)=Ygz s((ev,rec)::tail) /\
Yj t ev 232=panSem.Word capacity/\locals t=locals s/\
exists ns,Yj t ev 8=panSem.Word ns/\YbTz ev rec tail ns(w2n capacity) /\w2n ns+32*w2n capacity<=w2n rec/\child_arena t rec.
Theorem YbUL {F} (s t:state 64 F)ev rec tail sp capacity fp top:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(YbUH,s)=(None,t) ->YbUK s t ev rec tail capacity.
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below Bigger Limit E.
destruct(YbUI _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUF _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YyT bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yp4 bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
assert(Low:w2n ns+32*w2n capacity<=w2n rec)by lia.
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YQ _ _ _ _ B M).
destruct Ch as(Ev&Cur&C).
assert(Chx:YaK x ev rec tail).
{ split;[change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev|split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G,FLOOKUP_UPDATE;exact Cur|]].
apply(Yaxa s x ev rec _(fun _=>True)C);[intros f I i In;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a)Mem)]. }
assert(W:Ygz x((ev,rec)::tail)=Ygz s((ev,rec)::tail)).
{ apply(Y6o _ _ _(fun _=>True));[intros f In;split;intros i J;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a)Mem)]. }
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(YbUG x z ev rec tail ns sp capacity Map Chx Place eq_refl(proj1 K) (proj2 K)Bigger Limit Low Install)
as(Cz&Wz&Base&Capacity&Loc&Gz).
lazymatch goal with|-YbUK _ ?final _ _ _ _=>destruct(Yr7 z final _ _ _ eq_refl Cz)as(Cf&Wf)end.
split;[exact Cf|split;[lia|split;[exact Capacity|split]]].
- unfold YcQ;cbn[set_locals locals];rewrite Loc;apply YbUJ.
- exists ns;split;[exact Base|split;[exact(YbUE _ _ _ _ _ Place Low)|split;[exact Low|]]].
exists fp,ns;change(globals(YcQ s z(strlit "ns")))with(globals z);rewrite Gz;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption||lia.
Qed.
End QRl.

Module QI8.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu.
Lemma YbUM {F} k e b(s t:state 64 F)w r:
eval s e=Some(ValWord w) ->evaluate(Dec k One e b,s)=(r,t) ->
exists u,evaluate(b,set_var k(ValWord w)s)=(r,u) /\Yy t=Yy u.
Proof.
intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E.
assert(S:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite S in E.
destruct(evaluate(b,_))as[o u]eqn:B;injection E as -> <-;exists u;auto.
Qed.
Theorem YbUN {F} (s t:state 64 F)ev rec tail base capacity sp r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->YbTz ev rec tail base(w2n capacity) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Room Limit Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M(proj1 Place));destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp r(YeI s ev 16 sp(proj1 Ch) (D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u capacity r(YeI x ev 232 capacity(proj1 Ch) (D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
destruct(Yr7 s y ev rec tail eq_refl Ch)as(Cy&W).
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbUB y v ev rec tail base(w2n capacity)sp r M Cy Place Bank S Room Base Wid Body)as(Cv&Bound).
destruct(Yr7 v t ev rec tail(eq_trans Last End)Cv)as(Ct&Eq);split;[exact Ct|lia].
Qed.
End QI8.

Module QPs.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8.
Definition YbUO:prog 64:=If(Cmp Lower(panLang.Const(n2w 1024))(Var Local(strlit "ncap")))
(Assign Local(strlit "ncap")(panLang.Const(n2w 1024)))panLang.Skip.
Definition YbUP:prog 64:=Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq YbUO YbUH).
Definition Yy9(w:word 64):=N.min 1024(2*w2n w).
Lemma YbUQ {F} (s t:state 64 F)size:Ya s(strlit "ncap")(n2w size) ->size<dimword 64 ->
evaluate(YbUO,s)=(None,t) ->
t=(if 1024<?size then set_var(strlit "ncap")(ValWord(n2w 1024))s else s).
Proof.
intros K Bound E;rewrite evaluate_eqn in E;cbn[YbUO evaluate_body eval]in E;rewrite K in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 1024:word 64))with 1024 in E;rewrite w2n_n2w,N.mod_small in E by exact Bound.
destruct(1024<?size)eqn:C in*.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-;reflexivity|discriminate E].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
Lemma YbUR {F} (s t:state 64 F)ev rec tail sp cap fp top:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(YbUP,s)=(None,t) ->YbUK s t ev rec tail(n2w(Yy9 cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo O Below At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbUP evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbUO YbUH,x)with(o,u)=>(o,YcQ s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbUO YbUH,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya4 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbUQ x y size eq_refl Fit Clamp)as Y.
set(n:=Yy9 cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yy9;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yy y=Yy s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yy9;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
destruct(Yr7 s y _ _ _ Eq Ch)as(Cy&W).
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
destruct(YbUL y u ev rec tail sp(n2w n)fp top My Cy Place(proj1 Keys) (proj2 Keys)
ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)O Below ltac:(rewrite Ncap;unfold n,Yy9;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)
as(Cu&Wu&New&Lu&Base).
lazymatch goal with|-YbUK _ ?final _ _ _ _=>destruct(Yr7 u final _ _ _ eq_refl Cu)as(Cf&Wf)end.
split;[exact Cf|split;[lia|split;[exact New|split;[|exact Base]]]].
unfold YcQ;cbn[set_locals locals];rewrite Lu,Loc;apply YbUJ.
Qed.
End QPs.

Module QVu.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS.
Definition push_address:exp 64:=Op Add[Yba(strlit "ev")8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Import QIu.
Theorem YbUS {F} (s t:state 64 F)ev base sp cap ret:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->Ya s(strlit "sp")sp ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<w2n cap ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(YbU8,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word cap/\Yj t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Frame Ev B C Sp Gap Space Width R.
assert(Valid:memaddrs s(ev+n2w 8)%w)by(apply(Ycf _ _ _ M Frame);vm_compute;congruence).
assert(D:=YbUA s base sp(YeI _ ev 8 base Ev Valid B)Sp).
pose proof(w2n_lt ev)as EV.
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;lia).
rewrite push_tail_shape in R;destruct(YcO _ _ _ _ _ _ R)as(u&Put&Rest).
destruct(YLh push_address(Var Local(strlit "v"))s u None _ 32 D ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)Put)as[Gu Keep].
destruct(Ybj _ _ _ _ Put)as[Lu _].
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Su:Ya u(strlit "sp")sp)by(unfold Ya;rewrite Lu;exact Sp).
destruct(YcO _ _ _ _ _ _ Rest)as(z&Write&End).
assert(Plus:eval u(Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(sp+n2w 1)%w))by(apply Ybd;exact Su).
destruct(YbH u z _ _ _ _(Ydx u _ ev 16 Eu)Plus Write)as(_&Cell&Other).
destruct(Ybj _ _ _ _ Write)as(_&Gz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Room:w2n ev+280<=dimword 64)by(destruct Frame as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[exact(eq_trans Gz Gu)|split;[|split;[|exact Cell]]].
all:unfold Yj;change(memory(empty_locals z))with(memory z);rewrite Other;[rewrite Keep|];try assumption;
try solve[intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];
right;rewrite Addr;rewrite Yq by lia;lia.
Qed.
End QVu.

Module QpC.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK.
Definition YbUT:prog 64:=match Yh guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq test _))=>test|_=>panLang.Skip end.
Definition YbUU:prog 64:=match Yh guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Lemma YbUV {F} (s t:state 64 F)sp cap r:
Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
w2n sp=w2n cap ->w2n cap<1024 ->evaluate(YbUT,s)=(r,t) ->
evaluate(YbUP,s)=(r,t).
Proof.
intros S C At Small E;rewrite evaluate_eqn in E;cbn[YbUT Yh guestFn_stack_push body evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,At,N.ltb_irrefl in E;cbn[negb]in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
change(w2n(n2w 1024:word 64))with 1024 in E;apply N.ltb_lt in Small;rewrite Small in E;cbn[negb]in E.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Lemma YbUW {F} (s t:state 64 F)sp r:
Ya s(strlit "sp")sp ->w2n sp<1024 ->evaluate(YbUU,s)=(r,t) ->evaluate(YbU8,s)=(r,t).
Proof.
intros S Small E;rewrite evaluate_eqn in E;cbn[YbUU Yh guestFn_stack_push body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite S in E;cbn[ValWord word_cmp]in E.
destruct(bool_decide(sp=n2w 1024))eqn:Eq in E.
{ apply bool_decide_spec in Eq;subst sp;change(1024<1024)in Small;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Import QVu Qk4.
Theorem YbUX {F} (s t:state 64 F)ev rec tail sp cap fp top ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail) /\
exists base,YbTz ev rec tail base(Yy9 cap) /\w2n base+32*Yy9 cap<=w2n ev/\child_arena t rec/\
Yj t ev 8=panSem.Word base/\Yj t ev 16=panSem.Word(sp+n2w 1)%w/\Yj t ev 232=panSem.Word(n2w(Yy9 cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M(proj1 Place));destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp _(YeI s ev 16 sp(proj1 Ch) (D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u cap _(YeI x ev 232 cap(proj1 Ch) (D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUT YbUU,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUT,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbUV y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yio YbUP eq_refl y v _ R). }
rename Body into After.
destruct(Yr7 s y _ _ _ eq_refl Ch)as(Cy&W).
destruct(YbUR y mid ev rec tail sp cap fp top M Cy Place(proj1 K) (proj2 K)Hi Lo Ordered Below At Range(YbUV y mid sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test))as(Cm&WM&New&Loc&ns&Base&Bank&BelowRec&Arena).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbUW mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Sz:w2n(n2w(Yy9 cap):word 64)=Yy9 cap).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yy9;change(dimword 64)with 18446744073709551616;lia]. }
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbUB mid v ev rec tail ns _ sp _(YQ _ _ _ _ Test(M:mapped y))Cm Place Bank Sm ltac:(rewrite Sz;unfold Yy9;lia)Base Wid Tail)as(Cv&Bound).
assert(Gap:w2n ns+32*w2n(n2w(Yy9 cap):word 64)<=w2n ev)by(destruct Place as(_&RR&_);lia).
destruct(YbUS mid v ev ns sp(n2w(Yy9 cap))ret(YQ _ _ _ _ Test(M:mapped y))
(proj1 Place) (proj1 Cm)Base New Sm Gap ltac:(rewrite Sz;unfold Yy9;lia)Wid Tail)as(Gv&Bv&Capv&Height).
pose proof(eq_trans Last End)as Mt;injection Mt as Mem Gl.
destruct(Yr7 v t _ _ _(eq_trans Last End)Cv)as(Ct&Eq);split;[exact Ct|split;[lia|]].
exists ns;rewrite Sz in Bank,Gap;split;[exact Bank|split;[exact Gap|split;[unfold child_arena in*;rewrite Gl,Gv;exact Arena|]]].
unfold Yj in*;rewrite Mem;auto.
Qed.
Theorem YbUY {F} (s t:state 64 F)ev rec tail sp cap fp top ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
destruct(YbUX s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E)as(Ct&Bound&_);auto.
Qed.
End QpC.

Module QkD.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8.
Theorem YbUZ {F} (s t:state 64 F)ev sp capacity r:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->
1024<=w2n capacity ->w2n capacity<=w2n sp ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->
(r=Some(Exception(strlit "EvmErr")(ValWord(n2w 3))) \/r=Some Error) /\Yy t=Yy s.
Proof.
intros M Frame Ev Sp Cap Limit Full E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp r(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u capacity r(YeI x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=false)by(apply N.ltb_ge;exact Full);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
change(w2n(n2w 1024:word 64))with 1024 in Body.
assert(K:(w2n capacity<?1024)=false)by(apply N.ltb_ge;exact Limit);rewrite K in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Raise _ _))in Body;cbn[evaluate_body eval]in Body.
destruct(FLOOKUP _ _)in Body;[destruct(_&&_)%bool in Body|];injection Body as<- <-;split;[auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)].
Qed.
End QkD.

Module QaAU.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QpC QkD.
Theorem YbUa {F} (s t:state 64 F)ev rec tail base sp cap fp top ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
YbTz ev rec tail base(w2n cap) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width E.
destruct(N.lt_ge_cases(w2n sp) (w2n cap))as[Room|Full].
- exact(YbUN s t ev rec tail base cap sp _ M Ch Place Bank Base Sp Cap Room(proj2 Range)Width E).
- destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Limit].
+exact(YbUY s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below ltac:(lia)ltac:(lia)Width E).
+destruct(YbUZ s t ev sp cap _ M(proj1 Place) (proj1 Ch)Sp Cap Limit Full E)as([H|H] &_);discriminate H.
Qed.
End QaAU.

Module QaAV.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QY6 QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Avoid.
Variable tag:mlstring.
Variable calls:funname->bool.
Fixpoint avoids_exception(p:prog 64):bool:=
match p with
|Seq x y|If _ x y=>avoids_exception x&&avoids_exception y
|Dec _ _ _ q=>avoids_exception q
|DecCall _ _ f _ q=>calls f&&avoids_exception q
|Call(Some(None,None))f _=>calls f
|Raise label _=>bool_decide(label<>tag)
|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Definition YRF {F} p:=forall(s t:state 64 F)err,code s=Yi ->
evaluate(p,s)<>(Some(Exception tag err),t).
Hypothesis contracts:forall {F} f(vs:list(panSem.v 64))b ls rt,calls f=true ->
lookup_code Yi f vs=Some(b,(ls,rt)) ->@YRF F b.
Lemma YL5 {F} p:avoids_exception p=true ->@YRF F p.
Proof.
induction p;cbn[avoids_exception];intros Q st t err C E;
try solve[exact(YbNa(_,st)Q tag err t E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:R;injection E as ->_;eapply(IHp Q);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:R.
+injection E as -> <-;exact(IHp1 A _ _ _ C R).
+exact(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ R)C)E).
- apply Bool.andb_true_iff in Q as[A B];destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 B _ _ _ C E)].
- destruct o as[[[[k name]|] [h|]]|];try discriminate Q.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
+destruct(negb _);discriminate E.
+injection E as -> -> <-;eapply(contracts _ _ _ _ _ Q L);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as[A B];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
+destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:T;injection E as ->_;eapply(IHp B);[|exact T];exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
+injection E as -> -> <-;eapply(contracts _ _ _ _ _ A L);[|exact R];exact C.
- case_evals E;repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
- apply bool_decide_spec in Q;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_&&_)%bool;[injection E as Eq _ _;contradiction|discriminate E].
- case_evals E;unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Avoid.
End QaAV.

Module QaAW.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QY6 QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAV QPs Qim.
Lemma YbUb {F}:@YRF(strlit "EvmErr")F(Yh guestFn_trap_with).
Proof.
apply(YL5 _(fun _=>false));[intros F0 f vs b ls rt H L;discriminate H|vm_compute;reflexivity].
Qed.
Lemma YbUc {F}:@YRF(strlit "EvmErr")F(Yh guestFn_scratch_alloc).
Proof.
apply(YL5 _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L;rewrite YMR in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbUb|discriminate L].
- vm_compute;reflexivity.
Qed.
Theorem YbUd {F}:@YRF(strlit "EvmErr")F YbUP.
Proof.
apply(YL5 _(fun f=>(bool_decide(f=strlit "scratch_alloc") ||bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+rewrite YzF in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbUc|discriminate L].
+rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t err _;exact(YbNb s t _ err).
- vm_compute;reflexivity.
Qed.
End QaAW.

Module Qgl.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QpC QaAW QY6 QkD.
Lemma YbUe {F} (s:state 64 F)sp cap:
Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->w2n sp<w2n cap ->
evaluate(YbUT,s)=(None,s).
Proof.
intros S C Room;rewrite evaluate_eqn;cbn[YbUT Yh guestFn_stack_push body evaluate_body eval];rewrite S,C;cbn[ValWord word_cmp];rewrite word_lo_w2n;apply N.ltb_lt in Room;rewrite Room;cbn[negb].
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Theorem YO3 {F} (s t:state 64 F)ev sp cap err:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->w2n cap<=1024 ->
evaluate(Yh guestFn_stack_push,s)=(Some(Exception(strlit "EvmErr")err),t) ->
w2n sp=1024/\ err=ValWord(n2w 3) /\ Yy t=Yy s.
Proof.
intros M Frame Ev Sp Cap Height Limit E.
destruct(N.eq_dec(w2n sp)1024)as[Full|Below].
{ destruct(YbUZ s t ev sp cap _ M Frame Ev Sp Cap ltac:(lia)ltac:(lia)E)as([H|H] &Mem);[injection H as ->;auto|discriminate H]. }
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycf _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUM _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUM _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUT YbUU,y)=(Some(Exception(strlit "EvmErr")err),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUT,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|At].
- rewrite(YbUe y sp cap(proj1 K) (proj2 K)Room)in Test;discriminate Test.
- exfalso;exact(YbUd y v err(proj1 M) (YbUV y v sp cap _(proj1 K) (proj2 K)ltac:(lia)ltac:(lia)Test)). }
assert(Sm:Ya mid(strlit "sp")sp).
{ unfold Ya;rewrite(Ybk(strlit "sp")YbUT eq_refl y mid None Test I);apply K. }
exfalso;exact(YbNa(YbU8,mid)eq_refl _ err v(YbUW mid v sp _ Sm ltac:(lia)Body)).
Qed.
End Qgl.

Module QaAX.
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
Import QNk Qll Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QaAM Qa9U Qbn QxS Qa57 Qtw Qgw Qc0 QaAS QVz Qag QcD Qd9.
Lemma YbUf {F} k sh f es q b ls rt(s t:state 64 F)vs tag err:
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(DecCall k sh f es q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\Yy t=Yy u) \/
(exists v u z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_var k v(set_locals(locals s)u))=(Some(Exception tag err),z) /\Yy t=Yy z).
Proof.
intros A L E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:Run;[destruct res|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[r z]eqn:Body;injection E as -> <-.
right;exists v,u,z;auto.
- injection E as -> -> <-;left;exists u;auto.
Qed.
Lemma YbUg {F} f w b ls rt q(s t:state 64 F)tag err:
lookup_code(code s)f[ValWord w]=Some(b,(ls,rt)) ->
evaluate(YaTD f w q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\Yy t=Yy u) \/
(exists v u,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_locals(locals s)u)=(Some(Exception tag err),t)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[YaTD evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP eval option.OPTION_BIND]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|right;exists v,u;auto].
- injection E as -> -> <-;left;exists u;auto.
Qed.
End QaAX.

Module QjR.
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
Import QNk Qll Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QaAM Qa9U Qbn QxS Qa57 Qtw Qgw Qc0 QaAS QVz Qag QcD Qd9.
Lemma YOG {F} (s t:state 64 F)tag err:
code s=Yi ->evaluate(Yh guestFn_stack_pop,s)=(Some(Exception tag err),t) ->Yy t=Yy s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yh guestFn_stack_pop body evaluate_body]in E.
destruct(eval s _)as[v|]in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run;
[injection Run as -> <-;exact(Yf5 _ Yg5 guard eq_refl entry v1 _ C Guard)|]end.
exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run;
[injection Run as -> <-;exact(YbNB a e st _ _ _ Put)|]end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(_<=?_)in Run|];discriminate Run.
Qed.
Lemma YbUh {F} (s t:state 64 F)ev rec tail ret:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->Yhd t ev rec=Yhd s ev rec.
Proof.
intros M Ch Place Run;destruct(Yj s ev 16)as[sp]eqn:R.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycf _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YEq s t ev sp ret(proj1 Ch) (YeI _ ev 16 sp(proj1 Ch)D R)Run)as(_&_&Keep).
destruct(Yayc _ _ _ Place)as(Room&Head&_).
unfold Yhd,Ybi,Yj.
rewrite(Keep(rec+n2w 32)%w(YTL ev _ 16(Head 32 ltac:(cbv[YaxV List.In];tauto))Room ltac:(lia))).
rewrite(Keep(ev+n2w 104)%w);[reflexivity|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
End QjR.

Module QaAY.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QaAS QaAX QjR.
Definition YbUi {F} (s t:state 64 F)ev rec tail:=
YaK t ev rec tail/\Ygz t((ev,rec)::tail)+Yhd s ev rec<=Ygz s((ev,rec)::tail)+Yhd t ev rec.
Lemma YbUj {F} (s t:state 64 F)ev rec tail:Yy t=Yy s ->YaK s ev rec tail ->YbUi s t ev rec tail.
Proof.
intros Eq Ch;destruct(Yr7 _ _ _ _ _ Eq Ch)as(Ct&W).
pose proof(f_equal fst Eq)as Mem;change(memory t=memory s)in Mem.
assert(Bit:Yhd t ev rec=Yhd s ev rec)by(unfold Yhd,Ybi,Yj;rewrite Mem;reflexivity).
split;[exact Ct|lia].
Qed.
Lemma YbUk {F} p w:paid_body p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail tag err,
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
evaluate(p,s)=(Some(Exception tag err),t) ->YbUi s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail tag err M Ch Place Run;try discriminate Q.
- change(YbU6(Seq p1 p2)=Some w)in Q;unfold YbU6 in Q.
destruct(YaTE(Seq p1 p2))as[[[amount q]Shape]|]eqn:S in Q;[|discriminate Q].
destruct(cap_check YbU3[]YbU1 q)eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;assert(L:=YaTF w);rewrite<-(proj1 M)in L.
destruct(YbUg _ _ _ _ _ _ start fin tag err L Run)as[(u&Failed&End)|(v&u&Pay&Rest)].
+lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(YbNC st u tag err(proj1 M)Failed)as Same end.
exact(YbUj start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pay with evaluate(_,?st)=_=>destruct(Yr7 start st _ _ _ eq_refl Ch)as(Cs&W);
destruct(YbNA st u ev rec tail w v M Cs Place eq_refl Pay)as(Cu&Debit)end.
set(cap:=Ygz u((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(YbSp ev rec tail cap YbU3 YbU1 Place YbU2(YbU4 _ _ _ _ Place)_[]Check st fin _(YQ _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (YbSj _ _ _ _ u st eq_refl(conj Cu(N.le_refl cap)))Rest)as(Cf&End)end.
unfold cap in End;assert(B:Yhd start ev rec<=1)by(unfold Yhd;destruct(_&&_)%bool;lia).
split;[exact Cf|lia].
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then paid_body p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yh guestFn_stack_pop,(FEMPTY,YbTu))).
{ unfold lookup_code;rewrite(proj1 M),YE2;match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YbUf _ _ _[]_ _ _ _ start fin[]tag err eq_refl L Run)as[(u&Bad&End)|(v&u&z&Pop&Body&End)].
+lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YOG st u tag err(proj1 M)Bad)as Same end.
exact(YbUj start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Yr7 start st _ _ _ eq_refl Ch)as(Cs&W);
destruct(YbU5 st u ev rec tail v M Cs Place Pop)as(Cu&EqW);
pose proof(YbUh st u ev rec tail v M Cs Place Pop)as Bit;
change(Yhd st ev rec)with(Yhd start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Yr7 u st _ _ _ eq_refl Cu)as(Ce&Enter);
destruct(IHp Q Pos st z ev rec tail tag err(YQ _ _ _ _ Pop M)Ce Place Body)as(Cz&Paid);
change(Yhd st ev rec)with(Yhd u ev rec)in Paid end.
destruct(YbUj z fin ev rec tail End Cz)as(Cf&Final).
split;[exact Cf|lia].
Qed.
End QaAY.

Module QaAZ.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QTe QaG QY QiG QbD QdU QbF.
Section KeptOffset.
Variable i:N.
Definition release_slot(e a:word 64):=w2n e+280<=dimword 64/\ i<280/\ a=(e+n2w i)%w.
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros(Room&Small& ->);rewrite Yq by lia;lia. Qed.
Definition tail_keeps_marks {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280/\w2n off<>i) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(YtD _ _ _ _ Store)as(v&V).
destruct(YawW _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybj _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YQ _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybh;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;destruct Sep as(Room&Small& ->);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;subst off;destruct Off as[_ Diff];apply Diff;rewrite w2n_n2w;apply N.mod_small;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:
k<>strlit "e" ->@YawR F f args ->@tail_keeps_marks F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty(slot_above _ _ Sep)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YQ _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ymh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition YbUl:=i=8 \/i=16 \/i=232 \/i=128.
Theorem YbUm {F}:YbUl ->@tail_keeps_marks F[strlit "msg"]after_bitmap.
Proof.
unfold YbUl;intro Protected.
apply(bind_mark_field_tail _(strlit "logs")_ _ _ ltac:(discriminate) (@YawT F)).
do 3(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "del")_ _ _ ltac:(discriminate) (@YawU F)).
do 3(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto|].
apply(assign_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
do 4(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YK1 in Run;subst;reflexivity.
Qed.
End KeptOffset.
End QaAZ.

Module QaAa.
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
Import QNk Qll QFo QvU QQ Qa5s Qa64 QaAZ.
Theorem YbUn {F} (s t:state 64 F)e msg sm fm ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "mem_mark")fm ->Yj s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(YavS,s)=(Some(panSem.Return ret),t) ->
exists u last,Yj u e 208=panSem.Word sm/\Yj u e 224=panSem.Word fm/\
(forall i,YbUl i ->Yj u e i=Yj s e i) /\(mapped s ->mapped u) /\Ya u(strlit "e")e/\Ya u(strlit "msg")msg/\YavU s u/\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=YcQ s last(strlit "mem") /\evaluate(Y0u,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YavQ in Call;[|exact C];destruct Call as(p&q& -> &Prev&M&Gl&sp&High&Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "mem")p)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0&Sr0&Mk&Mp).
destruct(YcO _ _ _ _ _ _ Body)as(v&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lv Gv].
destruct(YbH entry v _(local_arg "mem_mark")_ fm(Ybd _ _ _(n2w 224)De0)Mk Put)as(_&W224&Ov).
assert(Dev:Ya v(strlit "e")e/\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev&Pv).
destruct(YavT 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w&Lw&Gw&Ow&T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YavT 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y&Ly&Gy&Oy&T3).
assert(Keys:Ya y(strlit "e")e/\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(YavE,y)=(Some(panSem.Return ret),last))in T3;rewrite YavG in T3.
destruct(YavD YavF Y0u y last e msg ret DeY SrY T3)as(u&Lu&Gu&Mu&Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:Yj y e 208=panSem.Word sm).
{ unfold Yj in*;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:Yj y e 224=panSem.Word fm).
{ unfold Yj;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/YbUl j ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;unfold YbUl in J;rewrite Mu;apply Yayf;intros d i In.
cbn[YavF List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as<- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail)as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Ld;split;congruence. }
assert(Change:YavU s u)by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w)by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,Yayf.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a)M).
- intros d i In;cbn[YavF List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as<- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold Ya;rewrite Lu;assumption].
- unfold Yj;rewrite K by auto;exact C208.
- unfold Yj;rewrite K by auto;exact C224.
- intros i In;unfold Yj;rewrite K by auto;unfold YbUl in In;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m(e+n2w i)%w)M).
Qed.
End QaAa.

Module QaAb.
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
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QTe.
Definition YbUo {F} p:=forall(s t:state 64 F)fp ceiling ret,
mapped s ->scratch_below s fp ceiling ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp ceiling.
Lemma YbUp {F} a v p:@YbUo F p ->@YbUo F(Seq(Store a v)p).
Proof.
intros Safe s t fp ceiling ret M A Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybj _ _ _ _ Put)as[_ G];apply(Safe u t fp ceiling ret(YQ _ _ _ _ Put M));[unfold scratch_below;rewrite G;exact A|exact Tail].
Qed.
Lemma YbUq {F} key shape f args p:@Yaw6 F f args ->@YbUo F p ->
@YbUo F(DecCall key shape f args p).
Proof.
intros Call Safe s t fp ceiling ret M A Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
destruct(Call s u vs pc ls sh fp ceiling ceiling v M A(N.le_refl _)V L B)as[Au _].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Safe st last fp ceiling ret(YQ _ _ _ _ B M)Au Tail)end.
Qed.
Lemma YbUr {F} k args tail: @YbUo F tail ->
@YbUo F(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Safe s t fp e ret M A Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(Ymh p eq_refl _ _ _ Call). }
assert(Eq:Yy u=Yy s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as<-.
rewrite(proj1 M)in L;exact(YaEx _ _(@Yg5 F)_ YawA _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
exact(Safe u t fp e ret(YQ _ _ _ _ Call M)Au Run).
Qed.
Theorem YbUs {F}:@YbUo F after_bitmap.
Proof.
apply(YbUq _ _ _ _ _(@Yaw8 F));do 3 apply YbUp.
apply(YbUq _ _ _ _ _(@Yaw9 F));do 3 apply YbUp.
apply(YbUq _ _ _ _ _(@YawB F _));apply YbUp;apply YbUr;do 4 apply YbUp.
intros s t fp ceiling ret M A R;apply YK1 in R;subst;exact A.
Qed.
End QaAb.

Module QaAc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QU QQ Qa3R Qa3S Qa5r Qa5t QcK Qa5u Qdt Qaw QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbUt {F}(s t:state 64 F)len pc r:mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->
evaluate(YagT,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->
r=None/\w2n len<=w2n pc+33*Yagj s.
Proof.
remember(Yagj s)as rank eqn:R;revert s pc R.
induction rank as[k IH]using(well_founded_induction N.lt_wf_0);intros s pc R M P N Run Flow.
change(evaluate(While Yagn YQy,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Yagn)as[[[flag]| | ]|]eqn:G;try solve[injection Run as<- <-;destruct Flow as[H|[v H]];discriminate H].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ apply bool_decide_spec in Z;subst flag;injection Run as<- <-;split;[reflexivity|].
cbn[Yagn eval]in G;rewrite P,N in G;change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0);[injection Run as<- <-;destruct Flow as[H|[v H]];discriminate H|].
destruct(evaluate(YQy,dec_clock s))as[[exit|]u]eqn:E.
{ pose proof(Yio YQy eq_refl _ _ _ E)as F0.
destruct exit;try contradiction;injection Run as<- <-;destruct Flow as[H|[returned H]];discriminate H. }
pose proof(Yagk(dec_clock s)u M E)as Drop.
change(Yagj u<Yagj s)in Drop.
destruct(YavK(dec_clock s)u pc P E)as(d&Width&Next).
pose proof(YoX(strlit "n")YQy 0 eq_refl(dec_clock s)len N)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
destruct(IH(Yagj u)ltac:(lia)u(pc+d)%w eq_refl(YQ _ _ _ _ E M)Next Same Run Flow)as(Done&Bound).
split;[exact Done|];unfold word_add in Bound;rewrite w2n_n2w in Bound.
pose proof(N.mod_le(w2n pc+w2n d)(dimword 64)ltac:(discriminate));lia.
Qed.
Theorem YbUu {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M N Run;rewrite Yavb in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&u&last&_&_&Alloc&Body& ->).
pose proof(YQ _ _ _ _ Alloc M)as Mu.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Ne:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yql _ _ _ entry last _ Body)as(args&b&lc&rt&value&z&_&_&Clear&Scan).
pose proof(YQ _ _ _ _ Clear(Mu:mapped(set_locals lc(dec_clock entry))))as Mz.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init&end_& [= <-] &Loop& ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(P:Ya start(strlit "pc")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Len:Ya start(strlit "n")len)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
change(evaluate(Seq YagT YavZ,start)=(Some(panSem.Return ret),end_))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(YagT,start))as[r mid]eqn:E.
assert(Flow:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Loop as ->_;right;eauto|auto]. }
destruct(YbUt start mid len(n2w 0)r Mz P Len E Flow)as(_&Bound).
assert(K:Yagj start<=heapEnd)by(unfold Yagj;destruct(eval start Yagi)as[[[w]| | ]|];lia).
change(w2n(n2w 0:word 64))with 0 in Bound;change heapEnd with 33806089704 in K;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QbD QJ.
Lemma YbUv {F}(s t:state 64 F)xs b ls sh v:mapped s ->
QJ.entry_call s(strlit "compute_jumpdests")xs b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists len,b=Yh guestFn_compute_jumpdests/\ Ya(set_locals ls(dec_clock s))(strlit "n")len/\ w2n len+63<dimword 64.
Proof.
intros M(vs&_&Look&_)Run;unfold lookup_code in Look;rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
rewrite Fn in Look;destruct(_&&_)%bool eqn:Ok;[|discriminate Look].
apply andb_true_iff in Ok as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|k a ks vs' A Tail];subst;inversion Tail as[|k' n ks' rest Sh End_];subst;inversion End_;subst.
destruct(Ye9 n(eq_sym Sh))as[len ->];injection Look as<- <- <-.
assert(N:Ya(set_locals(FUPDATE_LIST FEMPTY[(strlit "code",a);(strlit "n",ValWord len)]) (dec_clock s))(strlit "n")len)by reflexivity.
exists len;split;[reflexivity|split;[exact N|eapply YbUu;[|exact N|exact Run];exact M]].
Qed.
End QaAc.

Module QaAd.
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
Import QNk Qll QFo QvU Qa5u Qa5r Qa5t.
Definition after_bitmap:=match Y0u with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ Qa65 QbF QTe QaAZ QaAb QaAc.
Theorem YbUw {F} (s t:state 64 F)e msg fp sp ret:
mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp/\ forall i,YbUl i ->Yj t e i=Yj s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybd s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbUu entry z len rv Map eq_refl Call)as Fit.
destruct(Y2z entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH next u _(local_arg "jd")_ bm(Ybd next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia. }
assert(Em:Ybh u).
{ destruct Empty as[v V];exists v;rewrite Gu;change(globals next)with(globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact En).
assert(K:word_locals[strlit "msg"]u)by(intros k[<-|[]];exists msg;unfold Ya;rewrite Lu;exact Mn).
assert(MapU:mapped u)by(exact(YQ _ _ _ _ Put(YQ _ _ _ _ Call Map:mapped next))).
split.
{ assert(Ceiling:scratch_below u fp sp).
{ exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia. }
exact(YbUs u last fp sp ret MapU Ceiling End). }
intros i I;assert(Small:i<280/\ i<>80)by(unfold YbUl in I;lia).
assert(Slot:QaAZ.release_slot i e(e+n2w i)%w)by(repeat split;try lia).
unfold Yj;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(YbUm i I u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QaAd.

Module QaAe.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa64 Qa66 QbF Qa67 Qa5o Qa5n QaAa QaAd QaAZ.
Lemma fresh_frame_zero_words {F} (s z:state 64 F)base pc ls sh value:
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YauV z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,YWj in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
refine(Yaug 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YbUx {F} (s t:state 64 F)e msg sm fm ret:
mapped s ->Ybh s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(YaMc,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e/\child_arena t base/\Yj t e 8=panSem.Word base/\Yj t e 16=panSem.Word(n2w 0) /\Yj t e 232=panSem.Word(n2w 32) /\Yj t e 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y4L s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzF in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YyT(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yp4(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\
Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YcO _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybj _ _ _ _ Put)as[Lx Gx].
destruct(YbH entry x _(local_arg "stack_mark")_ sm(Ybd _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcO _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybj _ _ _ _ Put8)as(Ly&Gy).
destruct(YbH x y _(local_arg "stk")_ stack(Ybd _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcO _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybj _ _ _ _ Put232)as(Lw&Gw).
destruct(YbH y w _(panLang.Const(n2w 32))_(n2w 32) (Ybd _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(YawL _ _ _ _ Tail(YQ _ _ _ _ E Map))).
destruct(YbUn _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as(u&last&R208&R224&Keep&MapU&Eu&Mu& (q&sp&Gu&Spw&Order) &Out& -> &End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as(f&p&Fp&Sp&Ord&Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as<-;injection Low as<-;specialize(Cap Ord);change(w2n stack+1024<=w2n p)in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as(oldfp&oldsp&Gfp&Gsp&Ordered&Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as<-;rewrite Gz,Gfp in Low;injection Low as<-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z|+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as<-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:Ybh u).
{ destruct Empty as[v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;exact V0. }
destruct Au as(lowF&hiF&Fptr&Sptr&Ord&Bound).
assert(W16:Yj w e 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yj w e 128=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YbUw _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yj last e 8=panSem.Word stack/\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0)).
rewrite !K,!Keep by(unfold YbUl;auto).
repeat split;[unfold Yj;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
End QaAe.

Module QV9.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa68 QbF QaAe QbZ.
Lemma YbUy {F}(s t:state 64 F)name key pc ls sh ret:
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name[]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s/\code t=code s/\FLOOKUP(globals s)key=Some ret.
Proof.
intros Fn Lookup Run;unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval set_locals globals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)key)as[v|]eqn:Value in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate Run].
Qed.
Theorem YbUz {F} (s t:state 64 F)msg ret:
mapped s ->Ybh s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child/\w2n child+280<=dimword 64/\w2n fp<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child/\child_arena t base/\Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;destruct(YbUy _ _ _ _ _ _ _ _ SM Look M)as(Gu&Cu&Smark).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m' &v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YbUy mid _ _ _ _ _ _ _ FM Look' M')as(Gv&Cv&Fmark).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzF in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyT(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp&fp&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as<-;injection Smark as<-.
set(e:=Yp4(n2w 280)sp)in*;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(YYc _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
assert(Ma:mapped entry)by(exact(YawL _ _ _ _ Rest(YQ _ _ _ _ E Map))).
assert(Em:Ybh entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:YdS e).
{ apply YkJ.
- exact(YbPX _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbPX _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(YbUx entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base&Limit&FinalArena&Slot&Height&Cap&Output).
pose proof(proj1 Cells)as End;exists fp,sp,e,base;repeat split;assumption||reflexivity.
Qed.
End QV9.

Module QaAf.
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

Import QcZ QX0 Qk4 QQ Qnu QQt QFo Qdt Qgp Qr4.
Theorem YbV0 {F} (s t:state 64 F)child parent kind msg ceiling ret:
code s=Yi ->child_arena s ceiling ->Yqb s ->
Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(YaMh,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n ceiling/\child_arena t rec) /\
(forall a,w2n ceiling<=w2n a ->memory t a=memory s a).
Proof.
intros C(fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&OrderedRec&Room& -> &Mem&Gl).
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
split;[exists rec;split;[exact Cur|split;[lia|]]|intros a Above].
{ assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)(eq_trans Cu C))).
exists fp,rec;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord rec) /\ w2n fp<=w2n rec<=w2n rec).
rewrite(Yaz5(strlit "frame_mem_ptr")YaXX eq_refl entry z _ Ce Finish),(Yaz5(strlit "scratch_ptr")YaXX eq_refl entry z _ Ce Finish).
change(globals entry)with(globals w);rewrite Gw;change(globals v)with(globals u);rewrite Gl,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption||lia. }
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.
End QaAf.

Module QxW.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa68 QbF Qnu Qgp QX0 Qa3 Qa69 QcZ QV9 QaAf.
Theorem YbV1 {F} (s t:state 64 F)parent kind msg ret:
mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists fp sp child rec base,FLOOKUP(globals s)YAf=Some(ValWord fp) /\FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec/\w2n rec+104<=w2n base/\w2n base+1024<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg E.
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
destruct(YbUz entry u msg val Map Empty eq_refl New)as(fp&sp&child&base&Fp&Sp& -> &Room&Low&Gap&Size&Arena&Base&Height&Cap&Output).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base/\child_arena z ptr) /\ (forall a,w2n base<=w2n a ->memory z a=memory u a)).
{ apply(YbV0 v z child parent kind msg base ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Below&NewArena) &Keep).
exists fp,sp,child,ptr,base;split;[exact Fp|split;[exact Sp|]];repeat first[exact Result|exact Global|exact Cur|exact NewArena|exact Below|exact Size|exact Gap|split].
all:lazymatch goal with|-Yj _ ?c ?i= ?rhs=>change(memory z(c+n2w i)%w=rhs)end;rewrite Keep;try assumption;rewrite Yq by lia;lia.
Qed.
Theorem YbV2 {F} (s t:state 64 F)parent kind msg fp sp len ret:
mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec/\w2n rec+104<=w2n base/\w2n base+1024<=w2n child/\w2n child+280<=w2n sp/\
Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32).
Proof.
intros M Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Run.
destruct(YbV1 s t parent kind msg ret M Empty Ev Cont K Msg Run)
as(f&p&child&rec&base&F0&S0&R&Current&Active&Arena&Below&Bank&End&Ptr&Height&Cap&_).
rewrite Fp in F0;injection F0 as<-;rewrite Sp in S0;injection S0 as<-;specialize(End Order).
exists child,rec,base;repeat first[assumption|split].
Qed.
End QxW.

Module QaAg.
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

Import Qqi Qdd QdL.
Lemma YbV3 ev rec tail base count:
Yjf ev rec tail ->YVG tail(fun a=>w2n ev<=w2n a) ->
w2n base+32*count<=w2n ev ->
(w2n base+32*count<=w2n rec \/w2n rec+104<=w2n base) ->
YbTz ev rec tail base count.
Proof.
intros Place Old Upper Gap;pose proof(proj1(Yayc _ _ _ Place))as Room;destruct Place as(_&Pos&_).
split;[lia|intros f[<-|In]].
- split.
+intros i I;cbn[fst];right;assert(i<280)by(cbn[YaxW List.In]in I;intuition lia);rewrite Yq by lia;lia.
+intros i I;cbn[snd];assert(i<=40)by(cbn[YaxV List.In]in I;intuition lia);unfold Ylw;rewrite Yq by lia;lia.
- refine(Yayb _ _ _ _ Old f In);intros a A;right;lia.
Qed.
End QaAg.

Module QaAh.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY.
Lemma YbV4(vs:list(panSem.v 64))b ls rt:
lookup_code Yi(strlit "stack_push")vs=Some(b,(ls,rt)) ->
b=Yh guestFn_stack_push/\ forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
assert(D:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:A;[|intros L;discriminate L].
apply Bool.andb_true_iff in A as[_ A];apply bool_decide_spec in A.
inversion A as[|x val xs vals Shape Rest];subst;inversion Rest;subst.
intros[= <- <- <-];split;[reflexivity|];intros z Z.
change(Some val=Some z)in Z;injection Z as<-.
change(Comb[One;One;One;One]=shape_of val)in Shape.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs). { induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]. }
rewrite Len;rewrite length_flatten_eq_size_of_shape,<-Shape;[reflexivity|rewrite<-Shape;reflexivity].
Qed.
Theorem YbV5 {F} (s t:state 64 F)ev rec tail base sp cap fp top es r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->
YbTz ev rec tail base(w2n cap) ->
Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->w2n sp=1024/\err=ValWord(n2w 3) /\Yy t=Yy s
|_=>True end.
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;exact I].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(YbV4 _ _ _ _ L)as[->Width].
destruct(clock s=?0);[injection E as<- <-;exact I|];rewrite fix_clock_evaluate in E.
set(x:=set_locals ls(dec_clock s))in E.
destruct(Yr7 s x ev rec tail eq_refl Ch)as(Cx&Wx).
destruct(evaluate(_,x))as[[res|]u]eqn:R;[destruct res|];try solve[injection E as<- <-;exact I].
- destruct(negb _)in E;[injection E as<- <-;exact I|injection E as<- <-].
destruct(YbUa x u ev rec tail base sp cap fp top _ M Cx Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width R)as[Cu Le].
destruct(Yr7 u(set_locals(locals s)u)_ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia].
- injection E as<- <-;intros ->;exact(YO3 x u ev sp cap _ M(proj1 Place) (proj1 Ch)Sp Cap Height(proj2 Range)R).
Qed.
End QaAh.

Module QBN.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY QxW QaAg QaAh Qk4.
Import Parameters.
Definition YR1 {F} (s:state 64 F)ev rec tail:=
exists base sp cap,YbTz ev rec tail base(w2n cap) /\Yj s ev 8=panSem.Word base/\Yj s ev 16=panSem.Word sp/\Yj s ev 232=panSem.Word cap/\w2n sp<=w2n cap/\0<w2n cap<=1024/\child_arena s rec.


Corollary YbV6 {F} (s t:state 64 F)ev rec tail es r:
mapped s ->YaK s ev rec tail ->Yjf ev rec tail ->YR1 s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>YaK t ev rec tail/\Ygz t((ev,rec)::tail)<=Ygz s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->Yy t=Yy s
|_=>True end.
Proof.
intros M C P(base&sp&cap&Bank&Base&Sp&Cap&Height&Range&fp&top&Lo&Hi&Ord&Below)Run.
pose proof(YbV5 s t ev rec tail base sp cap fp top es r M C P Bank Base Sp Cap Hi Lo Ord Below Height Range Run)as Bound.
destruct r as[[]|];try exact I;try exact Bound;intros T;exact(proj2(proj2(Bound T))).
Qed.
End QBN.

Module QBz.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY QBN Qk4 Qii.
Lemma YbV7 {F} (s t:state 64 F)ev rec tail:
globals t=globals s ->(forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->
YR1 s ev rec tail ->YR1 t ev rec tail.
Proof.
intros G Cells(base&sp&cap&Region&B&S&C&Height&Range&Arena).
exists base,sp,cap;rewrite !Cells by(cbn;auto);split;[exact Region|];unfold child_arena in*;rewrite G;auto 8.
Qed.
Lemma YbV8 {F} (s t:state 64 F)ev rec tail:
Yy t=Yy s ->YR1 s ev rec tail ->YR1 t ev rec tail.
Proof.
intros Eq;injection Eq as Mem Gl;apply YbV7;[exact Gl|intros;unfold Yj;rewrite Mem;reflexivity].
Qed.
Theorem YbV9 {F} (s t:state 64 F)ev rec tail v:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YR1 s ev rec tail ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return v),t) ->YR1 t ev rec tail.
Proof.
intros Ev Layout R;destruct(YJV s t ev v Ev R)as(G&W).
apply(YbV7 s t ev rec tail G);[|exact Layout].
intros i[<-|[<-|[<-|[]]]];unfold Yj;apply W;intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QBz.

Module QII.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY Qk4 Qii QBz QBN.
Definition YPn:prog 64:=match Yh guestFn_op_push with Seq _ q=>q|_=>panLang.Skip end.
Definition YbVA(n:word 64):word 64:=if bool_decide(n=n2w 0)then n2w 2 else n2w 3.
Theorem YbVB {F} (s:state 64 F)n:
Ya s(strlit "nbytes")n ->
evaluate(Yh guestFn_op_push,s)=evaluate(YaTD(strlit "charge_gas")(YbVA n)YPn,s).
Proof.
intros N;unfold YaTD;rewrite(evaluate_eqn(Yh guestFn_op_push)),(evaluate_eqn(Seq _ _));cbn[Yh guestFn_op_push body evaluate_body YPn].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite N;cbn[ValWord word_cmp];unfold YbVA.
destruct(bool_decide(n=n2w 0));reflexivity.
Qed.
End QII.

Module QaAi.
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
Import Qo0 QaAF Qdt QdI QiZ Qgv Qac Qbf Qm2 QaP Qag QaG.
Definition YbVC:prog 64:=match Yh guestFn_buffer_read with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YbVD:prog 64:=If(Cmp Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))
(Assign Local(strlit "avail")(Var Local(strlit "size")))panLang.Skip.
Lemma YbVE {F} (s t:state 64 F)size avail:
Ya s(strlit "size")size ->Ya s(strlit "avail")avail ->evaluate(YbVD,s)=(None,t) ->
exists n,w2n n<=w2n size/\Ya t(strlit "avail")n/\Yy t=Yy s/\
(forall k,k<>strlit "avail" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros S A E;rewrite evaluate_eqn in E;cbn[YbVD evaluate_body eval]in E;rewrite S,A in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n size)(w2n avail)).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite S in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exists size;split;[lia|split;[apply YaS|split;[reflexivity|]]];intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;exists avail;repeat split;auto;lia.
Qed.
Theorem YbVF {F} (s t:state 64 F)base size len start:
code s=Yi ->Ya s(strlit "out")base ->Ya s(strlit "size")size ->Ya s(strlit "avail")(n2w 0) ->
Ya s(strlit "buf_len")len ->Ya s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<=dimword 64 ->evaluate(YbVC,s)=(None,t) ->
exists n,w2n n<=w2n size/\Ya t(strlit "avail")n/\Ya t(strlit "out")base/\Ya t(strlit "size")size/\globals t=globals s/\YdH s t(w2n base)(w2n size).
Proof.
intros C Out S A Len Start Fit Room E.
destruct(Yqd _ _ _ _ E)as[(w&_&_&R)| ->].
2:{exists(n2w 0);repeat first[exact A|exact Out|exact S|reflexivity|split|intros a H;reflexivity|apply N.le_0_l]. }
destruct(Ya4 _ _ _ _ R)as(x&Assign&Rest);destruct(Ya4 _ _ _ _ Rest)as(y&Clip&Copy).
destruct(YcX _ _ _ _ Assign)as(v&Sub& ->).
cbn[eval extra.OPT_MMAP]in Sub;rewrite Len,Start in Sub;injection Sub as<-.
lazymatch type of Clip with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Su:Ya u(strlit "size")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
destruct(YbVE u y size _ Su ltac:(apply YaS)Clip)as(n&Bound&Av&Same&Keys).
assert(Oy:Ya y(strlit "out")base)by(unfold Ya;rewrite Keys by discriminate;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sy:Ya y(strlit "size")size)by(unfold Ya;rewrite Keys by discriminate;exact Su).
injection Same as Mem G;assert(Cy:code y=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Clip)C)).
lazymatch type of Copy with evaluate(Call _ _[_;?src;_],y)=_=>destruct(copy_call_range y t(Var Local(strlit "out"))src(Var Local(strlit "avail"))base(w2n n)Cy Oy ltac:(rewrite n2w_w2n;exact Av)ltac:(lia)ltac:(lia)Copy)as(L&W)end.
lazymatch type of Copy with evaluate(?p,_)=_=>pose proof(globals_check_sound _ YAF p eq_refl y t _ Cy Copy)as Gt end.
exists n;split;[exact Bound|];unfold Ya;rewrite L;repeat split;try assumption.
- exact(eq_trans Gt G).
- intros a H;rewrite W by lia;exact(f_equal(fun m=>m a)Mem).
Qed.
End QaAi.

Module QqB.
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
Import Qo0 QaAF Qdt QdI QiZ Qgv Qac Qbf Qm2 QaP Qag QaG QaAi QcK.
Definition buffer_end:prog 64:=match Yh guestFn_buffer_read with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YbVG {F} (s t:state 64 F)base size len start ret:
code s=Yi ->Ya s(strlit "out")base ->Ya s(strlit "size")size ->
Ya s(strlit "buf_len")len ->Ya s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<dimword 64 ->
evaluate(Yh guestFn_buffer_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\YdH s t(w2n base)(w2n size).
Proof.
intros C Out S Len Start Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(z&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:forall k w,k<>strlit "avail" ->Ya s k w ->Ya entry k w).
{ intros k w Ne H;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact H. }
destruct(Ydq YbVC buffer_end entry last ret(fun a b v R=>Yio YbVC eq_refl a b _ R)Run)as(u&Pref&End).
destruct(YbVF entry u base size len start C(Keys(strlit "out")_ ltac:(discriminate)Out) (Keys(strlit "size")_ ltac:(discriminate)S)ltac:(apply YaS)
(Keys(strlit "buf_len")_ ltac:(discriminate)Len)(Keys(strlit "start")_ ltac:(discriminate)Start)Fit ltac:(lia)Pref)as(n&Small&Av&Ou&Su&Gu&Prefix).
destruct(Yql _ _ _ _ _ _ End)as(vs&b&ls&sh&rv&mid&A&L&Clear&Return).
rewrite(Ypb _ _ _ Return).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Pref)C)).
cbn[extra.OPT_MMAP eval]in A;rewrite Ou,Av,Su in A;injection A as<-.
unfold lookup_code in L;rewrite Cu,YWj in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(dst:=(base+(n+n2w 0))%w).
assert(At:w2n dst=w2n base+w2n n).
{ unfold dst;rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n n)at 1;apply Yq;lia. }
assert(Bytes:(size-n)%w=n2w(w2n size-w2n n))by(rewrite<-(n2w_w2n(size-n)%w);rewrite word_sub_w2n by(apply WORD_LS;exact Small);reflexivity).
lazymatch type of Clear with evaluate(_,?st)=_=>set(inner:=st)in Clear end.
assert(N:Ya inner(strlit "n")(n2w(w2n size-w2n n)))by(rewrite<-Bytes;reflexivity).
pose proof(YbRz inner mid dst(w2n size-w2n n)rv eq_refl N ltac:(lia)ltac:(lia)Clear)as Z.
split;[exact(eq_trans(YbS0 inner mid _ Cu Clear)Gu)|].
intros a Outside;change(memory mid a=memory s a);rewrite Z by lia;exact(Prefix a Outside).
Qed.
End QqB.

Module QaAj.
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
Import Qo0 QaAF Qdt QdI QiZ Qgv Qac Qbf Qm2 QaP Qag QaG QaAi QcK QqB.
Lemma YbVH(a b c d e:mlstring) (vs:list(panSem.v 64)):
list.LIST_REL(fun p v=>snd p=shape_of v) [(a,One);(b,One);(c,One);(d,One);(e,One)]vs ->
exists wa wb wc wd we,vs=[ValWord wa;ValWord wb;ValWord wc;ValWord wd;ValWord we].
Proof.
intro H;repeat match goal with
|R:list.LIST_REL _(_::_)_|- _=>inversion R;subst;clear R
|R:list.LIST_REL _[]_|- _=>inversion R;subst;clear R end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>change(One=shape_of v)in H;destruct v as[[?]| | ];try discriminate H end;repeat eexists.
Qed.
Lemma YbVI {F} (s t:state 64 F)buf len start size out n dst:
code s=Yi ->eval s size=Some(ValWord n) ->eval s out=Some(ValWord dst) ->
w2n n+32<dimword 64 ->w2n dst+w2n n<dimword 64 ->
evaluate(Call(Some(None,None))(strlit "buffer_read")[buf;len;start;size;out],s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)(w2n n).
Proof.
intros C Sz Out Fit Room E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Sz,Out in E.
destruct(eval s buf)as[v0|],(eval s len)as[v1|],(eval s start)as[v2|];cbn[option.OPTION_BIND Basics.compose]in E;try discriminate E.
assert(Fn:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool eqn:A in E;[|discriminate E];apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YbVH _ _ _ _ _ _ Shape)as(a&b&c&d&e&Eq);injection Eq as -> -> -> <- <-.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E;lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(_,entry))as[[r|]u]eqn:Call;[destruct r|];try discriminate E;destruct(negb _)in E;[discriminate E|injection E as<-].
split;[reflexivity|exact(YbVG entry u dst n b c v C eq_refl eq_refl eq_refl eq_refl Fit Room Call)].
Qed.
End QaAj.

Module QJe.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 Qbc QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY Qii QBz QBN QII Qdy Qae Qk4.
Definition Y2Z:prog 64:=match YPn with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Lemma YbVJ {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")n ->
evaluate(YPn,s)=(Some(panSem.Return ret),t) ->
exists(x last:state 64 F),mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap N E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOn).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMe _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdT entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
End QJe.

Module QlJ.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu Qgv QdI QiZ Qqi Qa0 QaG QaAM QaAT Qim QaD QRl QI8 QPs QcK QaAU Qgl QaAY Qii QBz QBN QII Qdy Qae Qk4 QaAj QJe Qbg Qbc.
Definition YQu:prog 64:=match Y2Z with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma YbVK {F} (s t:state 64 F)mark:
code s=Yi ->Ya s(strlit "mark")mark ->
evaluate(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")],s)=(None,t) ->
locals t=locals s/\memory t=memory s/\globals t=globals s|+ (strlit "heap_ptr",ValWord mark).
Proof.
intros C Mk Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP eval]in Run;rewrite Mk in Run;cbn[option.OPTION_BIND]in Run.
unfold lookup_code in Run;rewrite C,YafI in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate,(evaluate_eqn(Yh guestFn_heap_release))in Run.
cbn[Yh guestFn_heap_release body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
lazymatch type of Run with context[FLOOKUP ?ls(strlit "m")]=>change(FLOOKUP ls(strlit "m"))with(Some(ValWord mark))in Run end.
cbn iota in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run];rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[|discriminate Run];destruct(negb _)in Run;[discriminate Run|injection Run as<-;auto].
Qed.
Lemma YbVL {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y2Z,s)=(Some(panSem.Return ret),t) ->
exists(x z:state 64 F),mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)(w2n n) /\
evaluate(YQu,x)=(Some(panSem.Return ret),z) /\Yy t=Yy z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y2Z with Seq ?p ?q=>destruct(Ydq p q s t ret(fun a b w R=>Ymh p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVI s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbQ 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydq p q entry z ret(fun a b w R=>Ymh p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVK entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QlJ.

Module QDP.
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
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK.
Definition YbVM:=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(loc "r")).
Definition YbVN(p:prog 64):=match p with Seq(Call _ f _) (panLang.Return _)=>bool_decide(f=strlit "heap_release")|_=>false end.
Definition YbVO:=Yh guestFn_ws_account_leaf.
Definition YbVP:=match YbVO with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example leaf_heap_mark_path:prefix_target YbVN[strlit "mark"]YbVP=Some YbVM.
Proof. reflexivity. Qed.
Local Opaque Yi guestAst evaluate YbVP.
Definition YbVQ(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]tail.
Definition YbVR(e:exp 64):=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return e).
Lemma YbVS {F}(x v:state 64 F)e ret:evaluate(panLang.Return e,x)=(Some(panSem.Return ret),v) ->v=empty_locals x.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval x e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma YbVT {F} tail result_expr(s t:state 64 F)hp ret:
prefix_target YbVN[strlit "mark"]tail=Some(YbVR result_expr) ->
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(YbVQ tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros Capture C Hp E;unfold YbVQ in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&p&ls&rt&mark&z&last&_&L&B&Run& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn L)as ->.
destruct(YlZ(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark Hp B)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(M:Ya en(strlit "mark")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgF _ _ _ _ Capture _ _ _ _ _(reached_root _ en)Run)as(u&v&Path&Site&Slots&End).
assert(Mu:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(Yrs _ _ _ _ _ Path _ _ End)as(last' &R&Data);rewrite Run in R;injection R as<-.
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[loc "mark"]) (panLang.Return result_expr)u v ret eq_refl End)as(x&Release&Exit).
destruct(YbVK u x hp(YP tail en C _ _ Site)Mu Release)as(_&_&G).
apply YbVS in Exit;subst v;pose proof(f_equal snd Data)as Gl;change(globals last=globals x)in Gl.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbVU {F}(s t:state 64 F)hp ret:code s=Yi ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(YbVO,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof. exact(YbVT YbVP(loc "r")s t hp ret leaf_heap_mark_path). Qed.
Definition YbVV:=match Yh guestFn_compute_contract_address with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YbVW:prefix_target YbVN[strlit "mark"]YbVV=Some(YbVR(Const(n2w 0))).
Proof. reflexivity. Qed.
End QDP.

Module QzF.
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
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9.
Definition YbVX f:=if decide(f=strlit "alloc")then true else if decide(f=strlit "ws_account_leaf")then true else enabled(YFd(strlit "heap_ptr"))f.
Lemma YbVY {F} low:@Yso(YaJ low)F YbVX.
Proof.
intros f;unfold YbVX;destruct(decide _)as[->|_];[intro H;exact(YbJC low(strlit "alloc")eq_refl)|].
destruct(decide _)as[->|_].
- intros _ vs p ls sh L s t val Map(hp&Hp&Range)E.
assert(Fn:FLOOKUP Yi(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YbVO,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn ltac:(rewrite(proj1 Map);exact L))as ->.
exists hp;split;[exact(YbVU(set_locals ls s)t hp val(proj1 Map)Hp E)|exact Range].
- intros Ok vs p ls sh L s t val Map(hp&Hp&Range)E;exists hp;split;[|exact Range].
rewrite(YmP(strlit "heap_ptr")f Ok _ _ _ _ L(set_locals ls s)t _(proj1 Map)E);exact Hp.
Qed.
Definition YbVZ:=List.map strlit["htab_new";"htab_find_leaf";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"memeq";"htab_set";"acct_new";"acct_empty";"htab_get";"record_pre_state_read";"memzero";"mpt_fail";"rlp_fail";"rlp_read_length";"rlp_item_header";"_rlp_validate_items_body";"scratch_mark";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices"].
Definition YbVa:=fold_left Yqa YbVZ YbVX.
Lemma YbVb {F} low:@Yso(YaJ low)F YbVa.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)YbVZ YbVX(YbVY low)). Qed.
Example floor_decode_calls:YbVa(strlit "rlp_decode_fully")=true/\arena_check YbVa account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbVc {F} low:@Yb6U(YaJ low)F(strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(err&z&_&T& ->).
lazymatch type of T with evaluate(_,?entry)=_=>
destruct(Yafn 20(strlit "it") (strlit "rlp_decode_fully")_ account_tail entry z v(proj1 M)T)
as(args&pc&lc&rt&item&out&_&found&call&tail);
pose proof(YbVb low(strlit "rlp_decode_fully") (proj1 floor_decode_calls)_ _ _ _ found(dec_clock entry)out item M A call)as Kept end.
lazymatch type of tail with evaluate(_,?entry)=_=>exact(YpB _(YsE low)_(YbVb low)account_tail(proj2 floor_decode_calls)entry z _(YQ _ _ _ _ call M)Kept tail Logic.I)end.
Qed.
Definition YbVd f:=if decide(f=strlit "decode_account_from_leaf")then true else YbVa f.
Lemma YbVe {F} low:@Yso(YaJ low)F YbVd.
Proof. intros f;unfold YbVd;destruct(decide _)as[->|_];[intros _;apply YbVc|apply YbVb]. Qed.
Definition YbVf:=List.map strlit["heap_mark";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"compute_contract_address"].
Definition YbVg:=fold_left Yqa YbVf YbVd.
Lemma YbVh {F} low:@Yso(YaJ low)F YbVg.
Proof. exact(Yoz Yqa(@Yso(YaJ low)F)
(@YCx(YaJ low)(YsE low)F)YbVf YbVd(YbVe low)). Qed.

Definition YbVi f:=if decide(f=strlit "compute_contract_address")then true else YbVg f.
Lemma YbVj {F} low:@Yso(YaJ low)F YbVi.
Proof.
intros f;unfold YbVi;destruct(decide _)as[->|_];[|apply YbVh].
intros _ vs p ls sh L s t val Map(hp&Hp&Range)E.
assert(Fn:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(YbVQ YbVV,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)Fn ltac:(rewrite(proj1 Map);exact L))as ->.
exists hp;split;[exact(YbVT _ _(set_locals ls s)t hp val YbVW(proj1 Map)Hp E)|exact Range].
Qed.
End QzF.

Module Qea.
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
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QbE QaY QaP Qbx Qch.
Fixpoint spine_check ds(origin stop:prog 64->bool)(p:prog 64):bool:=match ds,p with
|[],_=>stop p
|seq_second::rest,Seq a b=>negb(stop p)&&negb(YNH rest origin a)&&spine_check rest origin stop b
|declaration_tail::rest,Dec _ _ _ b|binding_tail::rest,DecCall _ _ _ _ b=>negb(stop p)&&spine_check rest origin stop b
|_,_=>false end.
Local Opaque Yi guestAst evaluate.
Theorem Ytx {F} ds origin stop p goal(s t:state 64 F):unique_route ds origin p goal ->
spine_check ds origin stop p=true ->code s=Yi ->follows_route ds p s goal t ->caller_path stop goal t p s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s U Check C Path.
- destruct Path as[<- <-];apply at_mark;exact Check.
- destruct Path as(b&u&D&Edge&Tail).
assert(Next:unique_route rest origin b goal)by(cbn[unique_route]in U;rewrite D in U;exact(proj2 U)).
assert(Cu:code u=Yi)by exact(Yfb _ _ _ _ C Edge).
destruct d,p;try discriminate Check;injection D as<-;cbn[spine_check]in Check;repeat rewrite andb_true_iff in Check.
+destruct Check as((Off&Other) &Ok);apply negb_true_iff in Off,Other.
inversion Edge;subst;[pose proof(YbQf _ _ _ _ Next);congruence|].
eapply after_seq;[exact Off|eassumption|eapply IH;eassumption].
+destruct Check as(Off&Ok);apply negb_true_iff in Off;inversion Edge;subst.
eapply after_dec;[exact Off|eassumption|reflexivity|eapply IH;eassumption].
+destruct Check as(Off&Ok);apply negb_true_iff in Off;destruct U as(((Decl&_) &_) &_);inversion Edge;subst.
*match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb2W(YNH rest origin)Ymj Decl _ _ _ _ _ _ C E(YbQf _ _ _ _ Next))as Bad;discriminate Bad end.
*eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IH;eassumption].
Qed.
End Qea.

Module QDl.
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
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx.
Definition YbVk:=match YYs with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YbVl:=spine_route YNY YbVk.
Definition YbVm:=before_mark Ym0 YbVk.
Definition YbVn:=YafX(fold_left Yqa(YbVZ++YbVf)Yafz) (strlit "compute_contract_address").
Lemma YbVo {F}:@YN3 F YbVn.
Proof. apply YafY;exact(YaDA _ _(@Yag0 F)). Qed.
Example priced_heap_prefix:
arena_check YbVn YbVm=true/\arena_check YbVi YbVm=true/\
spine_check YbVl YNY Ym0 YbVk=true/\slot_route(strlit "m")YbVl YbVk=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbVp:unique_route YbVl YNY YbVk YcS.
Proof. exact(proj2 transaction_constructor_route). Qed.
End QDl.

Module QBG.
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
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl.






Lemma YbVq {F}(s t:state 64 F)msg:Yy t=Yy s ->YWV s msg ->YWV t msg.
Proof.
intros E(hp&fp&sp&Ptr&Ord&End&Gas);unfold Yy in E;injection E as M G.
exists hp,fp,sp;split;[unfold YaL;rewrite G;exact Ptr|split;[exact Ord|split;[exact End|unfold Ybi,Yj in*;rewrite M;exact Gas]]].
Qed.
Local Opaque Yi Yhm Ych Yhe YcS Ye1.
End QBG.

Module QD9.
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
Import Qzr QbF QcK.
Definition YCq:=match create_branch with DecCall _ _ _ _(Seq(If g _ _)_)=>g|_=>Const(n2w 0)end.
Definition creation_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_create_message")[Var Local(strlit "msg")].
Definition YD5:=[panLang.Load One(increment(strlit "msg")(n2w 32))].
Example creation_shape:create_branch=DecCall(strlit "dep")One(strlit "account_deployable")YD5
(Seq(If YCq YsT Skip)creation_call).
Proof. reflexivity. Qed.
Local Opaque YCq creation_call YsT.
End QD9.

Module QD2.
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
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI.
Definition YbVr:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"htab_item";"trap_with";"alloc";"htab_del";"jdel";"sk_make";"destroy_storage";"mark_account_created";"acct_copy";"u256_is_zero";"acct_is_empty";"jset";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"state_snapshot"].
Definition YbVs:=fold_left Yqa YbVr YbVn.
Lemma YbVt {F}:@YN3 F YbVs.
Proof. exact(YaDA _ _(@YbVo F)). Qed.
Definition before_child:=before_mark YbRs creation_body.
Example child_prefix_plan:spine_check YbRv YbRs YbRs creation_body=true/\
slot_route(strlit "msg")YbRv creation_body=true/\arena_check YbVs before_child=true/\Ypk before_child=true/\
YbVs(strlit "account_deployable")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque Yi guestAst evaluate before_child creation_body Ye1.
End QD2.

Module QbC.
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
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa.
Lemma YdO {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->reached p s q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[<- <-];apply reached_root|].
destruct R as(b&u&_&Edge&Tail);eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact(IH _ _ Tail)].
Qed.
Lemma YbVu {F}(s t:state 64 F):evaluate(If YCq YsT panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s YCq)as[[[w]| | ]|];try discriminate.
destruct(negb _);[intro E;exact(False_rect _(YbIN YsT eq_refl s t E))|rewrite evaluate_eqn;intro E;injection E;auto].
Qed.
Definition YJd:=Seq(If YCq YsT panLang.Skip)creation_call.
Lemma YbVv:unique_route[binding_tail;seq_second](YbRr(strlit "process_create_message"))create_branch creation_call.
Proof. exact(proj2(proj2(proj2(proj2(proj2(proj2 create_route_checked)))))). Qed.


Local Opaque Yi guestAst evaluate Yhm creation_call YdI.
End QbC.

Module QO0.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw.

Import Qm4 QuW Qej Qec QiG.
Lemma YbVw {F} (s t:state 64 F)tab free ret:
Ya s(strlit "t")tab ->Ya s(strlit "f")free ->
evaluate(YabV,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free/\ forall addr,addr<>(tab+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros T Fv E;destruct(returned_decl _ _ _ _ _ _ _ E)as(nodes&u&_&Run& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(nf&v&Read&Writes& ->).
destruct(YQU _ _ _ Read)as(x& ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab/\ Ya entry(strlit "f")free).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Te as(Te&Fe).
assert(N:eval entry(Var Local(strlit "nf"))=Some(Val x))by(unfold entry;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcO _ _ _ _ _ _ Writes)as(z&Put&End).
pose proof(Yabs _ _ _ _ _ _(Ybd _ _ _(n2w 72)Te)N Put)as Other.
destruct(Ybj _ _ _ _ Put)as[L _].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Fe in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|exact Other].
Qed.
Lemma YbVx {F} (s t:state 64 F)tab free ret:
Ya s(strlit "t")tab ->memaddrs s(tab+n2w 72)%w ->Yj s tab 72=panSem.Word free ->
free<>n2w 0 ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free/\ forall addr,addr<>(tab+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros T Dom Cell Nonzero Run;rewrite YabY in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&last&Read&Body& ->).
rewrite(Ydg _ _ _ _ T Dom Cell)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(Fv:Ya one(strlit "f")free)by apply YaS.
assert(G:eval one YHK=Some(ValWord(n2w 1))).
{ cbn[YHK eval];rewrite Fv;cbn[ValWord word_cmp].
destruct(bool_decide(free=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
destruct(evaluate(YabV,one))as[[r|]endst]eqn:E;[injection Body as -> <-|exact(False_ind _(Yaba _ _ E))].
eapply(YbVw one endst tab free ret);[apply Yat;[discriminate|exact T]|exact Fv|exact E].
Qed.
End QO0.

Module QKT.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD.
Lemma grow_call_arrays {F} (s t:state 64 F)tab heap cap stride:
code s=Yi ->Ya s(strlit "t")tab ->Y03 s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->Yjs cap stride ->YjC cap stride ->
evaluate(Yuq,s)=(None,t) ->YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yuq in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YacI entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Import Qdj QO0.
End QKT.

Module QNA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QaZ QN Qak QU QY Qej QaH Qad QaD QgM.
Open Scope N_scope.
Local Opaque evaluate.


Fixpoint initialize_node(fields:list(N*bool)) :prog 64:=
match fields with
| [] =>panLang.Return(Var Local(strlit "n"))
| (off,use_bit)::rest=>
Seq(Store(YHf(strlit "n") (n2w off))
(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))) (initialize_node rest)
end.

Definition YbVy:list(N*bool) := [(0,false);(8,false);(16,false);(24,true)].



Lemma YbVz {F} fields(s t:state 64 F)tab nodes order cap idx bit ret:
forallb(fun f=>fst f<? 32)fields=true ->
YlW tab nodes order cap ->w2n idx<=cap ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\ memaddrs t=memaddrs s/\ forall off,off<88 ->Yj t tab off=Yj s tab off.
Proof.
revert s;induction fields as[|[off use_bit]rest IH];intros s Checked R Id Nodes Ix Bit Run.
- cbn[initialize_node]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;
rewrite Ix in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate Run].
- cbn[forallb fst]in Checked;apply andb_true_iff in Checked as[Small Checked];apply N.ltb_lt in Small.
cbn[initialize_node]in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Tail).
assert(Off:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]).
assert(Fr:header_frame s u tab).
{ destruct use_bit.
- exact(Yac7 s u tab nodes order idx cap _(Var Local(strlit "bit")) (panSem.Word bit)R Id Off Nodes Ix Bit Write).
- exact(Yac7 s u tab nodes order idx cap _(panLang.Const(n2w 0)) (panSem.Word(n2w 0))R Id Off Nodes Ix eq_refl Write). }
destruct Fr as(L&D&Header).
destruct(IH u Checked R Id ltac:(unfold Ya;rewrite L;exact Nodes)
ltac:(unfold Ya;rewrite L;exact Ix)ltac:(unfold Ya;rewrite L;exact Bit)Tail)as(Val&Dt&H).
split;[exact Val|split;[congruence|intros j B;rewrite H,Header by exact B;reflexivity]].
Qed.

Definition Y22:=match Yh guestFn_htab_new_internal with
|DecCall _ _ _ _ p=>p|_=>panLang.Skip end.

Theorem YbW0 {F} (s t:state 64 F)tab nodes order cap idx bit ret:
YlW tab nodes order cap ->w2n idx<=cap ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->
evaluate(Y22,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\ memaddrs t=memaddrs s/\ forall off,off<88 ->Yj t tab off=Yj s tab off.
Proof.
intros R I Nodes Ix Bit Run.
change(evaluate(Dec(strlit "nodes")One(Yez 40) (initialize_node YbVy),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
rewrite Nodes in Read;injection Read as<-.
eapply(YbVz YbVy(set_var(strlit "nodes") (ValWord nodes)s)u tab nodes order cap idx bit ret eq_refl R I);[| | |exact Body].
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QNA.

Module Q9E.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg.
Section ReturnsLocal.
Context {F:Type} (key:decname).
Definition YbQB p:=forall(s t:state 64 F)w ret,Ya s key w ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord w.
Lemma YbW1:YbQB(panLang.Return(Var Local key)).
Proof.
intros s t w ret I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite I in Run;
destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YbW2 k sh e p:k<>key ->YbQB p ->YbQB(Dec k sh e p).
Proof.
intros Other Tail s t w ret I Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&E&_).
eapply(Tail(set_var k v s)u);[apply Yat;[congruence|exact I]|exact E].
Qed.
Lemma YbW3 a e p:YbQB p ->YbQB(Seq(Store a e)p).
Proof.
intros Tail s t w ret I Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&E).
eapply(Tail u t);[unfold Ya;rewrite(proj1(Ybj _ _ _ _ Put));exact I|exact E].
Qed.
Lemma YbW4 f args p:YbQB p ->YbQB(Seq(Call(Some(None,None))f args)p).
Proof.
intros Tail s t w ret I Run.
destruct(Ydq _ _ _ _ _(Ymh(Call(Some(None,None))f args)eq_refl)Run)as(u&C&E).
eapply(Tail u t);[unfold Ya;rewrite(YhE _ _ _ _ C);exact I|exact E].
Qed.
End ReturnsLocal.
Lemma YbW5 {F}: @YbQB F(strlit "n")Y1e.
Proof.
let p:=eval cbv[Y1e Y7v copy_call YaZC Yh guestFn_htab_new_leaf panLang.body]in Y1e in change(@YbQB F(strlit "n")p).
repeat first[apply YbW2;[discriminate|] |apply YbW3|apply YbW4|apply YbW1].
Qed.
End Q9E.

Module QaAk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QNA.
Fixpoint initialized_word(fields:list(N*bool))(nodes idx bit cell:word 64)(old:word_lab 64):word_lab 64:=
match fields with[]=>old|(off,use_bit)::tl=>
initialized_word tl nodes idx bit cell
(if decide(cell=YbO nodes idx(n2w off))then Word(if use_bit then bit else n2w 0)else old)end.
Theorem YbW6 {F} fields(s t:state 64 F)nodes idx bit ret:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\forall cell,memory t cell=initialized_word fields nodes idx bit cell(memory s cell).
Proof.
revert s;induction fields as[|[off use_bit]tl IH];intros s Nodes Id Bit Run.
- cbn[initialize_node]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Id in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate Run].
- cbn[initialize_node]in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Body).
pose proof(proj1(Ybj _ _ _ _ Put))as Lu.
assert(V:eval s(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0)))by(destruct use_bit;[exact Bit|reflexivity]).
destruct(YbH _ _ _ _ _ _(YB4 s _ _ _(n2w off)Nodes Id)V Put)as(_&Written&Other).
destruct(IH u ltac:(unfold Ya;rewrite Lu;exact Nodes)ltac:(unfold Ya;rewrite Lu;exact Id)ltac:(unfold Ya;rewrite Lu;exact Bit)Body)as(Result&Mem).
split;[exact Result|intros cell;rewrite Mem;cbn[initialized_word];destruct(decide _)as[->|D];[rewrite Written|rewrite Other by exact D];reflexivity].
Qed.
Lemma YbW7 nodes idx a b:a<32 ->b<32 ->a<>b ->
YbO nodes idx(n2w a)<>YbO nodes idx(n2w b).
Proof.
intros A B Diff Eq;unfold YbO in Eq;apply(proj1(WORD_EQ_ADD_LCANCEL _ _ _))in Eq;apply(proj1(WORD_EQ_ADD_LCANCEL _ _ _))in Eq.
apply(f_equal w2n)in Eq;rewrite !w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;contradiction.
Qed.
Lemma YbW8 nodes idx bit old off:
off=0 \/off=8 \/off=16 \/off=24 ->
initialized_word YbVy nodes idx bit(YbO nodes idx(n2w off))old=Word(if off=?24 then bit else n2w 0).
Proof.
intros[O|[O|[O|O]]];subst off;cbn[initialized_word YbVy];
repeat match goal with|-context[decide(?a= ?b)]=>let E:=fresh "Eq" in destruct(decide(a=b))as[E|E];
first[reflexivity|contradiction|exfalso;eapply YbW7 in E;[exact E|lia|lia|lia]|idtac]end;reflexivity.
Qed.
End QaAk.

Module QxG.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Definition YbW9:=map strlit["ni";"nl";"n";"p"].
Definition YbWA {F} (s:state 64 F)tab nodes cap:=
Ya s(strlit "t")tab/\ Ya s(strlit "nodes")nodes/\
forall k,List.In k YbW9 ->exists i,Ya s k i/\ w2n i<=cap.

Lemma Yy7 tab nodes cap i off field:
Yvc tab nodes cap ->w2n i<=cap ->w2n off<32 ->field<88 ->
(tab+n2w field)%w<>YbO nodes i off.
Proof.
intros(T&N&D)I O Hfield Eq;apply(f_equal w2n)in Eq;rewrite(Yq7 _ _ _ _ N I O)in Eq.
unfold word_add in Eq;rewrite !w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in*;
repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
Section LinkEffects.
Variable field:N.
Hypothesis inside:field<88.
Hypothesis keep:field<>56.
Context {F:Type} (tab nodes:word 64) (cap:N) (layout:Yvc tab nodes cap).
Definition YbWB(p:prog 64) :=forall(s t:state 64 F)r,
YbWA s tab nodes cap ->evaluate(p,s)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->
Yj t tab field=Yj s tab field/\ (r=None ->locals t=locals s).

Lemma YbWC p q:YbWB p ->YbWB q ->YbWB(Seq p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[result|]u]eqn:E.
- injection Run as<- <-;exact(P _ _ _ B E Ok).
- destruct(P _ _ _ B E(or_introl eq_refl))as[Cell L];specialize(L eq_refl).
assert(Bu:YbWA u tab nodes cap)by(unfold YbWA,Ya in*;rewrite L;exact B).
destruct(Q _ _ _ Bu Run Ok)as[Cell' L'];split;[congruence|intros H;rewrite(L' H);exact L].
Qed.
Lemma YbWD g p q:YbWB p ->YbWB q ->YbWB(If g p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try solve[injection Run as<- <-;split;[reflexivity|discriminate]].
destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YbWE e:YbWB(panLang.Return e).
Proof.
intros s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];injection Run as<- <-;split;[reflexivity|discriminate|reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma YbWF key off val:
List.In key YbW9 ->List.In val YbW9 ->w2n off<32 ->
YbWB(Store(YHf key off) (Var Local val)).
Proof.
intros Key Val Off s t r[Tab[Base B]]Run Ok.
destruct(B _ Key)as(i&I&Bound);destruct(B _ Val)as(w&W&_).
destruct Ok as[->|(v& ->)].
- split;[|intros _;exact(proj1(Ybj _ _ _ _ Run))].
unfold Yj;eapply(Yabs s t _(Var Local val)_(panSem.Word w));[exact(YB4 s key nodes i off Base I)|exact W|exact Run|].
pose proof(Yy7 _ _ _ _ _ _ layout Bound Off inside);congruence.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YB4 _ _ _ _ _ Base I)in Run;cbn[eval]in Run;rewrite W in Run;
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
Qed.
Lemma YbWG:YbWB(Store(QU.increment(strlit "t") (n2w 56)) (Var Local(strlit "ni"))).
Proof.
intros s t r[T[Base B]]Run Ok;destruct(B(strlit "ni")ltac:(cbn;auto))as(w&W&_).
destruct Ok as[->|(v& ->)].
- split;[|intros _;exact(proj1(Ybj _ _ _ _ Run))].
unfold Yj;eapply(Yabs s t _(Var Local(strlit "ni"))_(panSem.Word w));
[exact(Ybd s _ tab(n2w 56)T)|exact W|exact Run|].
intro E;apply Ydn in E;[congruence|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybd s _ tab(n2w 56)T)in Run;cbn[eval]in Run;rewrite W in Run;
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
Qed.
Definition YZS:=match Yut with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbWH:YbWB YZS.
Proof.
let p:=eval cbv[YZS Yut Yoq Yjy site Yh guestFn_htab_set panLang.body]in YZS in change(YbWB p).
repeat first[apply YbWC|apply YbWD|apply YbWE|exact YbWG|
lazymatch goal with|- YbWB(Store(Op Add[_;Panop Mul[Var Local ?k;_];panLang.Const ?o]) (Var Local ?v)) =>
exact(YbWF k o v ltac:(cbn;intuition)ltac:(cbn;intuition)ltac:(reflexivity))end].
Qed.
End LinkEffects.

Theorem YbWI {F} (s t:state 64 F)tab nodes order cap pos field ret:
field<88 ->field<>56 ->
YlW tab nodes order cap ->Ya s(strlit "t")tab ->
eval s(Yez 40)=Some(ValWord nodes) ->Yan s tab field pos ->
(forall k,List.In k YbW9 ->exists i,Ya s k i/\ w2n i<=cap) ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->Yan t tab field pos.
Proof.
intros Inside Keep[Low[Room Limit]]T Read[D P]Ind Run.
change(evaluate(Seq(Assign Local(strlit "nodes") (Yez 40))YZS,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;try discriminate Run.
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in*end.
assert(B:YbWA mid tab nodes cap).
{ split;[apply Yat;[discriminate|exact T]|split;[apply YaS|]].
intros k InK;destruct(Ind k InK)as(i&I&Bound);exists i;split;[|exact Bound].
apply Yat;[intro Eq;subst k;cbn in InK;intuition discriminate|exact I]. }
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
destruct(YbWH field Inside Keep tab nodes cap Sep mid t _ B Run(or_intror(ex_intro _ ret eq_refl)))as[Same _].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|rewrite Same;exact P].
Qed.
End QxG.

Module QaAl.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAk QxG.
Theorem YbWJ {F} (s t:state 64 F)tab nodes idx bytes pos order ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w ->Yj s tab 48=panSem.Word order ->
let tag:=YbO nodes idx(n2w 24)in let ordinal:=Yfl order pos in
(tab+n2w 48)%w<>tag ->tag<>ordinal ->tag<>(tab+n2w 24)%w ->ordinal<>(tab+n2w 24)%w ->
evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->
forall q,q<>tag ->q<>ordinal ->q<>(tab+n2w 24)%w ->memory t q=memory s q.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YaYn in E.
destruct(YcO _ _ _ _ _ _ E)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbH _ _ _ _ _ _(YB4 s _ _ _(n2w 24)B I)Bits Mark)as(Mapped&Tag&Other).
destruct(Ybj _ _ _ _ Mark)as(Lu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(Yez 48)=Some(ValWord order)).
{ apply(Ydg _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YbH _ _ _(Var Local(strlit "n"))_ _(YaYo _ _ _ Ord Pu)Iu Index)as(_&At&NotAt).
destruct(Ybj _ _ _ _ Index)as(Lv&_).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcO _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(YbH _ _ _ _ _ _(Ybd v _ _(n2w 24)Tv) (Ybd v _ _(n2w 1)Pv)Count)as(_&New&NotCount).
destruct(Ybj _ _ _ _ Count)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros q A B' C;change(memory z q=memory s q);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma YbWK {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yan s tab 48 order ->
Yfq s nodes idx 16 pos ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->
Yfq t nodes idx 16 pos.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZR _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWJ s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
unfold Yfq;rewrite Mem;[exact Pos|apply YbW7;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yz)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq7 nodes idx(n2w 16)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Yfl,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(w2n(n2w 16:word 64))with 16 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaYA tab nodes cap idx(n2w 16));[destruct R as(Lo&NR&OR);unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
End QaAl.

Module QRt.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl.
Theorem YbWL {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->
evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->
YkI t nodes idx 24(bytes*n2w 8)%w/\ memory t(Yfl order pos)=panSem.Word idx/\ Yfq t nodes idx 16 pos.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Yez 40)=Some v)in Read;rewrite(Ydg _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcO _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(Yac7 one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcO _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(Yac7 u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Yez 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydg _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcO _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac7 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Fields:ret=ValWord idx/\ YkI fin nodes idx 24(bytes*n2w 8)%w/\
memory fin(Yfl order pos)=panSem.Word idx/\ Yj fin tab 24=panSem.Word(pos+n2w 1)%w).
{ eapply(YaZS endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;
first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
split;[exact(proj1(proj2 Fields))|split;[exact(proj1(proj2(proj2 Fields)))|]].
change(Yfq fin nodes idx 16 pos).
eapply(YbWK endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
exact(proj1(proj2(YbH pre endst _(Var Local(strlit "pos"))_ _(YB4 pre _ _ _(n2w 16)Bp Ip)P S16))).
Qed.
Theorem YbWM {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
YkI t nodes idx 24((n2w size)*n2w 8)%w/\ memory t(Yfl order pos)=panSem.Word idx/\ Yfq t nodes idx 16 pos.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(YbWL u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
Import QO0 QdM.
End QRt.

Module QaAm.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA.

Definition YbWN:N:=(w2n Yz-88)/40-1.
Example reflected_heap_node_limit:YbWN=73819747.
Proof. vm_compute;reflexivity. Qed.
Lemma YbWO tab nodes order cap:YlW tab nodes order cap ->cap<=YbWN.
Proof.
intros(Header&Nodes&Order);change(w2n order+(cap+1)*8<=2952790016)in Order;rewrite reflected_heap_node_limit;lia.
Qed.
End QaAm.

Module QR4.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QRt QaAm.
Definition YbWP {F} (t:state 64 F)tab pos size cap(idx:word 64) :=
exists nodes order capacity,cap<=capacity/\ capacity<=YbWN/\ w2n idx<=capacity/\
YlW tab nodes order capacity/\ Yan t tab 24(pos+n2w 1)%w/\
Yan t tab 40 nodes/\ Yan t tab 48 order/\ Yan t tab 56 idx/\
memory t(Yfl order pos)=panSem.Word idx/\
YqV t nodes(n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)).

Lemma YbWQ {F} (s t:state 64 F)tab idx nodes order pos size cap capacity ret:
cap<=capacity ->YlW tab nodes order capacity ->w2n idx<=capacity ->w2n pos<=capacity ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->
Yan s tab 24(pos+n2w 1)%w ->Yan s tab 40 nodes ->Yan s tab 48 order ->
YkI s nodes idx 24(n2w(size*8)) ->memory s(Yfl order pos)=panSem.Word idx ->
evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->YbWP t tab pos size cap idx.
Proof.
intros Mon R Bound P T I Count Nodes Ord Tag Entry Run.
pose proof(YaZR _ _ _ _ _ _ R Bound P)as(_&_&_&_&Apart).
pose proof(YaYr _ _ _ _ _ _ _ T I Tag Apart Run)as(_&Root&Tree).
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbH _ _ _(Var Local(strlit "nl"))_ _(Ybd _ _ _(n2w 56)T)I Put)as(Valid&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off val,off<56 ->Yan s tab off val ->Yan u tab off val).
{ intros off val Small[D Cell];split;[rewrite Dom;exact D|unfold Yj;rewrite Other;[exact Cell|]].
intro Eq;apply Ydn in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
exists nodes,order,capacity;split;[exact Mon|split;[exact(YbWO _ _ _ _ R)|split;[exact Bound|split;[exact R|]]]].
split;[exact(Keep 24 _ ltac:(reflexivity)Count)|split;[exact(Keep 40 _ ltac:(reflexivity)Nodes)|split;[exact(Keep 48 _ ltac:(reflexivity)Ord)|]]].
split;[split;[change(memaddrs u(tab+n2w 56)%w);rewrite Dom;exact Valid|exact Root]|split;[|exact Tree]].
change(memory u(Yfl order pos)=panSem.Word idx);rewrite Other;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
destruct R as(Lo&NodeRoom&OrderRoom);change(w2n Yz)with 2952790016 in OrderRoom.
unfold Yfl,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;
change(w2n(n2w 8:word 64))with 8 in Eq;
change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
End QR4.

Module QaAn.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad.
Lemma YbWR {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi ->Yo s p ->w2n p<=w2n Yz ->eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,next=Yab p bytes/\locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\
code entry=Yi/\ Yo entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yz/\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdT st z bytes val C ltac:(reflexivity)Alloc)
as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yab p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
End QaAn.

Module QaAo.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad.
Fixpoint YaZT(fs:list(N*exp 64)) (q:prog 64):=match fs with
| []=>q| (off,e)::tail=>Seq(write_field off e)(YaZT tail q)end.
Fixpoint header_values {F} (s:state 64 F) (fs:list(N*exp 64)) (ws:YaAT):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j/\ (forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w)) /\ header_values s tail rest
|_,_=>False end.
Import QvH QaAn.
End QaAo.

Module Qys.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad QvH Qgs QaZ QaAo QaAn.
Definition table_stride(len:word 64):=word_and(len+(n2w 7+n2w 0))%w(n2w 0-n2w 8)%w.
Definition initial_node_array tab len(raw:word 64):=Yab(Yab tab(n2w 88))(n2w(N.max 2(w2n raw)+1)*table_stride len)%w.
End Qys.

Module QSe.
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
Import QT QU Qak QgM Qej Qbf QgP Qn8 QaG QaK QY.
Open Scope N_scope.
Import QgT Qae Qaw QaD QN Qa6 Qec.
Local Opaque evaluate Yi.
Import Qad QvH Qgs QaZ QaAo QaAn Qys.
Theorem YbWS {F} (s t:state 64 F)tab keys len stride raw cap ret:
code s=Yi ->Yo s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yz ->
Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->
Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(YaZY,s)=(Some(panSem.Return ret),t) ->Yj t tab 8=panSem.Word stride.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert(Values:QvH.header_values s YaZV(YaZZ len stride raw)).
{ unfold YaZV,YaZZ;cbn[QvH.header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZU s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZW=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZW eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YaZJ _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)
as(v&last&nodes&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcO _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbH _ _ _(Var Local(strlit "keys"))_ _(Ybd v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybj _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
destruct(YaZQ z last tab nodes cap ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)Tz Kz Nz ltac:(lia)NodeFit Small Tail)
as(order& -> &Ranges&No&Or&Root&Next&Free&Capacity&Lower).
unfold Yj in*;rewrite<-End,Lower by reflexivity;rewrite Old,Mv,Init,YTz;try reflexivity;try solve[repeat constructor];
intro Eq;apply Ydn in Eq;try reflexivity;discriminate.
Qed.
Theorem YbWT {F} (s t:state 64 F)tab len raw ret:
code s=Yi ->Yo s tab ->w2n tab<=w2n Yz ->
Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
Yj t tab 8=Word(table_stride len).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbWR _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)
as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End).
change(w2n tab+88<=w2n keys)in Room.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&V&T& ->).
assert(Le:Ya entry(strlit "key_len")len)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn[eval extra.OPT_MMAP]in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v)in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ T)as(v&z&Vc&Guard& ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as<-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")raw)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
change(w2n(n2w 2:word 64))with 2 in Guard.
assert(Result:Yj z tab 8=Word(table_stride len)).
{ destruct(N.ltb_spec(w2n raw)2)as[Low|High]in Guard.
- cbn[negb]in Guard.
rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
eapply(YbWS _ _ tab keys len(table_stride len)raw(N.max 2(w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YbWS before _ tab keys len(table_stride len)raw(N.max 2(w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yj in*;rewrite<-End;exact Result.
Qed.
End QSe.

Module Qgf.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Theorem YbWU {F} (s:state 64 F)tab size stride cap:
mapped s ->sourceBase<=w2n tab ->w2n tab mod 8=0 ->
YaZb s tab(n2w size)cap ->Yj s tab 8=panSem.Word(n2w stride) ->
size<=stride -> (cap+1)*stride<dimword 64 ->cap+1<dimword 64 ->
exists keys nodes order,YdE s tab keys nodes order(n2w 0)size stride cap/\
Ydf s tab(n2w 0) (n2w 1)cap stride/\Yd6 s tab.
Proof.
intros[_ Dom]Low Al(ns&ord&R&Len&Count&Nodes&Ord&Root&Next&Free&Cap&ks&st&Str&Keys&KL&KR)S Width Fit Small.
rewrite S in Str;injection Str as<-.
assert(StrideSmall:stride<dimword 64)by nia.
unfold word_mul in KR;rewrite !w2n_n2w in KR;rewrite(N.mod_small _ _ Small),(N.mod_small _ _ StrideSmall),(N.mod_small _ _ Fit)in KR.
destruct R as(NL&NR&OR).
assert(D:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros;rewrite Dom;apply YaaH;try assumption;lia. }
exists ks,ns,ord;split.
- unfold YdE,Yan,YlW;repeat first[assumption|solve[change(0<=cap);lia]|solve[apply D;reflexivity]|split].
- split;[|exact Root];intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;split;try assumption;apply D;reflexivity.
Qed.
Theorem YbWV {F} (s t:state 64 F)tab size stride cap ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->w2n tab mod 8=0 ->
Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->
2<=cap -> (cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->
size<=stride -> (cap+1)*stride<dimword 64 ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab/\ exists keys nodes order,YdE t tab keys nodes order(n2w 0)size stride cap/\
Ydf t tab(n2w 0) (n2w 1)cap stride/\ Yd6 t tab.
Proof.
intros M Hp Low Hi Al K C Min Fit Str Width Space Run.
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
assert(Small:(N.max 2(w2n(n2w cap:word 64))+1)*32<dimword 64)by(rewrite Cap;exact Fit).
destruct(YaaG s t tab(n2w size) (n2w cap)ret(proj1 M)Hp Hi K C Small Run)as[R Fresh].
rewrite Cap in Fresh;split;[exact R|].
pose proof(YbWT s t tab _ _ ret(proj1 M)Hp Hi K C Small Run)as S;rewrite Str in S.
exact(YbWU t tab size stride cap(YQ _ _ _ _ Run M)Low Al Fresh S Width Space ltac:(lia)).
Qed.
End Qgf.

Module Qxy.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E.
Lemma YbWW {F} (s t:state 64 F)tab next cap ret:
code s=Yi ->Ya s(strlit "t")tab ->YDT s tab next cap ->w2n next<=w2n cap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C T Fields Bound Run.
destruct(Fields _ _(or_introl eq_refl))as(Df&Mf).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Mn).
destruct(Fields _ _(or_intror(or_intror eq_refl)))as(Dc&Mc).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
change(eval s(Yez 72)=Some f)in Read.
rewrite(Ydg s tab 72 _ T Df Mf)in Read;injection Read as<-.
set(u:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(Tu:Ya u(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Fz:eval u YHK=Some(ValWord(n2w 0))).
{ cbn[YHK eval];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply(YaZ5 _ _ _ _ _ _ Fz)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last2&Read&Tail& ->).
change(eval u(Yez 64)=Some v)in Read.
rewrite(Ydg u tab 64 next Tu Dn Mn)in Read;injection Read as<-.
set(v:=set_var(strlit "next") (ValWord next)u)in*.
assert(Tv:Ya v(strlit "t")tab)by(apply Yat;[discriminate|exact Tu]).
assert(NoGrow:eval v YzS=Some(ValWord(n2w 0))).
{ unfold YzS;cbn[eval];rewrite(Ydg v tab 80 cap Tv Dc Mc);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "next"=strlit "next"))as[_|Bad];[|contradiction];cbn[ValWord word_cmp]. rewrite word_lo_w2n;destruct(N.ltb_spec(w2n cap) (w2n next));[lia|reflexivity]. }
apply(YaZ5 _ _ _ _ _ _ NoGrow)in Tail.
exact(globals_check_sound _ YAF YabW eq_refl v _ _ C Tail).
Qed.
Lemma YbWX {F} (s t:state 64 F)tab leaf free next size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydf s tab free next cap stride ->
YdE s tab keys nodes order pos size stride cap ->w2n leaf<=cap ->w2n pos<cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
ret=ValWord leaf/\ globals t=globals s/\ Ydf t tab free next cap stride/\
YdE t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(Lp:Yzx s tab leaf size stride keys nodes order pos cap).
{ assert(Times:w2n leaf*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzx;repeat first[assumption|split|lia]. }
destruct(YacC s t tab leaf size stride keys nodes order pos cap value ret C T I V Lp Run)as(New&Frame).
assert(Keep:forall off w,off+8<=88 ->off<>24 ->Yan s tab off w ->Yan t tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|rewrite Frame by assumption];assumption. }
split;[exact(YbW5 s t leaf ret I Run)|split;[exact(globals_check_sound _ YAF Y1e eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- assert(Succ:w2n(pos+n2w 1)%w=w2n pos+1)by(unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n pos+1<dimword 64);lia]).
unfold YdE;repeat first[assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem Y5j {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\ globals t=globals s/\ Ydf t tab(n2w 0) (next+n2w 1)%w cap stride/\
YdE t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWW entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YbWX pre fin tab next(n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Id&Gl&Hf&Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qxy.

Module QaAp.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy.
Theorem YbWY {F} (s t:state 64 F)tab nodes next cap bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YDT s tab next cap ->w2n next<=w2n cap ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\forall a,memory t a=initialized_word YbVy nodes next bit a
(if decide(a=(tab+n2w 64)%w)then Word(next+n2w 1)%w else memory s a).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaZ9 entry z tab next cap id eq_refl Head Bound Call)as(-> &Count&Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes)).
{ apply(Ydg _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w)by(intro Eq;pose proof(proj1(Ydn tab 40 64 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->);change(eval pre(Yez 40)=Some v)in Get;rewrite Read in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
destruct(YbW6 YbVy stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init)as(-> &Mem).
split;[reflexivity|intros a];change(memory(last)a=initialized_word YbVy nodes next bit a(if decide(a=(tab+n2w 64)%w)then Word(next+n2w 1)%w else memory s a));rewrite Mem;change(memory stores a)with(memory z a).
destruct(decide(a=(tab+n2w 64)%w))as[->|Ne];[unfold Yj in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End QaAp.

Module QaAq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Fixpoint YbWZ(p:prog 64):option(list(exp 64*mlstring)) :=
match p with
|Seq a b|If _ a b=>match YbWZ a,YbWZ b with
|Some l,Some h=>Some(l++h)%list|_,_=>None end
|panLang.Store addr(Var Local k)=>Some[(addr,k)]
|panLang.Return _|panLang.Skip=>Some[]|_=>None end.

Theorem YbWa {F} p:
forall writes,YbWZ p=Some writes ->forall(s t:state 64 F)r(P:word 64->word 64->Prop),
(forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)writes ->
exists dest w,eval u a=Some(ValWord dest) /\Ya u k w/\P dest w) ->
evaluate(p,s)=(r,t) ->
(forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w/\ P cell w) /\
(r=None ->locals t=locals s).
Proof.
induction p;cbn[YbWZ];intros writes Q st fin out P Facts Run;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as<- <-;split;[intro;left;reflexivity|auto].
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as<-.
destruct(Facts st e _ eq_refl(or_introl eq_refl))as(addr&w&A&W&Allowed).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite A,W in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);injection Run as<- <-;split;try(intro;reflexivity).
+intro cell;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Diff];[subst;right;exists w;auto|left;reflexivity].
+intro;left;reflexivity.
- destruct(YbWZ p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWZ p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[rr u]eqn:L.
destruct(IHp1 l eq_refl st u rr P ltac:(intros;apply Facts;[assumption|apply List.in_or_app;auto])L)as(First&Loc).
destruct rr as[v|];[injection Run as<- <-;auto|specialize(Loc eq_refl)].
destruct(IHp2 h eq_refl u fin out P ltac:(intros;apply Facts;[congruence|apply List.in_or_app;auto])Run)as(Last&More).
split;[intro cell;destruct(Last cell)as[E|W];[rewrite E;apply First|right;exact W]|intro E;rewrite(More E);exact Loc].
- destruct(YbWZ p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWZ p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| | ]|];try(injection Run as<- <-;split;[intro;left;reflexivity|auto]).
destruct(negb _);[apply(IHp1 l eq_refl st fin out P)|apply(IHp2 h eq_refl st fin out P)];try exact Run;
intros;apply Facts;[assumption|apply List.in_or_app;auto|assumption|apply List.in_or_app;auto].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as<- <-;split;[intro;left;reflexivity|auto|intro;left;reflexivity|auto|intro;left;reflexivity|auto].
all:discriminate.
Qed.
End QaAq.

Module Q0E.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QaAq QxG.
Definition YbWb:list(exp 64*mlstring):=[
(YHf(strlit "ni")(n2w 0),strlit "p");
(YHf(strlit "nl")(n2w 0),strlit "ni");
(YHf(strlit "n")(n2w 0),strlit "ni");
(YHf(strlit "ni")(n2w 8),strlit "nl");
(YHf(strlit "ni")(n2w 16),strlit "n");
(YHf(strlit "ni")(n2w 8),strlit "n");
(YHf(strlit "ni")(n2w 16),strlit "nl");
(QU.increment(strlit "t")(n2w 56),strlit "ni");
(YHf(strlit "p")(n2w 8),strlit "ni");
(YHf(strlit "p")(n2w 16),strlit "ni")].
Example checked_relink_terms:YbWZ YZS=Some YbWb.
Proof. vm_compute;reflexivity. Qed.

Definition YPF(tab nodes ni nl n p:word 64):list(word 64*word 64):=[
(YbO nodes ni(n2w 0),p);
(YbO nodes nl(n2w 0),ni);
(YbO nodes n(n2w 0),ni);
(YbO nodes ni(n2w 8),nl);
(YbO nodes ni(n2w 16),n);
(YbO nodes ni(n2w 8),n);
(YbO nodes ni(n2w 16),nl);
((tab+n2w 56)%w,ni);
(YbO nodes p(n2w 8),ni);
(YbO nodes p(n2w 16),ni)].
Theorem YbWc {F} (s t:state 64 F)tab nodes ni nl n p r:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YZS,s)=(r,t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(YPF tab nodes ni nl n p).
Proof.
intros T Nodes I Leaf Sub Parent Run.
refine(proj1(YbWa YZS _ checked_relink_terms s t r _ _ Run)).
intros u a k Loc In;unfold YbWb in In;cbn[List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:eexists;eexists;split;[first[eapply YB4;apply B;eassumption|apply Ybd;apply B;exact T]|split;[apply B;eassumption|unfold YPF;cbn[List.In];tauto]].
Qed.
End Q0E.

Module Q7O.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QRt Qxy QgP.
Theorem YbWd {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
YkI t nodes next 24(n2w(size*8)) /\ memory t(Yfl order pos)=panSem.Word next/\ Yfq t nodes next 16 pos.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWW entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:Yzx pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzx;repeat first[assumption|split|lia]. }
pose proof(YbWM pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
rewrite word_mul_n2w in Result;exact Result.
Qed.
End Q7O.

Module Qsp.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QRt QaAm QR4 Q7O Qxy QxG.
Definition YbWe {F} (t:state 64 F)tab keys nodes order pos idx size stride cap:=
YdE t tab keys nodes order(pos+n2w 1)%w size stride cap/\
Ydf t tab(n2w 0) (idx+n2w 1)%w cap stride/\ Yan t tab 56 idx/\
YqV t nodes(n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)) /\
memory t(Yfl order pos)=panSem.Word idx/\ Yfq t nodes idx 16 pos.
Lemma YbWf {F} (s t:state 64 F)tab keys nodes order pos idx size stride cap ret:
Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->w2n idx<=cap ->w2n pos<=cap ->
YdE s tab keys nodes order(pos+n2w 1)%w size stride cap ->
Ydf s tab(n2w 0) (idx+n2w 1)%w cap stride ->
YkI s nodes idx 24(n2w(size*8)) ->memory s(Yfl order pos)=panSem.Word idx ->Yfq s nodes idx 16 pos ->
evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\ YbWe t tab keys nodes order pos idx size stride cap.
Proof.
intros T I Ix P Layout Head Tag Entry Back Run.
destruct Layout as(R&KL&KR&PC&Width&L&S&K&N&C&O).
destruct(YbWQ s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)
as(ns&ord&capacity&_&_&_&_&_&NewN&NewO&Root&Order&Tree).
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbH _ _ _(Var Local(strlit "nl"))_ _(Ybd _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yj;rewrite Other;[exact Old|]].
intro Eq;apply Ydn in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yan u tab 40 ns)in NewN;change(Yan u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as<-;injection EO as<-.
split;[exact(proj2(Ybj _ _ _ _ Put))|].
split;[unfold YdE;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
assert(Apart:(tab+n2w 56)%w<>YbO nodes idx(n2w 16)).
{ apply(Yy7 tab nodes cap idx(n2w 16)56);[destruct R as(Lo&NR&OR);unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity]. }
assert(BackU:Yfq u nodes idx 16 pos)by(unfold Yfq;rewrite Other by congruence;exact Back).
split;[|exact(conj Root(conj Tree(conj Order BackU)))].
intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
Qed.
Lemma YbWg {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ YbWe t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
destruct(YbWd entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag&Order&Back).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(YbWf pre u tab keys nodes order pos idx size stride cap ret ltac:(apply Yat;[discriminate|exact T]) (YaS _ _ _)Ix ltac:(lia)Lay H Tag Order Back Tail)as(Out&All).
split;[change(globals u=globals s);rewrite Out;exact G|exact All].
Qed.
End Qsp.

Module QeT.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac Qsp.
Theorem YbWh {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ YbWe t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyK entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ymm YrC panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrC,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab(n2w 0)idx cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab keys nodes order pos size stride cap)by
(change(YdE z tab keys nodes order pos size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
destruct(YbWg st0 fin tab idx size stride keys nodes order pos cap value ret
(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Globals&Result).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|exact Result].
Qed.
End QeT.

Module QaAr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Definition YbWi(tab nodes i:word 64)off:=(tab+n2w 24)%w<>YbO nodes i(n2w off).
Lemma YbWj {F} (entry:state 64 F)tab nodes key i off src v:
YbWi tab nodes i off ->Ya entry(strlit "nodes")nodes ->Ya entry key i ->Ya entry src v ->
Yaa1 entry tab(panLang.Store(YHf key(n2w off))(Var Local src)).
Proof.
intros Diff Nodes Index Value s t Loc Put;split;[exact(eq_trans(proj1(Ybj _ _ _ _ Put))Loc)|].
assert(N:Ya s(strlit "nodes")nodes)by(unfold Ya;rewrite Loc;exact Nodes).
assert(K:Ya s key i)by(unfold Ya;rewrite Loc;exact Index).
assert(V:eval s(Var Local src)=Some(ValWord v))by(cbn[eval];rewrite Loc;exact Value).
destruct(YbH _ _ _ _ _ _(YB4 s _ _ _ _ N K)V Put)as(_&_&Other).
apply Other;exact Diff.
Qed.
Lemma YbWk {F} (entry:state 64 F)tab nodes key i off p:
YbWi tab nodes i off ->Ya entry(strlit "nodes")nodes ->Ya entry key i ->
Yaa1 entry tab(panLang.Store(YHf key(n2w off))(panLang.Load One p)).
Proof.
intros Diff Nodes Index s t Loc Put;split;[exact(eq_trans(proj1(Ybj _ _ _ _ Put))Loc)|].
unfold Yj;eapply YaXM;[apply(YB4 s key nodes i);unfold Ya;rewrite Loc;assumption|exact Put|exact Diff].
Qed.
Definition YbWl tab nodes p g sibling:=
YbWi tab nodes sibling 0/\YbWi tab nodes g 8/\YbWi tab nodes g 16/\YbWi tab nodes p 0.
Lemma YbWm {F} (entry:state 64 F)tab nodes p g sibling:
YbWl tab nodes p g sibling ->
Ya entry(strlit "nodes")nodes ->Ya entry(strlit "t")tab ->
Ya entry(strlit "p")p ->Ya entry(strlit "g")g ->Ya entry(strlit "s")sibling ->
Yaa1 entry tab YaYR.
Proof.
intros(S&G8&G16&P)Nodes T Parent Grand Sibling.
apply Yaa2;[eapply YbWj;[exact S|exact Nodes|exact Sibling|exact Grand]|].
apply Yaa2;[apply Yaa3|].
- eapply Yaa4;[frame_offsets|exact T|exact Sibling].
- apply Yaa3;eapply YbWj;[exact G8|exact Nodes|exact Grand|exact Sibling|exact G16|exact Nodes|exact Grand|exact Sibling].
- apply Yaa2;[eapply YbWk;[exact P|exact Nodes|exact Parent]|].
eapply Yaa4;[frame_offsets|exact T|exact Parent].
Qed.
End QaAr.

Module QaAs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr.
Theorem YbWn {F} (s t:state 64 F)tab nodes leaf p g left right:
YbWl tab nodes p g(if bool_decide(left=leaf)then right else left) ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
Yfq s nodes leaf 0 p ->Yfq s nodes p 0 g ->Yfq s nodes p 8 left ->Yfq s nodes p 16 right ->
evaluate(YaY6,s)=(None,t) ->Yj t tab 24=Yj s tab 24.
Proof.
intros Safe T B L Mp Mg Ml Mr E.
destruct(YaYV _ _ _ _ _ _ _ B L Mp Mg Ml E)as(z&R&Mz).
set(pre:=YaYU s p g left)in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(YaYS,pre))as[[r|]u]eqn:U in R;[discriminate R|].
assert(B0:Ya pre(strlit "nodes")nodes)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact B).
assert(T0:Ya pre(strlit "t")tab)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact T).
assert(L0:Ya pre(strlit "leaf")leaf)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact L).
assert(P0:Ya pre(strlit "p")p)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);apply YaS).
assert(G0:Ya pre(strlit "g")g)by(unfold pre,YaYU;apply Yat;[discriminate|apply YaS]).
assert(S0:Ya pre(strlit "s")left)by apply YaS.
pose proof(YaYW _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U)as ->.
destruct(bool_decide(left=leaf)).
- set(new:=set_var(strlit "s") (ValWord right)pre)in R.
assert(C:Yaa1 new tab YaYR).
{ apply(YbWm _ _ _ _ _ _ Safe);try(apply Yat;[discriminate|assumption]);apply YaS. }
destruct(C _ _ eq_refl R)as[_ Z];unfold Yj in*;rewrite<-Mz;exact Z.
- destruct(YbWm _ _ _ _ _ _ Safe B0 T0 P0 G0 S0 _ _ eq_refl R)as[_ Z].
unfold Yj in*;rewrite<-Mz;exact Z.
Qed.
Theorem YbWo {F} (s t:state 64 F)tab nodes leaf p g left right test val:
YbWi tab nodes leaf 0 ->YbWl tab nodes p g(if bool_decide(left=leaf)then right else left) ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
Yfq s nodes leaf 0 p ->Yfq s nodes p 0 g ->Yfq s nodes p 8 left ->Yfq s nodes p 16 right ->
eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=false ->
evaluate(YaY0,s)=(Some(panSem.Return val),t) ->Yj t tab 24=Yj s tab 24.
Proof.
intros Leaf Safe T B L Mp Mg Ml Mr Guard No E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Guard in E;cbn[ValWord]in E;rewrite No in E.
destruct(evaluate(YaY6,s))as[[r|]u]eqn:Rep in E.
{ injection E as -> ->;exact(False_ind _(Yio YaY6 eq_refl _ _ _ Rep)). }
pose proof(YbWn _ _ _ _ _ _ _ _ _ Safe T B L Mp Mg Ml Mr Rep)as Count.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Ybk(strlit "t")YaY6 eq_refl _ _ _ Rep Logic.I);exact T).
assert(Lu:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite(Ybk(strlit "leaf")YaY6 eq_refl _ _ _ Rep Logic.I);exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite(Ybk(strlit "nodes")YaY6 eq_refl _ _ _ Rep Logic.I);exact B).
unfold Yj;rewrite(YaY8 _ _ _ _ _ _ Tu Lu(YB4 u _ _ _(n2w 0)Bu Lu)E).
- exact Count.
- exact Leaf.
- frame_offsets.
Qed.
End QaAs.

Module QaAt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG.
Lemma YbWp {F} (s:state 64 F)tab idx:
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->Yan s tab 56 idx ->
eval s YaY4=Some(ValWord(n2w 1)).
Proof.
intros T I[D R];change(eval s(Cmp Equal(Var Local(strlit "leaf")) (Yez 56))=Some(ValWord(n2w 1))).
cbn[eval];rewrite I,(Ydg s tab 56 idx T D R);cbn[ValWord word_cmp].
assert(Same:bool_decide(idx=idx)=true)by(apply bool_decide_spec;reflexivity);rewrite Same;reflexivity.
Qed.

Theorem YbWq {F} (s t:state 64 F)tab nodes idx free cap ret:
Yvc tab nodes cap ->w2n idx<=cap ->Ya s(strlit "t")tab ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")idx ->
Yan s tab 56 idx ->Yan s tab 72 free ->
evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->
Yan t tab 56(n2w 0) /\ Yan t tab 72 idx/\
Yfq t nodes idx 0 free/\
(forall addr,addr<>(tab+n2w 56)%w ->addr<>(tab+n2w 72)%w ->addr<>YbO nodes idx(n2w 0) ->
memory t addr=memory s addr).
Proof.
intros Sep Ix T B I Root Free Run.
pose proof(YbWp s tab idx T I Root)as Test.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Test in Run.
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)),s))as[[r|]u]eqn:Clear in Run.
{ injection Run as -> ->;exfalso;exact(Yio(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))eq_refl _ _ _ Clear). }
destruct(YbH s u _(panLang.Const(n2w 0))_(n2w 0) (Ybd s _ _(n2w 56)T)eq_refl Clear)as(_&RootU&OtherU).
destruct(YcO _ _ _ _ _ _ Run)as(v&Chain&Tail).
pose proof(proj1(Ybj _ _ _ _ Clear))as Lu.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "leaf")idx)by(unfold Ya;rewrite Lu;exact I).
assert(Du:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Clear)).
assert(Fu:eval u(Yez 72)=Some(ValWord free)).
{ apply(Ydg u tab 72 free Tu);[rewrite Du;exact(proj1 Free)|unfold Yj;rewrite OtherU;[exact(proj2 Free)|frame_offsets]]. }
destruct(YbH _ _ _ _ _ _(YB4 u _ _ _(n2w 0)Bu Iu)Fu Chain)as(_&Link&OtherV).
pose proof(proj1(Ybj _ _ _ _ Chain))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Iv:Ya v(strlit "leaf")idx)by(unfold Ya;rewrite Lv;exact Iu).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Head&End).
destruct(YbH v z _(Var Local(strlit "leaf"))_ _(Ybd v _ _(n2w 72)Tv)Iv Head)as(_&New&OtherZ).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Dom:memaddrs z=memaddrs u)by(rewrite(proj1(evaluate_invariants _ _ _ _ Head)),(proj1(evaluate_invariants _ _ _ _ Chain));reflexivity).
assert(F56:(tab+n2w 56)%w<>YbO nodes idx(n2w 0))by exact(Yy7 tab nodes cap idx(n2w 0)56 Sep Ix ltac:(reflexivity)ltac:(reflexivity)).
assert(F72:(tab+n2w 72)%w<>YbO nodes idx(n2w 0))by exact(Yy7 tab nodes cap idx(n2w 0)72 Sep Ix ltac:(reflexivity)ltac:(reflexivity)).
split;[split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dom,Du;exact(proj1 Root)|change(memory z(tab+n2w 56)%w=panSem.Word(n2w 0));rewrite OtherZ,OtherV;[exact RootU|exact F56|frame_offsets]]|].
split;[split;[change(memaddrs z(tab+n2w 72)%w);rewrite Dom,Du;exact(proj1 Free)|exact New]|].
split;[change(memory z(YbO nodes idx(n2w 0))=panSem.Word free);rewrite OtherZ by congruence;exact Link|].
intros addr A B' C;change(memory z addr=memory s addr);rewrite OtherZ,OtherV,OtherU by assumption;reflexivity.
Qed.
End QaAt.

Module QaAu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG QaAt.
Lemma YbWr {F} (s:state 64 F)pos:
Ya s(strlit "pos")pos ->Ya s(strlit "count")pos ->
evaluate(Y2B,s)=(None,s).
Proof.
intros P C;rewrite evaluate_eqn;cbn[Y2B YaXz site Yh guestFn_htab_del panLang.body evaluate_body eval].
rewrite P,C;cbn[ValWord word_cmp].
assert(Same:bool_decide(pos=pos)=true)by(apply bool_decide_spec;reflexivity);rewrite Same.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem YbWs {F} (s t:state 64 F)tab nodes idx free cap ret:
Yvc tab nodes cap ->w2n idx<=cap ->Ya s(strlit "t")tab ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")idx ->Ya s(strlit "pos")(n2w 0) ->
Yan s tab 24(n2w 1) ->Yan s tab 56 idx ->Yan s tab 72 free ->
evaluate(YaXz,s)=(Some(panSem.Return ret),t) ->
Yan t tab 24(n2w 0) /\ Yan t tab 56(n2w 0) /\
Yan t tab 72 idx/\ Yfq t nodes idx 0 free/\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>YbO nodes idx(n2w 0) ->memory t a=memory s a).
Proof.
intros Sep Ix T B I P Count Root Free Run.
pose proof(Ydg s tab 24(n2w 1)T(proj1 Count) (proj2 Count))as Read.
rewrite YaY2 in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&V&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V;rewrite Read in V;change(Some(ValWord(n2w 0))=Some v)in V;injection V as<-.
set(start:=set_var(strlit "count")(ValWord(n2w 0))s)in*.
assert(C:Ya start(strlit "count")(n2w 0))by apply YaS.
assert(Ts:Ya start(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(YbWr start(n2w 0)ltac:(apply Yat;[discriminate|exact P])C)in Rest.
destruct(YcO _ _ _ _ _ _ Rest)as(u&Put&Repair).
destruct(YbH start u _(Var Local(strlit "count"))_ _(Ybd _ _ _(n2w 24)Ts)C Put)as(_&New&Frame).
pose proof(proj1(Ybj _ _ _ _ Put))as L.
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as D.
assert(R:Yan u tab 56 idx)by(split;[rewrite D;exact(proj1 Root)|unfold Yj;rewrite Frame by frame_offsets;exact(proj2 Root)]).
assert(F0:Yan u tab 72 free)by(split;[rewrite D;exact(proj1 Free)|unfold Yj;rewrite Frame by frame_offsets;exact(proj2 Free)]).
destruct(YbWq u last tab nodes idx free cap ret Sep Ix ltac:(unfold Ya;rewrite L;exact Ts)
ltac:(unfold Ya;rewrite L;apply Yat;[discriminate|exact B])
ltac:(unfold Ya;rewrite L;apply Yat;[discriminate|exact I])R F0 Repair)
as(Zero&Head&Link&Other).
split;[split;[change(memaddrs last(tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),D;exact(proj1 Count)|]|split;[exact Zero|split;[exact Head|split;[exact Link|]]]].
- change(memory last(tab+n2w 24)%w=panSem.Word(n2w 0));rewrite Other;[exact New|frame_offsets|frame_offsets|exact(YaYA tab nodes cap idx(n2w 0)Sep Ix ltac:(reflexivity))].
- intros a A B' C' N;change(memory last a=memory s a);rewrite Other,Frame by assumption;reflexivity.
Qed.
End QaAu.

Module QaAv.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Lemma YbWt {F} (s t:state 64 F)key:
key<>strlit "b" ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Diff E.
let p:=eval cbv[leaf_body Yh guestFn_htab_find_leaf panLang.body]in leaf_body in change leaf_body with p in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e)as[v|]end;try discriminate E.
destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in*;destruct(evaluate(Seq p q,inner))as[r u]eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g)as[[[w]| | ]|]in R end;try discriminate R.
destruct(negb _)in R.
- rewrite(evaluate_eqn panLang.Break)in R;injection R as<-.
change(FLOOKUP(res_var(locals inner) (strlit "b",FLOOKUP(locals s) (strlit "b")))key=FLOOKUP(locals s)key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(Yio q eq_refl _ _ _ R)end.
Qed.

Lemma YbWu {F} (s t:state 64 F)nodes bits live tag i:
YqV s nodes bits live tag ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->
evaluate(YAh,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YAh with(While(YBz(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YBz(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yli res=true ->exists child,live child/\ Ya u(strlit "n")child/\
YqV u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YaYZ(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;
split;[assumption|split;[apply YaS|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWt _ _(strlit "n")ltac:(discriminate)E);exact I|exact Live].
Qed.

Import QgM QYL QcN Qay QaZ QaH.
Theorem YbWv {F} (s t:state 64 F)tab bytes nodes root live tag ret:
Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->
Yan s tab 56 root ->YqV s nodes(bytes*n2w 8)%w live tag ->live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i/\ live i.
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydg s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(Yez 40)=Some ptr)in Read;rewrite(Ydg one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(Yez 56)=Some i)in Read;rewrite(Ydg two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydq YAh(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y8D(strlit "t")YAh eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YbWu entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf&L&Valid).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QaAv.

Module QaAw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG QaAt QaAu QaAv QgP Qac.
Lemma YbWw {F} g p(s t:state 64 F):
evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;
cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E;destruct(negb _)in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.

Theorem YbWx {F} (s t:state 64 F)tab nodes root bytes pos:
code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->
Yan s tab 40 nodes ->Yan s tab 56 root ->
YqV s nodes(bytes*n2w 8)%w(fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
Yfq s nodes root 16 pos ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(entry fin:state 64 F),Yl entry=Yl s/\ Yl fin=Yl t/\
Ya entry(strlit "t")tab/\Ya entry(strlit "leaf")root/\Ya entry(strlit "nodes")nodes/\
Ya entry(strlit "pos")pos/\evaluate(YaXz,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Pos Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in*end.
destruct(YbWv findst z tab bytes nodes root(fun i=>i=root) (fun _=>(bytes*n2w 8)%w)val eq_refl Len Ns Root Tree eq_refl Call)as(i& -> & ->).
pose proof(YyK findst z _ Code Call)as F1.
apply YbWw in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys&last3&_&K& ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in*end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")root)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ K)as(args&body&env&shape&result&cmp&out&_&Look&Compare&Body& ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in*end.
pose proof(Y0J cmpentry cmp _ Ck Compare)as F2.
apply YbWw in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in*end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yat;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")root)by(apply Yat;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&last&Read&More& ->).
change(eval compared(Yez 40)=Some ptr)in Read.
assert(Ptr:Yan compared tab 40 nodes)by(unfold Yan,Yj;rewrite Mem,Dom;exact Ns).
rewrite(Ydg _ _ _ _ Tc(proj1 Ptr) (proj2 Ptr))in Read;injection Read as<-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared)in*.
destruct(returned_decl _ _ _ _ _ _ _ More)as(p&fin&ReadPosition&Final& ->).
assert(Ip:Ya pre(strlit "leaf")root)by(apply Yat;[discriminate|exact Ic]).
assert(P:Yfq pre nodes root 16 pos)by(unfold Yfq;change(memory pre)with(memory compared);rewrite Mem;exact Pos).
destruct p as[[w]| | ];[| |];pose proof(YaYT pre(strlit "leaf")nodes root 16 pos _(YaS _ _ _)Ip P ReadPosition)as Eq;try discriminate Eq.
injection Eq as ->.
exists(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Fr|split;[reflexivity|]].
split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Tc]]|split;[apply Yat;[discriminate|exact Ip]|split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|exact Final]]]].
Qed.
End QaAw.

Module QRX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG QaAt QaAu QaAv QgP Qac QaAw.
Theorem YbWy {F} (s t:state 64 F)tab nodes root bytes free cap:
code s=Yi ->Ya s(strlit "t")tab ->Yvc tab nodes cap ->w2n root<=cap ->
Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->
Yan s tab 24(n2w 1) ->Yan s tab 72 free ->
YqV s nodes(bytes*n2w 8)%w(fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
Yfq s nodes root 16(n2w 0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yan t tab 24(n2w 0) /\Yan t tab 56(n2w 0) /\Yan t tab 72 root/\
Yfq t nodes root 0 free/\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>YbO nodes root(n2w 0) ->memory t a=memory s a).
Proof.
intros Code T Sep Ix Len Ns Root Count Free O Pos Run.
destruct(YbWx s t tab nodes root bytes(n2w 0)Code T Len Ns Root O Pos Run)
as(entry&fin&FE&FT&Te&Le&Ne&Pe&Stage).
pose proof(f_equal(@memory 64 F)FE:memory entry=memory s)as ME.
pose proof(f_equal(@memaddrs 64 F)FE:memaddrs entry=memaddrs s)as DE.
pose proof(f_equal(@memory 64 F)FT:memory fin=memory t)as MT.
pose proof(f_equal(@memaddrs 64 F)FT:memaddrs fin=memaddrs t)as DT.
assert(At:forall off w,Yan s tab off w ->Yan entry tab off w)
by(unfold Yan,Yj;intros;rewrite ME,DE;assumption).
pose proof(YbWs entry fin tab nodes root free cap _ Sep Ix Te Ne Le Pe
(At _ _ Count) (At _ _ Root) (At _ _ Free)Stage)as Removed.
unfold Yan,Yfq,Yj in*;rewrite MT,DT,ME in Removed;exact Removed.
Qed.
End QRX.

Module QaAx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG QaAt Qec QaAu.
Definition YbWz key:exp 64:=Op Add[Var Local(strlit "order");Panop Mul[Var Local key;panLang.Const(n2w 8)]].
Lemma YbX0 {F} (s:state 64 F)order key i:
Ya s(strlit "order")order ->Ya s key i ->
eval s(YbWz key)=Some(ValWord(Yfl order i)).
Proof.
intros O I;cbn[YbWz eval extra.OPT_MMAP];rewrite O,I;
change(Some(ValWord(order+((i*n2w 8)+n2w 0))%w)=Some(ValWord(Yfl order i)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YbX1:=match Y2B with If _(Dec _ _ _(Dec _ _ _ p))_=>p|_=>panLang.Skip end.
Definition YbX2:=Dec(strlit "moved")One(panLang.Load One(YbWz(strlit "count")))YbX1.
Definition YbX3:=Dec(strlit "order")One(Yez 48)YbX2.
Lemma YbX4:Y2B=If(Cmp NotEqual(Var Local(strlit "pos"))(Var Local(strlit "count")))YbX3 panLang.Skip.
Proof. reflexivity. Qed.

Lemma YbX5 {F} (s t:state 64 F)tab nodes order pos last moved:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->
Ya s(strlit "count")last ->Yan s tab 48 order ->
memory s(Yfl order last)=panSem.Word moved ->
evaluate(Y2B,s)=(None,t) ->
forall addr,(addr<>Yfl order pos ->addr<>YbO nodes moved(n2w 16) ->memory t addr=memory s addr) /\
(memory t addr=memory s addr \/memory t addr=panSem.Word pos \/memory t addr=panSem.Word moved).
Proof.
intros T B P C[D Ord]Old Run cell.
destruct(decide(pos=last))as[->|Ne].
{ rewrite(YbWr s last P C)in Run;injection Run as<-;auto. }
rewrite YbX4,evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite P,C in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(YbX3,s)=(None,t))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(ptr&fin&Read&Next& ->).
change(eval s(Yez 48)=Some ptr)in Read;rewrite(Ydg _ _ _ _ T D Ord)in Read;injection Read as<-.
set(one:=set_var(strlit "order")(ValWord order)s)in*.
destruct(YdU _ _ _ _ _ _ Next)as(v&out&Read&Stores& ->).
assert(Co:Ya one(strlit "count")last)by(apply Yat;[discriminate|exact C]).
change(eval one(panLang.Load One(YbWz(strlit "count")))=Some v)in Read.
cbn[eval]in Read;rewrite(YbX0 one order _ last(YaS _ _ _)Co)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
change(memory one)with(memory s)in Read;rewrite Old in Read;injection Read as<-.
set(two:=set_var(strlit "moved")(ValWord moved)one)in*.
assert(O:Ya two(strlit "order")order)by(apply Yat;[discriminate|apply YaS]).
assert(P2:Ya two(strlit "pos")pos)by(repeat(apply Yat;[discriminate|]);exact P).
assert(B2:Ya two(strlit "nodes")nodes)by(repeat(apply Yat;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn[YbX1 Y2B YaXz site Yh guestFn_htab_del panLang.body evaluate_body]in Stores;rewrite fix_clock_evaluate in Stores.
change(set_var(strlit "moved")(Val(Word moved))one)with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two))as[[rr|]u]eqn:First in Stores end;try discriminate Stores.
destruct(YbH two u _(Var Local(strlit "moved"))_ _(YbX0 two order _ pos O P2) (YaS _ _ _)First)as(_&Written&Rest).
pose proof(proj1(Ybj _ _ _ _ First))as L.
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite L;exact B2).
assert(Mu:Ya u(strlit "moved")moved)by(unfold Ya;rewrite L;exact(YaS one _ _)).
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite L;exact P2).
destruct(YbH u out _(Var Local(strlit "pos"))_ _(YB4 u _ _ _(n2w 16)Bu Mu)Pu Stores)as(_&Second&Frame).
split;[intros A B';change(memory out cell=memory s cell);rewrite Frame,Rest by assumption;reflexivity|].
change(memory out cell=memory s cell \/memory out cell=Word pos \/memory out cell=Word moved).
destruct(decide(cell=YbO nodes moved(n2w 16)))as[->|Other];[auto|rewrite Frame by exact Other].
destruct(decide(cell=Yfl order pos))as[->|Diff];[auto|rewrite Rest by exact Diff;left;reflexivity].
Qed.
End QaAx.

Module Qjc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs.
Definition Ykd {F} (s:state 64 F)nodes i off:word 64:=
match memory s(YbO nodes i(n2w off))with Word w=>w end.
Lemma YbX6 {F} (s:state 64 F)nodes i off:
Yfq s nodes i off(Ykd s nodes i off).
Proof. unfold Yfq,Ykd;destruct(memory s _);reflexivity. Qed.
Definition YbX7(tab nodes i:word 64)off:=bool_decide((tab+n2w 24)%w<>YbO nodes i(n2w off)).
Definition YbX8 {F} (s:state 64 F)tab nodes leaf(test:word 64):bool:=
YbX7 tab nodes leaf 0&&
(negb(bool_decide(test=n2w 0)) ||
let p:=Ykd s nodes leaf 0 in let g:=Ykd s nodes p 0 in
let l:=Ykd s nodes p 8 in let sib:=if bool_decide(l=leaf)then Ykd s nodes p 16 else l in
YbX7 tab nodes sib 0&&YbX7 tab nodes g 8&&YbX7 tab nodes g 16&&YbX7 tab nodes p 0).
Lemma YbX9 {F} (s t:state 64 F)tab nodes leaf test v:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
eval s YaY4=Some(ValWord test) ->YbX8 s tab nodes leaf test=true ->
evaluate(YaY0,s)=(Some(panSem.Return v),t) ->Yj t tab 24=Yj s tab 24.
Proof.
intros T B L G Safe Run;unfold YbX8 in Safe;apply Bool.andb_true_iff in Safe as[Leaf Other].
unfold YbX7 in Leaf;apply bool_decide_spec in Leaf.
destruct(negb(bool_decide(test=n2w 0)))eqn:D.
- exact(YaY9 s t tab leaf _ test v T L(YB4 s _ _ _(n2w 0)B L)Leaf G D Run).
- cbn[orb]in Other.
eapply YbWo;[exact Leaf| |exact T|exact B|exact L|apply YbX6|apply YbX6|apply YbX6|apply YbX6|exact G|exact D|exact Run].
repeat rewrite Bool.andb_true_iff in Other;unfold YbX7 in Other;repeat rewrite bool_decide_spec in Other.
unfold YbWl;tauto.
Qed.
End Qjc.

Module QaAy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB Qjc QaAr.
Lemma YbXA tab nodes cap i off:Yvc tab nodes cap ->w2n i<=cap ->off<32 ->
YbX7 tab nodes i off=true.
Proof.
intros Sep I O;apply bool_decide_spec;apply(YaYA tab nodes cap);[exact Sep|exact I|].
rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia].
Qed.
Theorem YbXB {F} (s:state 64 F)tab nodes leaf test cap:
Yvc tab nodes cap ->w2n leaf<=cap ->
(test=n2w 0 ->let p:=Ykd s nodes leaf 0 in let g:=Ykd s nodes p 0 in
let l:=Ykd s nodes p 8 in let sib:=if bool_decide(l=leaf)then Ykd s nodes p 16 else l in
w2n p<=cap/\w2n g<=cap/\w2n sib<=cap) ->YbX8 s tab nodes leaf test=true.
Proof.
intros Sep Leaf Bounds;unfold YbX8;apply Bool.andb_true_iff;split;[apply(YbXA _ _ cap);[exact Sep|exact Leaf|lia]|].
destruct(bool_decide(test=n2w 0))eqn:E;[apply bool_decide_spec in E|reflexivity].
cbn[negb orb];destruct(Bounds E)as(P&G&S).
repeat rewrite Bool.andb_true_iff;repeat split;apply(YbXA _ _ cap);assumption||lia.
Qed.
End QaAy.

Module QaAz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB Qjc.
Definition YbXC:=match YaY0 with Seq p _=>p|_=>panLang.Skip end.
Lemma YbXD {F} (s t:state 64 F)v:evaluate(YaY0,s)=(Some(panSem.Return v),t) ->
exists nodes leaf test,Ya s(strlit "nodes")nodes/\Ya s(strlit "leaf")leaf/\eval s YaY4=Some(ValWord test).
Proof.
intros Run;change(evaluate(Seq YbXC YaY7,s)=(Some(panSem.Return v),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YbXC,s))as[[out|]u]eqn:C in Run.
{ injection Run as -> <-;exfalso;exact(Yio YbXC eq_refl _ _ _ C). }
assert(G:exists w,eval s YaY4=Some(ValWord w)).
{ change(evaluate(If YaY4(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))YaY6,s)=(None,u))in C.
rewrite(evaluate_eqn(If _ _ _))in C;cbn[evaluate_body]in C.
destruct(eval s YaY4)as[[[w]| | ]|]eqn:G;try discriminate C;exists w;reflexivity. }
destruct G as[test G];destruct(YcO _ _ _ _ _ _ Run)as(x&Store&_).
assert(Inputs:exists nodes leaf,Ya u(strlit "nodes")nodes/\Ya u(strlit "leaf")leaf).
{ change(evaluate(panLang.Store(YHf(strlit "leaf")(n2w 0))(Yez 72),u)=(None,x))in Store.
rewrite evaluate_eqn in Store;cbn[evaluate_body YHf eval extra.OPT_MMAP]in Store.
destruct(FLOOKUP(locals u)(strlit "nodes"))as[[[nodes]| | ]|]eqn:N;
destruct(FLOOKUP(locals u)(strlit "leaf"))as[[[leaf]| | ]|]eqn:L;try discriminate Store.
exists nodes,leaf;auto. }
destruct Inputs as(nodes&leaf&N&L);exists nodes,leaf,test;split;[|split;[|exact G]];
unfold Ya in*;[rewrite<-(Ybk(strlit "nodes")YbXC eq_refl s u None C I)|rewrite<-(Ybk(strlit "leaf")YbXC eq_refl s u None C I)];assumption.
Qed.
End QaAz.

Module QkV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG QaAt Qec QaAu Qae QaAx QaAy Qjc.
Lemma YMy(order pos:word 64)cap:
w2n order+(cap+1)*8<=w2n Yz ->w2n pos<=cap ->
w2n(Yfl order pos)=w2n order+w2n pos*8.
Proof.
intros Room Ix;change(w2n order+(cap+1)*8<=2952790016)in Room.
unfold Yfl,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YbXE tab nodes order cap i moved pos off:
YlW tab nodes order cap ->w2n i<=cap ->w2n moved<=cap ->w2n pos<=cap ->off<32 ->
YbO nodes i(n2w off)<>Yfl order pos/\
(off<>16 ->YbO nodes i(n2w off)<>YbO nodes moved(n2w 16)).
Proof.
intros(Lo&NR&OR)Ix M P O.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(YbO nodes i(n2w off))=w2n nodes+w2n i*32+off)by(rewrite(Yq7 nodes i(n2w off)cap Fit Ix ltac:(lia)),Of;reflexivity).
split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite A,(YMy order pos cap OR P)in Eq;lia.
- intros Ne Eq;apply(f_equal w2n)in Eq;rewrite A,(Yq7 nodes moved(n2w 16)cap Fit M ltac:(reflexivity))in Eq.
change(w2n(n2w 16:word 64))with 16 in Eq;destruct(N.lt_trichotomy(w2n i) (w2n moved))as[Less|[Same|More]];lia.
Qed.
Definition YbXF {F} (s:state 64 F)nodes leaf cap:=
let p:=Ykd s nodes leaf 0 in let g:=Ykd s nodes p 0 in let l:=Ykd s nodes p 8 in
let sib:=if bool_decide(l=leaf)then Ykd s nodes p 16 else l in
w2n p<=cap/\ w2n g<=cap/\ w2n sib<=cap.
Theorem YbXG {F} (s t:state 64 F)tab nodes order pos last moved leaf cap:
YlW tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "count")last ->
Yan s tab 48 order ->memory s(Yfl order last)=panSem.Word moved ->
YbXF s nodes leaf cap ->evaluate(Y2B,s)=(None,t) ->
YbXF t nodes leaf cap.
Proof.
intros R P M I T B L C Ord Last Old Run.
pose proof(YbX5 s t tab nodes order pos last moved T B L C Ord Last Run)as Changed.
assert(Same:forall i off,w2n i<=cap ->off<32 ->off<>16 ->Ykd t nodes i off=Ykd s nodes i off).
{ intros i off Ix Small Ne;destruct(YbXE _ _ _ _ _ _ _ _ R Ix M P Small)as(A&D).
unfold Ykd;rewrite(proj1(Changed _)A(D Ne));reflexivity. }
unfold YbXF in*;cbv zeta in*.
rewrite(Same leaf 0 I ltac:(reflexivity)ltac:(discriminate)).
set(p:=Ykd s nodes leaf 0)in*;destruct Old as(Parent&Grand&Sibling).
rewrite(Same p 0 Parent ltac:(reflexivity)ltac:(discriminate)),(Same p 8 Parent ltac:(reflexivity)ltac:(discriminate)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(Ykd s nodes p 8=leaf));[|exact Sibling].
destruct(proj2(Changed(YbO nodes p(n2w 16))))as[Eq|[Eq|Eq]];unfold Ykd in*;rewrite Eq;assumption.
Qed.
End QkV.

Module QaB0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.




Fixpoint bounded_write_block(keys:list mlstring)(p:prog 64):bool:=
match p with Seq a b|If _ a b=>bounded_write_block keys a&&bounded_write_block keys b
|panLang.Store _(Var Local k)=>List.existsb(fun x=>bool_decide(k=x))keys
|panLang.Return _|panLang.Skip=>true|_=>false end.
End QaB0.

Module QaB1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAs Qad QaH Qn8 QxG QaAt Qec QaAu Qae QaAx QaAy Qjc QaAz QkV QaB0 QaAr.
Theorem YbXH {F} (s t:state 64 F)tab nodes order pos current moved leaf root cap ret:
YlW tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->Ya s(strlit "pos")pos ->
Yan s tab 48 order ->Yan s tab 56 root ->Yan s tab 24 current ->
memory s(Yfl order(current-n2w 1)%w)=panSem.Word moved ->
(leaf<>root ->YbXF s nodes leaf cap) ->
evaluate(YaXz,s)=(Some(panSem.Return ret),t) ->
Yan t tab 24(current-n2w 1)%w.
Proof.
intros R P M I T B L Pos Ord Root Count Last Bounds Run.
pose proof R as(Lo&NR&OR).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
pose proof(Ydg s tab 24 current T(proj1 Count) (proj2 Count))as Read.
rewrite YaY2 in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&V&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V;rewrite Read in V;injection V as<-.
set(last:=(current-n2w 1)%w)in*;set(start:=set_var(strlit "count")(ValWord last)s)in*.
assert(Ts:Ya start(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bs:Ya start(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(Ps:Ya start(strlit "pos")pos)by(apply Yat;[discriminate|exact Pos]).
assert(Cs:Ya start(strlit "count")last)by apply YaS.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y2B,start))as[[r|]u]eqn:Sh in Rest.
{ injection Rest as -> ->;exfalso;exact(Yio Y2B eq_refl _ _ _ Sh). }
assert(Kept:forall k w,Ya start k w ->framed k Y2B=true ->Ya u k w).
{ intros k w H Safe;unfold Ya;rewrite(Ybk k Y2B Safe _ _ _ Sh Logic.I);exact H. }
assert(Tu:Ya u(strlit "t")tab)by exact(Kept _ _ Ts eq_refl).
destruct(YcO _ _ _ _ _ _ Rest)as(z&Put&Repair).
destruct(YbH u z _(Var Local(strlit "count"))_ _(Ybd u _ _(n2w 24)Tu) (Kept _ _ Cs eq_refl)Put)as(_&Written&Other).
pose proof(proj1(Ybj _ _ _ _ Put))as Loc.
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Loc;exact Tu).
assert(Bz:Ya z(strlit "nodes")nodes)by(unfold Ya;rewrite Loc;exact(Kept _ _ Bs eq_refl)).
assert(Lz:Ya z(strlit "leaf")leaf)by(unfold Ya;rewrite Loc;exact(Kept(strlit "leaf")leaf ltac:(apply Yat;[discriminate|exact L])eq_refl)).
assert(Dz:memaddrs z=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Sh));reflexivity).
assert(Rz:Yan z tab 56 root).
{ split;[rewrite Dz;exact(proj1 Root)|unfold Yj;rewrite Other by frame_offsets].
rewrite(proj1(YbX5 start u tab nodes order pos last moved Ts Bs Ps Cs Ord Last Sh _)).
- exact(proj2 Root).
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy order pos cap OR P)in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64))with 56 in Eq;
change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt order);rewrite N.mod_small in Eq by lia;lia.
- exact(Yy7 tab nodes cap moved(n2w 16)56 Sep M ltac:(reflexivity)ltac:(reflexivity)). }
destruct(YbXD z fin ret Repair)as(bn&id&test&BB&LL&G).
unfold Ya in BB,LL;rewrite Bz in BB;rewrite Lz in LL;injection BB as<-;injection LL as<-.
assert(Safe:YbX8 z tab nodes leaf test=true).
{ apply(YbXB z tab nodes leaf test cap Sep I);intro Zero.
assert(Ne:leaf<>root)by(intros<-;rewrite(YbWp z tab leaf Tz Lz Rz)in G;rewrite Zero in G;discriminate).
pose proof(YbXG start u tab nodes order pos last moved leaf cap R P M I Ts Bs Ps Cs Ord Last(Bounds Ne)Sh)as Old.
assert(K:forall i off,w2n i<=cap ->off<32 ->Ykd z nodes i off=Ykd u nodes i off).
{ intros i off Ix Small;unfold Ykd;rewrite Other;[reflexivity|intro Eq;pose proof(YbXA tab nodes cap i off Sep Ix Small)as H;unfold YbX7 in H;apply bool_decide_spec in H;congruence]. }
change(YbXF z nodes leaf cap);unfold YbXF in*;cbv zeta in*.
rewrite(K leaf 0 I ltac:(reflexivity));set(p:=Ykd u nodes leaf 0)in*.
destruct Old as(Bound&GBound&SBound);rewrite(K p 0 Bound ltac:(reflexivity)),(K p 8 Bound ltac:(reflexivity)),(K p 16 Bound ltac:(reflexivity));auto. }
split;[change(memaddrs fin(tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),Dz;exact(proj1 Count)|].
change(Yj fin tab 24=Word last);rewrite(YbX9 z fin tab nodes leaf test ret Tz Bz Lz G Safe Repair);exact Written.
Qed.
End QaB1.

Module QQM.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Import QaAv.
Lemma YbXI {F} (s t:state 64 F)nodes i bits b:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->
YkI s nodes i 24 b ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->b=bits.
Proof.
intros B I Bits(Val&Dom)E.
pose proof(YaYY s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YHf in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|discriminate E].
set(u:=set_var(strlit "b") (ValWord b)s)in*.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yat;[discriminate|exact Bits]).
change(set_locals(locals s|+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- now apply bool_decide_spec in Same.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(Yio q eq_refl _ _ _ Body)end.
Qed.
Lemma YbXJ {F} (s t:state 64 F)nodes bits live tag i:
YqV s nodes bits live tag ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->
evaluate(YAh,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf/\ (leaf=n2w 0 \/tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YAh with(While(YBz(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBz eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yli res=true ->exists child,live child/\ Ya u(strlit "n")child/\
YqV u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YaYZ(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;
split;[assumption|split;[apply YaS|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWt _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YbXI(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.

Import QgM QYL QcN Qay QaZ QaH.
Theorem Y9M {F} (s t:state 64 F)tab bytes nodes root live tag ret:
Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->
Yan s tab 56 root ->YqV s nodes(bytes*n2w 8)%w live tag ->live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i/\ live i/\ (i=n2w 0 \/tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydg s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(Yez 40)=Some ptr)in Read;rewrite(Ydg one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(Yez 56)=Some i)in Read;rewrite(Ydg two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydq YAh(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y8D(strlit "t")YAh eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YbXJ entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf&L&Valid&Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QQM.

Module QaB2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr QaAs Qad QaH Qn8 QxG QaAt QaAu QaAv QgP Qac QaAw QQM Qjc.
Theorem YbXK {F} (s t:state 64 F)tab nodes root bytes live tag:
code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->
Yan s tab 40 nodes ->Yan s tab 56 root ->
YqV s nodes(bytes*n2w 8)%w live tag ->live root ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf(entry fin:state 64 F),live leaf/\ leaf<>n2w 0/\ tag leaf=(bytes*n2w 8)%w/\ Yl entry=Yl s/\ Yl fin=Yl t/\
Ya entry(strlit "t")tab/\Ya entry(strlit "leaf")leaf/\Ya entry(strlit "nodes")nodes/\
Ya entry(strlit "pos")(Ykd s nodes leaf 16) /\evaluate(YaXz,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Live Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in*end.
destruct(Y9M findst z tab bytes nodes root live tag val eq_refl Len Ns Root Tree Live Call)as(i& -> &Valid&Terminal).
pose proof(YyK findst z _ Code Call)as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st)in Tail end.
assert(ReadZero:Ya checked(strlit "leaf")(n2w 0))by apply YaS.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval]in Tail;rewrite ReadZero in Tail;cbn[ValWord word_cmp]in Tail.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;destruct(_<=?_)in Tail;discriminate Tail. }
destruct Terminal as[Z|Terminal];[contradiction|].
apply YbWw in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys&last3&_&K& ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in*end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")i)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ K)as(args&body&env&shape&result&cmp&out&_&Look&Compare&Body& ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in*end.
pose proof(Y0J cmpentry cmp _ Ck Compare)as F2.
apply YbWw in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in*end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yat;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")i)by(apply Yat;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&last&Read&More& ->).
change(eval compared(Yez 40)=Some ptr)in Read.
assert(Ptr:Yan compared tab 40 nodes)by(unfold Yan,Yj;rewrite Mem,Dom;exact Ns).
rewrite(Ydg _ _ _ _ Tc(proj1 Ptr) (proj2 Ptr))in Read;injection Read as<-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared)in*.
destruct(returned_decl _ _ _ _ _ _ _ More)as(p&fin&ReadPosition&Final& ->).
assert(Ip:Ya pre(strlit "leaf")i)by(apply Yat;[discriminate|exact Ic]).
set(pos:=Ykd s nodes i 16).
assert(P:Yfq pre nodes i 16 pos)by(unfold Yfq;change(memory pre)with(memory compared);rewrite Mem;apply YbX6).
destruct p as[[w]| | ];[| |];pose proof(YaYT pre(strlit "leaf")nodes i 16 pos _(YaS _ _ _)Ip P ReadPosition)as Eq;try discriminate Eq.
injection Eq as ->.
exists i,(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Valid|split;[exact Nonzero|split;[exact Terminal|]]];split;[exact Fr|split;[reflexivity|]].
split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Tc]]|split;[apply Yat;[discriminate|exact Ip]|split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|exact Final]]]].
Qed.
End QaB2.

Module QaB3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAs Qad QaH Qn8 QxG QaAt Qec QaAu Qae QaAx QaAy Qjc QaAz QkV QaB0 QaAr QaB1 QaB2 QgP.
Definition YbXL {F} (s:state 64 F)tab current:Prop:=
exists nodes order root bytes cap live tag moved,
YlW tab nodes order cap/\ Yan s tab 0 bytes/\Yan s tab 40 nodes/\
Yan s tab 48 order/\Yan s tab 56 root/\
memory s(Yfl order(current-n2w 1)%w)=panSem.Word moved/\w2n moved<=cap/\
live root/\YqV s nodes(bytes*n2w 8)%w live tag/\
forall leaf,live leaf ->leaf<>n2w 0 ->tag leaf=(bytes*n2w 8)%w ->
w2n leaf<=cap/\ w2n(Ykd s nodes leaf 16)<=cap/\ (leaf<>root ->YbXF s nodes leaf cap).

Lemma YbXM {F} (s t:state 64 F)tab current:
memory t=memory s ->memaddrs t=memaddrs s ->YbXL s tab current ->YbXL t tab current.
Proof.
intros M D;unfold YbXL,Yan,Yj,YqV,YkI,Yfq,YbXF,Ykd;rewrite M,D;auto.
Qed.
Theorem YbXN {F} (s t:state 64 F)tab current:
code s=Yi ->Ya s(strlit "t")tab ->Yan s tab 24 current ->
YbXL s tab current ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yan t tab 24(current-n2w 1)%w.
Proof.
intros Code T Count(nodes&order&root&bytes&cap&live&tag&moved&R&Len&Ns&Ord&Root&Last&M&Live&O&Indices)Run.
destruct(YbXK s t tab nodes root bytes live tag Code T Len Ns Root O Live Run)
as(leaf&entry&fin&Valid&NZ&Terminal&Fe&Ft&Te&Le&Ne&Pe&Stage).
destruct(Indices leaf Valid NZ Terminal)as(I&P&Links).
pose proof(f_equal(@memory 64 F)Fe:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fe:memaddrs entry=memaddrs s)as Dom.
assert(Slot:forall off value,Yan s tab off value ->Yan entry tab off value)
by(unfold Yan,Yj;intros;rewrite Mem,Dom;assumption).
pose proof(YbXH entry fin tab nodes order(Ykd s nodes leaf 16)current moved leaf root cap _
R P M I Te Ne Le Pe(Slot _ _ Ord) (Slot _ _ Root) (Slot _ _ Count)ltac:(rewrite Mem;exact Last)
ltac:(unfold YbXF,Ykd in*;rewrite Mem;exact Links)Stage)as Result.
unfold Yan,Yj in Result;
rewrite(f_equal(@memory 64 F)Ft:memory fin=memory t),(f_equal(@memaddrs 64 F)Ft:memaddrs fin=memaddrs t)in Result;exact Result.
Qed.
End QaB3.

Module Qjx.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm.
Definition YIM {F} (s:state 64 F)nodes root bits cap live tag:=
YqV s nodes bits live tag/\live root/\(forall i,live i ->w2n i<=cap) /\
forall i,live i ->tag i=bits ->w2n(Ykd s nodes i 16)<=cap/\
(i<>root ->let p:=Ykd s nodes i 0 in live p/\tag p<>bits/\w2n(Ykd s nodes p 0)<=cap).

Lemma YbXO {F} (s:state 64 F)nodes root bits cap live tag leaf:
YIM s nodes root bits cap live tag ->live leaf ->tag leaf=bits ->leaf<>root ->
YbXF s nodes leaf cap.
Proof.
intros(O&_&B&Parents)L Leaf Diff;destruct(Parents leaf L Leaf)as(_&P).
destruct(P Diff)as(V&Internal&Grand).
set(p:=Ykd s nodes leaf 0)in*;destruct(O p V)as(_&_&Edges).
destruct(Edges Internal)as(l&h& (Left&_) & (Right&_) &VL&VH&_).
unfold YbXF;fold p;split;[exact(B _ V)|split;[exact Grand|]].
unfold Ykd,Yfq in*;rewrite Left;destruct(bool_decide(l=leaf));[rewrite Right;exact(B _ VH)|exact(B _ VL)].
Qed.

Definition YCz {F} (s:state 64 F)tab nodes order root bytes current cap live tag:=
YlW tab nodes order cap/\w2n current<=cap/\
Yan s tab 0 bytes/\Yan s tab 24 current/\Yan s tab 40 nodes/\
Yan s tab 48 order/\Yan s tab 56 root/\
YIM s nodes root(bytes*n2w 8)%w cap live tag/\
forall j,w2n j<w2n current ->exists i,memory s(Yfl order j)=Word i/\ live i.

Theorem YbXP {F} (s:state 64 F)tab nodes order root bytes current cap live tag:
0<w2n current ->YCz s tab nodes order root bytes current cap live tag ->
YbXL s tab current.
Proof.
intros Pos(R&C&Len&Count&N&Ord&Root&Tree&Index).
pose proof Tree as(O&V&B&Leaf).
destruct(Index(current-n2w 1)%w ltac:(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1<w2n current);lia))as(moved&Last&Valid).
exists nodes,order,root,bytes,cap,live,tag,moved.
split;[exact R|split;[exact Len|split;[exact N|split;[exact Ord|split;[exact Root|]]]]].
split;[exact Last|split;[exact(B _ Valid)|split;[exact V|split;[exact O|]]]].
intros i Li NZ Tag;split;[exact(B _ Li)|split;[exact(proj1(Leaf _ Li Tag))|apply(YbXO _ _ _ _ _ _ _ _ Tree Li Tag)]].
Qed.
End Qjx.

Module Q2V.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm Qjx.
Inductive indexed_cell(tab nodes order:word 64) (cap:N):word 64->Prop:=
|indexed_header off:off<88 ->indexed_cell tab nodes order cap(tab+n2w off)%w
|indexed_node i off:w2n i<=cap ->off<32 ->indexed_cell tab nodes order cap(YbO nodes i(n2w off))
|indexed_order j:w2n j<=cap ->indexed_cell tab nodes order cap(Yfl order j).

Theorem YbXQ {F} (s t:state 64 F)tab nodes order root bytes current cap live tag:
YCz s tab nodes order root bytes current cap live tag ->
(forall a,indexed_cell tab nodes order cap a ->
memory t a=memory s a/\ (memaddrs s a ->memaddrs t a)) ->
YCz t tab nodes order root bytes current cap live tag.
Proof.
intros(Ranges&Count&Len&C&N&Ord&Top& (Tree&Root&B&Parents) &Index)Frame.
assert(Header:forall off w,off<88 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small(D&V);destruct(Frame _(indexed_header _ _ _ _ off Small))as(E&Dom).
split;[auto|unfold Yj in*;rewrite E;exact V]. }
assert(Field:forall i off w,live i ->off<32 ->YkI s nodes i off w ->YkI t nodes i off w).
{ intros i off w L Small(V&D);destruct(Frame _(indexed_node _ _ _ _ i off(B i L)Small))as(E&Dom).
split;[unfold Yfq in*;rewrite E;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->Ykd t nodes i off=Ykd s nodes i off).
{ intros i off L Small;unfold Ykd;rewrite(proj1(Frame _(indexed_node _ _ _ _ i off(B i L)Small)));reflexivity. }
split;[exact Ranges|split;[exact Count|]].
split;[apply Header;[reflexivity|exact Len]|split;[apply Header;[reflexivity|exact C]|]].
split;[apply Header;[reflexivity|exact N]|split;[apply Header;[reflexivity|exact Ord]|]].
split;[apply Header;[reflexivity|exact Top]|split].
- split.
+intros i L;destruct(Tree i L)as(Tag&Bound&Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff)as(l&h&Left&Right&Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
+split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf)as(Pos&Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff)as(P&Internal&Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
- intros j Small;destruct(Index j Small)as(i&E&L);exists i;split;[|exact L].
rewrite(proj1(Frame _(indexed_order _ _ _ _ j(N.le_trans _ _ _(N.lt_le_incl _ _ Small)Count))));exact E.
Qed.
End Q2V.

Module QaB4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAq QaG.
Definition YbXR:Type:=(exp 64*mlstring)%type.
Definition write_path:Type:=(bool*list YbXR)%type.
Definition YbXS(left right:list write_path):list write_path:=
flat_map(fun(row:write_path)=>let '(stops,terms):=row in if stops then[(true,terms)]else
map(fun tail=>(fst tail,(terms++snd tail)%list))right)left.
Fixpoint scalar_paths(p:prog 64):list write_path:=
match p with
|panLang.Return _=>[(true,[])]|panLang.Skip=>[(false,[])]
|panLang.Store addr(Var Local k)=>[(false,[(addr,k)])]
|Seq a b=>YbXS(scalar_paths a)(scalar_paths b)
|If _ a b=>(scalar_paths a++scalar_paths b)%list|_=>[]end.
Definition returned {A:Type} (r:option A):=match r with None=>false|Some _=>true end.
Definition YbXT(dst v:word 64) (m:word 64->word_lab 64)cell:=
if decide(cell=dst)then Word v else m cell.
Fixpoint replay_words(decode:YbXR->word 64*word 64) (path:list YbXR)
(m:word 64->word_lab 64):word 64->word_lab 64:=
match path with[]=>m|step::tl=>let '(addr,w):=decode step in replay_words decode tl(YbXT addr w m)end.
Lemma YbXU decode a b m:replay_words decode(a++b)m=replay_words decode b(replay_words decode a m).
Proof. revert m;induction a as[|step tl IH];intros m;cbn;[reflexivity|destruct(decode step);apply IH]. Qed.

Theorem YbXV {F} p terms:
YbWZ p=Some terms ->forall(s t:state 64 F)r decode,
(forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)terms ->
eval u a=Some(ValWord(fst(decode(a,k)))) /\Ya u k(snd(decode(a,k)))) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->
exists path,List.In(returned r,path)(scalar_paths p) /\
memory t=replay_words decode path(memory s) /\(r=None ->locals t=locals s).
Proof.
revert terms;induction p;intros terms Q st fin out decode Read Run Ok;cbn[YbWZ]in Q;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as<- <-;exists[];cbn;auto.
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as<-.
destruct(Read st e _ eq_refl(or_introl eq_refl))as(Addr&V).
destruct(decode(e,_))as[dst w]eqn:DE;cbn in Addr,V.
destruct Ok as[->|(v& ->)].
+destruct(YbH st fin e(Var Local m)dst w Addr V Run)as(_&Hit&Miss).
eexists[(e,_)];split;[left;reflexivity|split;[|intros _;exact(proj1(Ybj _ _ _ _ Run))]].
apply functional_extensionality;intros cell;cbn[replay_words];rewrite DE;unfold YbXT;destruct(decide _)as[->|D];auto.
+rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Addr,V in Run;cbn[ValWord flatten mem_stores]in Run;
unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
- destruct(YbWZ p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWZ p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[v|]u]eqn:L.
+injection Run as<- <-;destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])L Ok)as(path&In&M&Loc).
exists path;split;[apply List.in_flat_map;exists(true,path);split;[exact In|left;reflexivity]|auto].
+destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])L(or_introl eq_refl))as(first&In&M&Loc).
specialize(Loc eq_refl);destruct(IHp2 h eq_refl u fin out decode ltac:(intros;apply Read;[congruence|apply List.in_or_app;auto])Run Ok)as(last&In' &M' &Loc').
exists(first++last)%list;split;[apply List.in_flat_map;exists(false,first);split;[exact In|apply List.in_map_iff;exists(returned out,last);auto]|].
rewrite YbXU,<-M;split;[exact M'|intro E;rewrite(Loc' E);exact Loc].
- destruct(YbWZ p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWZ p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[w]| | ]|];try solve[injection Run as<- <-;destruct Ok as[Bad|(v&Bad)];discriminate Bad].
destruct(negb _);
[destruct(IHp1 l eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])Run Ok)as(path&In&Rest)
|destruct(IHp2 h eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])Run Ok)as(path&In&Rest)];
exists path;split;[apply List.in_or_app;auto|exact Rest|apply List.in_or_app;auto|exact Rest].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as<- <-;
try solve[destruct Ok as[Bad|(v&Bad)];discriminate Bad];exists[];cbn;auto.
all:try discriminate.
all:intuition discriminate.
Qed.
End QaB4.

Module QaB5.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import QaAq QxG QaB4 Q0E.
Definition YbXW {F} (s:state 64 F)e:word 64:=
match eval s e with Some(Val(Word w))=>w|_=>n2w 0 end.
Definition YbXX {F} (s:state 64 F) (step:YbXR):word 64*word 64:=
(YbXW s(fst step),YbXW s(Var Local(snd step))).
Definition YbXY {A} (a b c d e f g h i j:A):list(list A):=
[[a;b;c;d;e;h];[a;b;c;d;e;i];[a;b;c;d;e;j];
[a;b;c;f;g;h];[a;b;c;f;g;i];[a;b;c;f;g;j]].
Definition YbXZ {A} (rows:list A):list(list A):=
match rows with
|[a;b;c;d;e;f;g;h;i;j]=>YbXY a b c d e f g h i j|_=>[]end.
Definition YbXa(tab nodes ni nl n p:word 64):=YbXZ(YPF tab nodes ni nl n p).
Lemma YbXb:map snd(scalar_paths YZS)=YbXZ YbWb.
Proof. vm_compute;reflexivity. Qed.
Lemma YbXc {A B} (f:A->B)rows:map(map f)(YbXZ rows)=YbXZ(map f rows).
Proof. do 10(destruct rows as[|? rows];[reflexivity|]);destruct rows;reflexivity. Qed.
Fixpoint replay_links(path:list(word 64*word 64))(m:word 64->word_lab 64) :=
match path with[]=>m|(dst,w)::tl=>replay_links tl(YbXT dst w m)end.
Lemma YbXd decode path m:
replay_words decode path m=replay_links(map decode path)m.
Proof. revert m;induction path;intros m;cbn;[reflexivity|destruct(decode a);apply IHpath]. Qed.

Theorem YbXe {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(YZS,s)=(Some(panSem.Return ret),t) ->
exists path,List.In path(YbXa tab nodes ni nl n p) /\
memory t=replay_links path(memory s).
Proof.
intros T Ns I Leaf Sub Parent Run.
assert(Stable:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)YbWb ->
eval u a=Some(ValWord(fst(YbXX s(a,k)))) /\Ya u k(snd(YbXX s(a,k)))).
{ intros u a k Loc In;unfold YbWb in In;cbn[List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:unfold YbXX,YbXW;cbn[fst snd];rewrite ?(YB4 s _ _ _ _ Ns I),?(YB4 s _ _ _ _ Ns Leaf),?(YB4 s _ _ _ _ Ns Sub),?(YB4 s _ _ _ _ Ns Parent),?(Ybd s _ _ _ T);
cbn[eval];rewrite ?I,?Leaf,?Sub,?Parent;split;[first[apply YB4;apply B;eassumption|apply Ybd;apply B;exact T]|apply B;eassumption]. }
destruct(YbXV _ _ checked_relink_terms s t _(YbXX s)Stable Run(or_intror(ex_intro _ ret eq_refl)))as(terms&In&Mem&_).
exists(map(YbXX s)terms);split;[|rewrite<-YbXd;exact Mem].
assert(Symbolic:List.In terms(YbXZ YbWb)).
{ rewrite<-YbXb;apply List.in_map_iff;exists(true,terms);auto. }
assert(Concrete:map(YbXX s)YbWb=YPF tab nodes ni nl n p).
{ unfold YbWb,YPF,YbXX,YbXW;cbn[map fst snd].
rewrite !(YB4 s _ _ _ _ Ns I),!(YB4 s _ _ _ _ Ns Leaf),!(YB4 s _ _ _ _ Ns Sub),!(YB4 s _ _ _ _ Ns Parent),(Ybd s _ _ _ T).
cbn[eval];rewrite I,Leaf,Sub,Parent;reflexivity. }
unfold YbXa;rewrite<-Concrete,<-YbXc;apply List.in_map;exact Symbolic.
Qed.
End QaB5.

Module QaB6.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V QaB5 QaB4.
Theorem YbXf {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
exists left right addr,
((left=nl/\ right=n) \/ (left=n/\ right=nl)) /\
(addr=(tab+n2w 56)%w \/addr=YbO nodes p(n2w 8) \/addr=YbO nodes p(n2w 16)) /\
memory t=replay_links[(YbO nodes ni(n2w 0),p);(YbO nodes nl(n2w 0),ni);
(YbO nodes n(n2w 0),ni);(YbO nodes ni(n2w 8),left);
(YbO nodes ni(n2w 16),right);(addr,ni)](memory s).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(Yez 40))YZS,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
destruct(YbXe mid t tab nodes ni nl n p _ ltac:(apply Yat;[discriminate|exact T])
ltac:(apply YaS)ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact Leaf])
ltac:(apply Yat;[discriminate|exact Sub])ltac:(apply Yat;[discriminate|exact Parent])Run)as(path&In&Mem).
unfold YbXa,YbXZ,YbXY,YPF in In;cbn[List.In]in In.
repeat destruct In as[Eq|In];try contradiction;subst path.
all:do 3 eexists;split;[|split;[|exact Mem]];auto.
Qed.
End QaB6.

Module QIX.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V QaB6 QaB5 QaB4.
Lemma YbXg nodes(order:word 64)cap i j x y:
w2n nodes+(cap+1)*32<=w2n order ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
YbO nodes i(n2w x)=YbO nodes j(n2w y) ->i=j/\ x=y.
Proof.
intros Room I J X Y E;pose proof(w2n_lt order)as Lim;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yq7 nodes i(n2w x)cap),(Yq7 nodes j(n2w y)cap)in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite<-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.

Theorem YbXh {F} (s t:state 64 F)tab nodes order cap ni nl n p ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
Yfq t nodes ni 0 p/\Yfq t nodes nl 0 ni/\Yfq t nodes n 0 ni/\
((Yfq t nodes ni 8 nl/\Yfq t nodes ni 16 n) \/
(Yfq t nodes ni 8 n/\Yfq t nodes ni 16 nl)) /\
(Yj t tab 56=Word ni \/Yfq t nodes p 8 ni \/Yfq t nodes p 16 ni).
Proof.
intros(Low&Room&Limit)BI BL BN BP D1 D2 D3 D4 T R I L S P Run.
destruct(YbXf _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->
YbO nodes i(n2w x)<>YbO nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(YbXg _ _ _ _ _ _ _ Room Bi Bj Bx By Eq);tauto. }
assert(Away:forall i x,w2n i<=cap ->x<32 ->(i<>p \/ (x<>8/\ x<>16)) ->YbO nodes i(n2w x)<>dst).
{ intros i x B X D;destruct Target as[->|[->| ->]].
- intro Eq;apply(Yy7 tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|reflexivity|symmetry;exact Eq].
- apply NoAlias;try assumption;try reflexivity;tauto.
- apply NoAlias;try assumption;try reflexivity;tauto. }
assert(Hit:memory t dst=Word ni)by(rewrite Mem;cbn[replay_links];unfold YbXT at 1;destruct(decide _);congruence).
assert(Fields:Yfq t nodes ni 0 p/\Yfq t nodes nl 0 ni/\Yfq t nodes n 0 ni/\
Yfq t nodes ni 8 lo/\Yfq t nodes ni 16 hi).
{ unfold Yfq;rewrite Mem;cbn[replay_links];unfold YbXT;repeat split;
repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>
first[is_var b;let D:=fresh in assert(D:a<>b)by(apply Away;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]
|constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(apply NoAlias;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
destruct Fields as(F1&F2&F3&F4&F5);repeat split;try assumption.
- destruct Pair as[(-> & ->)|(-> & ->)];auto.
- unfold Yfq,Yj;destruct Target as[->|[->| ->]];auto.
Qed.
End QIX.

Module QyE.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy QaAp QIX QkV QxG.
Definition YUF(nodes idx cell:word 64):=exists off,List.In off[0;8;16;24] /\cell=YbO nodes idx(n2w off).
Lemma YTb nodes idx bit cell old:
~YUF nodes idx cell ->initialized_word YbVy nodes idx bit cell old=old.
Proof.
intro Outside;assert(D:forall k,List.In k[0;8;16;24] ->cell<>YbO nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
cbn[YbVy initialized_word];
destruct(decide(cell=YbO nodes idx(n2w 24)));[exfalso;eapply D;[right;right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbO nodes idx(n2w 16)));[exfalso;eapply D;[right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbO nodes idx(n2w 8)));[exfalso;eapply D;[right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbO nodes idx(n2w 0)));[exfalso;eapply D;[left;reflexivity|eassumption]|reflexivity].
Qed.
Theorem YbXi {F} (s t:state 64 F)tab nodes order next cap bit ret:
YlW tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YDT s tab next(n2w cap) ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\Yfq t nodes next 24 bit/\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Yfl order j)=memory s(Yfl order j)).
Proof.
intros Layout Next Code T Bit Head Ns Run;pose proof Layout as(Lo&NR&OR).
assert(Small:cap<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by exact Small;exact Next).
destruct(YbWY _ _ _ _ _ _ _ _ Code T Bit Head Bound Ns Run)as(Id&Mem).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~YUF nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YTb by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold Yfq;rewrite Mem,YbW8 by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+intro Eq;apply(proj1(Ydn tab off 64 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+intros(k&In&Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yy7 tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+intros i off I Diff O;apply Keep.
*intro Eq;apply(Yy7 tab nodes cap i(n2w off)64 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
*intros(k&In&Eq);apply Diff;apply(proj1(YbXg nodes order cap i next off k NR I Next O ltac:(cbn[List.In]in In;lia)Eq)).
+intros j J;apply Keep.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64))with 64 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
*intros(k&In&Eq);apply(proj1(YbXE tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End QyE.

Module QaB7.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QyE.
Lemma YbXj {F} (s t:state 64 F)tab nodes idx bytes pos order ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->
memaddrs s(tab+n2w 48)%w ->Yj s tab 48=panSem.Word order ->
let tag:=YbO nodes idx(n2w 24)in let ordinal:=Yfl order pos in
(tab+n2w 48)%w<>tag ->tag<>ordinal ->tag<>(tab+n2w 24)%w ->ordinal<>(tab+n2w 24)%w ->
evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->
forall a,a<>tag ->a<>ordinal ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YaYn in E.
destruct(YcO _ _ _ _ _ _ E)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbH _ _ _ _ _ _(YB4 s _ _ _(n2w 24)B I)Bits Mark)as(Mapped&Tag&Other).
destruct(Ybj _ _ _ _ Mark)as(Lu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(Yez 48)=Some(ValWord order)).
{ apply(Ydg _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YbH _ _ _(Var Local(strlit "n"))_ _(YaYo _ _ _ Ord Pu)Iu Index)as(_&At&NotAt).
destruct(Ybj _ _ _ _ Index)as(Lv&_).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcO _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(YbH _ _ _ _ _ _(Ybd v _ _(n2w 24)Tv) (Ybd v _ _(n2w 1)Pv)Count)as(_&New&NotCount).
destruct(Ybj _ _ _ _ Count)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Dt Do Dc;change(memory z a=memory s a);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.

Lemma YbXk {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->
evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->
forall a,~YUF nodes idx a ->a<>Yfl order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Yez 40)=Some v)in Read;rewrite(Ydg _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcO _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(Yac7 one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcO _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(Yac7 u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Yez 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydg _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcO _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac7 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k[0;8;16;24] ->a<>YbO nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
destruct(YaZR tab nodes order cap idx pos Layout Ix Bound)as(Sep&Sep1&Sep2&Sep3&_).
assert(O:memory fin a=memory endst a).
{ apply(YbXj endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold Ya;rewrite Le;
first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(Yabs pre endst _(Var Local(strlit "pos"))_(Word pos) (YB4 pre _ _ _(n2w 16)Bp Ip)P S16 a(D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(Yabs u z _(Var Local(strlit "value"))_ value(YB4 u _ _ _(n2w 8)Bu Iu)Vu S8 a(D 8 ltac:(cbn;auto))).
exact(Yabs one u _(panLang.Const(n2w 0))_(Word(n2w 0)) (YB4 one _ _ _(n2w 0)B I1)eq_refl S0 a(D 0 ltac:(cbn;auto))).
Qed.
End QaB7.

Module QaB8.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaB7 QyE.
Theorem YbXl {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~YUF nodes idx a ->a<>Yfl order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YbXk u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
End QaB8.

Module Q23.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE.
Lemma YXG {F} (s:state 64 F)tab keys nodes order pos size stride cap idx:
YdE s tab keys nodes order pos size stride cap ->w2n idx<=cap ->
Yzx s tab idx size stride keys nodes order pos cap.
Proof.
intros(Ranges&Low&Room&P&Width&Len&Str&Key&Ns&Count&Ord)I.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(Times:w2n idx*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
unfold Yzx;repeat first[assumption|split|solve[change(dimword 64)with 18446744073709551616;nia]|lia].
Qed.
Theorem YbXm {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~YUF nodes next a ->a<>Yfl order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YbXl pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp
(YXG pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
End Q23.

Module Q2F.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V.
Theorem YbXn {F} (s t:state 64 F)tab nodes ni nl n p ret:
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(YPF tab nodes ni nl n p).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(Yez 40))YZS,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(YbWc mid t tab nodes ni nl n p _ ltac:(apply Yat;[discriminate|exact T])
ltac:(apply YaS)ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact Leaf])
ltac:(apply Yat;[discriminate|exact Sub])ltac:(apply Yat;[discriminate|exact Parent])Run).
Qed.
End Q2F.

Module QaB9.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl Qa35.
Import asm.
Definition YbXo(x j:exp 64):exp 64:=
Cmp NotEqual(Op And[panLang.Shift ast.Lsr x(Op Sub[panLang.Const(n2w 7);j]);panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition YbXp(x j:N):word 64:=
let shift:=w2n((n2w 7:word 64)-n2w j)%w in
if bool_decide(word_and(word_lsr(n2w x:word 64)shift)(n2w 1)=n2w 0)then n2w 0 else n2w 1.
Lemma YbXq {F} (s:state 64 F)x j:
j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
eval s(YbXo(Var Local(strlit "x"))(Var Local(strlit "j")))=Some(ValWord(YbXp x j)).
Proof.
intros Bound X J;cbn[YbXo eval extra.OPT_MMAP];rewrite X,J.
assert(Cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
unfold YbXp;set(z:=bool_decide(word_and(word_lsr(n2w x:word 64)(w2n((n2w 7:word 64)-n2w j)%w))(n2w 1)=n2w 0)).
transitivity(Some(ValWord(if negb z then(n2w 1:word 64)else n2w 0)));[|destruct z;reflexivity].
unfold z;repeat destruct Cases as[->|Cases];try subst j;reflexivity.
Qed.

Definition Y82 x j:=bool_decide(YbXp x j<>n2w 0).
Definition YbXr:list N:=[0;1;2;3;4;5;6;7].
Example all_nonzero_bytes_hit:
forallb(fun k=>existsb(Y82(N.of_nat k))YbXr)(seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbXs x:0<x<256 ->exists j,j<8/\YbXp x j<>n2w 0.
Proof.
intros Range;pose proof all_nonzero_bytes_hit as All;apply List.forallb_forall with(x:=N.to_nat x)in All.
- rewrite N2Nat.id in All;apply List.existsb_exists in All as(j&In&Hit).
exists j;split;[unfold YbXr in In;cbn[List.In]in In;lia|unfold Y82 in Hit;apply bool_decide_spec in Hit;exact Hit].
- apply List.in_seq;lia.
Qed.
End QaB9.

Module QaBA.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35.
Lemma YbXt {F} (s t:state 64 F)x j r:
j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(r,t) ->match r with None=>YbXp x j=n2w 0
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Bound X J Run.
let term:=eval cbv[bit_body first_loop YFX scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
fold(YbXo(Var Local(strlit "x"))(Var Local(strlit "j")))in Run;rewrite(YbXq s x j Bound X J)in Run.
cbn[ValWord]in Run;destruct(bool_decide(YbXp x j=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;cbn[negb]in Run;rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];injection Run as<- <-;auto.
- cbn[negb]in Run;rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;
destruct(eval _ _);[destruct(_<=?_)|];injection Run as<- <-;exact Logic.I.
Qed.

Lemma YbXu {F} (s t:state 64 F)x j hit:
j<=hit ->hit<8 ->YbXp x hit<>n2w 0 ->
Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
evaluate(While Ya5F bit_body,s)<>(None,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->j Before End Hit X J Run.
assert(Go:j<8)by lia.
assert(G:eval s Ya5F=Some(ValWord(n2w 1))).
{ cbn[Ya5F local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false;assert(K:(Z.of_N j<? Z.of_N 8)%Z=true)by(apply Z.ltb_lt;lia);change(Some(ValWord(if(Z.of_N j<? Z.of_N 8)%Z then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1)));rewrite K;reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
pose proof(YoX(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
pose proof(Ya5B(strlit "x")bit_body eq_refl(dec_clock s)_ X)as Keep.
destruct(evaluate(bit_body,dec_clock s))as[rr u]eqn:B;pose proof(YbXt(dec_clock s)u x j rr Go X J B)as Fall.
destruct rr as[[]|];try discriminate Run;try contradiction.
cbn[YuV]in Keep,Step;rewrite word_add_n2w in Step;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(j<>hit)by(intros ->;contradiction).
exact(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)End Hit Keep Step Run).
Qed.
Corollary YbXv {F} (s t:state 64 F)x:
0<x<256 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w 0) ->
evaluate(While Ya5F bit_body,s)<>(None,t).
Proof. intros Range X J;destruct(YbXs x Range)as(h&End&Hit);exact(YbXu s t x 0 h(N.le_0_l h)End Hit X J). Qed.
End QaBA.

Module QaBB.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP.
Lemma YbXw {F} (s t:state 64 F)x:
0<x<256 ->eval s Ya5G=Some(ValWord(n2w x)) ->evaluate(YFX,s)<>(None,t).
Proof.
intros Range Diff Run;rewrite diff_structure in Run;destruct(YdU _ _ _ _ _ _ Run)as(v&fin&V&SeqRun&_).
rewrite Diff in V;injection V as<-;set(mid:=set_var(strlit "x")(ValWord(n2w x))s)in*.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(If branch_guard Ya5H panLang.Skip,mid))as[[rr|]u]eqn:IfRun;[discriminate SeqRun|].
assert(X:Ya mid(strlit "x")(n2w x))by apply YaS.
assert(Nz:(n2w x:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq;[change(x=0)in Eq;lia|change(x<18446744073709551616);lia]).
rewrite evaluate_eqn in IfRun;cbn[evaluate_body branch_guard local_arg eval]in IfRun;rewrite X in IfRun;cbn[ValWord word_cmp]in IfRun.
destruct(bool_decide((n2w x:word 64)=n2w 0))eqn:Test;[apply bool_decide_spec in Test;contradiction|].
change(evaluate(Ya5H,mid)=(None,u))in IfRun.
destruct(YdU _ _ _ _ _ _ IfRun)as(z&last& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>exact(YbXv st last x Range ltac:(apply Yat;[discriminate|exact X]) (YaS _ _ _)Loop)end.
Qed.

Definition YbXx {F} (base:state 64 F)a b index:=
forall(u:state 64 F),Yl u=Yl base ->Ya u(strlit "a")a ->Ya u(strlit "b")b ->
Ya u(strlit "i")(n2w index) ->exists x,0<x<256/\eval u Ya5G=Some(ValWord(n2w x)).
Lemma YbXy {F} (base s t:state 64 F)a b i hit size:
code s=Yi ->Yl s=Yl base ->
YbXx base a b hit ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=hit ->hit<size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len")i size ->
evaluate(While Y9g YFX,s)<>(None,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Code Frame Witness A B Before End Fit(I&L)Run.
assert(G:eval s Y9g=Some(ValWord(n2w 1))).
{ cbn[Y9g local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;
destruct(N.ltb_spec i size);[reflexivity|lia]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(Ya5L(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl
(Ya5A(strlit "i")Ya5I 1 eq_refl) (dec_clock s)_ I)as Inc.
destruct(evaluate(YFX,dec_clock s))as[[rr|]u]eqn:Body;[destruct rr|];try discriminate Run;try contradiction;
try solve[exact(YabL _ _ Body)].
assert(Dist:i<>hit).
{ intros ->;destruct(Witness(dec_clock s)Frame A B I)as(x&Range&Eval);exact(YbXw _ _ _ Range Eval Body). }
pose proof(@YB9 F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)YFX eq_refl(dec_clock s)u _ Code Body)as Fu.
pose proof(evaluate_clock _ _ _ _ Body)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Inc.
apply(IH(clock u)ltac:(lia)u eq_refl(i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body)Code) (eq_trans Fu Frame)Witness);
try lia;try exact Run;unfold cursor,Ya in*;try split;try exact Inc;
first[rewrite(Ybk(strlit "a")YFX eq_refl _ _ _ Body Logic.I);exact A
|rewrite(Ybk(strlit "b")YFX eq_refl _ _ _ Body Logic.I);exact B
|rewrite(Ybk(strlit "key_len")YFX eq_refl _ _ _ Body Logic.I);exact L].
Qed.
End QaBB.

Module QjO.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB.
Definition Yhn {F} (s:state 64 F)a:=mem_load_byte(memory s)(memaddrs s)(be s)a.
Lemma YbXz(x y:word 8):x<>y ->0<N.lxor(w2n x)(w2n y)<256.
Proof.
intro D;assert(Pos:N.lxor(w2n x)(w2n y)<>0)by
(intro Zero;apply(proj1(N.lxor_eq_0_iff _ _))in Zero;apply D;rewrite<-(n2w_w2n x),<-(n2w_w2n y),Zero;reflexivity).
pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y.
pose proof(N.log2_lxor(w2n x)(w2n y))as Bound.
pose proof(N.log2_le_mono(w2n x)255 ltac:(lia))as LX;pose proof(N.log2_le_mono(w2n y)255 ltac:(lia))as LY.
change(N.log2 255)with 7 in LX,LY.
set(v:=N.lxor(w2n x)(w2n y))in*;assert(G:0<v)by lia;pose proof(N.log2_spec v G)as Spec.
pose proof(N.pow_le_mono_r 2(N.succ(N.log2 v))8 ltac:(lia)ltac:(lia));change(2^8)with 256 in H;lia.
Qed.
Lemma YbY0 {F} (s:state 64 F)a b index x y:
Yhn s(a+n2w index)%w=Some x ->Yhn s(b+n2w index)%w=Some y ->x<>y ->
YbXx s a b index.
Proof.
intros AX BY Dist u Fr A B I;exists(N.lxor(w2n x)(w2n y));split;[apply YbXz,Dist|].
assert(M:memory u=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Endian:be u=be s)by exact(f_equal(@be 64 F)Fr).
assert(Probe:forall key addr w,Ya u key addr ->Yhn s(addr+n2w index)%w=Some w ->
eval u(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=Some(ValWord(w2w w))).
{ intros key addr w V R;cbn[eval extra.OPT_MMAP];rewrite V,I.
change(match mem_load_byte(memory u)(memaddrs u)(be u)(addr+(n2w index+n2w 0))%w with
|Some z=>Some(ValWord(w2w z:word 64))|None=>None end=Some(ValWord(w2w w))).
rewrite(proj1 WORD_ADD_0),M,Dom,Endian;unfold Yhn in R;rewrite R;reflexivity. }
unfold Ya5G,probe,Ya4w,local_arg;cbn[eval extra.OPT_MMAP]in Probe|- *.
rewrite(Probe _ _ _ A AX),(Probe _ _ _ B BY).
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some(ValWord(n2w(N.lxor(w2n x)(w2n y)))):Prop).
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
End QjO.

Module QaBC.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy QaAp QIX QkV QxG.
Import alignment.
Import QyE Q0E Q2F QjO.
Definition YbY1 tab nodes cap(cell:word 64):=
(forall off,off<=64 ->cell<>(tab+n2w off)%w) /\
(forall idx off,w2n idx<=cap ->off<32 ->cell<>YbO nodes idx(n2w off)).
Lemma YbY2 tab nodes order cap a:YlW tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->YbY1 tab nodes cap(byte_align a).
Proof.
intros(_&Room&_)Lo Hi;assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
split.
- intros off Fit E;apply(f_equal w2n)in E;rewrite(Yq tab off ltac:(pose proof(w2n_lt a);lia))in E;lia.
- intros idx off B O E;apply(f_equal w2n)in E;
assert(Small:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yq7 nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)B ltac:(lia))in E;lia.
Qed.
Lemma YbY3 {F} prog(s t:state 64 F)r a:evaluate(prog,s)=(r,t) ->
memory t(byte_align a)=memory s(byte_align a) ->Yhn t a=Yhn s a.
Proof. intros Run Keep;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_);unfold Yhn,mem_load_byte;rewrite Keep,D,E;reflexivity. Qed.
Theorem YbY4 {F} (s t:state 64 F)tab nodes order next cap bit ret:
YlW tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YDT s tab next(n2w cap) ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,YbY1 tab nodes cap(byte_align a) ->Yhn t a=Yhn s a.
Proof.
intros(_&_&OR)Next Code T Bit Head Ns Run a(Header&Nodes).
assert(Small:cap<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia).
destruct(YbWY _ _ _ _ _ _ _ _ Code T Bit Head ltac:(rewrite w2n_n2w,N.mod_small by exact Small;exact Next)Ns Run)as(_&Mem).
apply(YbY3 _ _ _ _ _ Run);rewrite Mem,YTb.
- destruct(decide _)as[Eq|];[exfalso;apply(Header 64 ltac:(lia));exact Eq|reflexivity].
- intros(off&In&Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
Theorem YbY5 {F} (s t:state 64 F)tab nodes cap ni nl n p ret:
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
forall a,YbY1 tab nodes cap(byte_align a) ->Yhn t a=Yhn s a.
Proof.
intros BI BL BN BP T B I L N P Run a(Header&Nodes);apply(YbY3 _ _ _ _ _ Run).
destruct(YbXn _ _ _ _ _ _ _ _ _ T B I L N P Run(byte_align a))as[Same|(w&V&In)];[exact Same|exfalso].
unfold YPF in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:first[match type of Eq with YbO _ ?idx(n2w ?off)=_=>apply(Nodes idx off ltac:(assumption)ltac:(lia));symmetry;exact Eq end|apply(Header 56 ltac:(lia));symmetry;exact Eq].
Qed.
End QaBC.

Module QaBD.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO.
Definition YbY6(x j:N) :=
Bool.eqb(Y82 x j) (N.testbit x(7-j)).
Example reflected_byte_bits:
forallb(fun x=>forallb(YbY6(N.of_nat x))YbXr)(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbY7 x j:x<256 ->j<8 ->
Y82 x j=N.testbit x(7-j).
Proof.
intros X J;pose proof reflected_byte_bits as All.
apply List.forallb_forall with(x:=N.to_nat x)in All;[|apply List.in_seq;lia].
apply List.forallb_forall with(x:=j)in All.
- unfold YbY6 in All;rewrite N2Nat.id in All;apply Bool.eqb_prop;exact All.
- unfold YbXr;cbn[List.In];lia.
Qed.
Theorem YbY8(x y:word 8)j:
j<8 -> (YbXp(N.lxor(w2n x)(w2n y))j<>n2w 0<->
Y82(w2n x)j<>Y82(w2n y)j).
Proof.
intro J;pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y.
assert(Small:N.lxor(w2n x)(w2n y)<256).
{ destruct(decide(x=y))as[->|D];[rewrite N.lxor_nilpotent;reflexivity|exact(proj2(YbXz x y D))]. }
rewrite<-(bool_decide_spec(YbXp(N.lxor(w2n x)(w2n y))j<>n2w 0));fold(Y82(N.lxor(w2n x)(w2n y))j).
rewrite !YbY7 by assumption;rewrite N.lxor_spec.
destruct(N.testbit(w2n x)(7-j)),(N.testbit(w2n y)(7-j));cbn;intuition congruence.
Qed.
End QaBD.

Module QaBE.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA.
Lemma YbY9 {F} (s t:state 64 F)x j v:
j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) ->YbXp x j<>n2w 0.
Proof.
intros Bound X J Run.
let term:=eval cbv[bit_body first_loop YFX scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
fold(YbXo(Var Local(strlit "x"))(Var Local(strlit "j")))in Run;rewrite(YbXq s x j Bound X J)in Run.
cbn[ValWord]in Run;destruct(bool_decide(YbXp x j=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;cbn[negb]in Run;rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- intro Bad;rewrite Bad in Zero;discriminate Zero.
Qed.
Lemma YbYA {F} (s t:state 64 F)x i j v:
j<=8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->
evaluate(While Ya5F bit_body,s)=(Some(panSem.Return v),t) ->exists b,j<=b<8/\ v=ValWord(n2w(i*8+b)) /\ YbXp x b<>n2w 0/\ forall k,j<=k<b ->YbXp x k=n2w 0.
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->j Bound X I J E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s Ya5F=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn[Ya5F local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false.
destruct(N.ltb_spec j 8), (Z.ltb_spec(Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct(N.ltb_spec j 8)as[Go|];[|discriminate E].
cbn[ValWord]in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof(YoX(strlit "i")bit_body 0 eq_refl(dec_clock s)_ I)as Keep.
pose proof(YoX(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
pose proof(Ya5B(strlit "x")bit_body eq_refl(dec_clock s)_ X)as Xnext.
destruct(evaluate(bit_body,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;cbn[YuV]in Keep,Step,Xnext;try contradiction.
- assert(v0=v)by congruence;subst v0;exists j;split;[lia|split;[exact(YabH(dec_clock s)u i j v I J B)|split;[exact(YbY9(dec_clock s)u x j v Go X J B)|intros;lia]]].
- pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite(proj1 WORD_ADD_0)in Keep;rewrite word_add_n2w in Step;
destruct(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)Xnext Keep Step E)as(b&Bounds&Ret&Hit&Before).
exists b;split;[lia|split;[exact Ret|split;[exact Hit|]]];intros k Range;destruct(N.eq_dec k j)as[->|Dif];[exact(YbXt(dec_clock s)u x j None Go X J B)|apply Before;lia].
Qed.
End QaBE.

Module QaBF.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP.
Lemma YbYB {F} (s:state 64 F)a b i val:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i")(n2w i) ->
eval s Ya5G=Some val ->exists x y,Yhn s(a+n2w i)%w=Some x/\Yhn s(b+n2w i)%w=Some y/\
val=ValWord(n2w(N.lxor(w2n x)(w2n y))).
Proof.
intros A B I V.
assert(Read:forall key addr,Ya s key addr ->
eval s(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=
match Yhn s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
{ intros key addr K;cbn[eval extra.OPT_MMAP];rewrite K,I.
change(match Yhn s(addr+(n2w i+n2w 0))%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end=match Yhn s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold Ya5G,probe,Ya4w,local_arg in V;cbn[eval extra.OPT_MMAP]in Read,V.
rewrite(Read _ _ A),(Read _ _ B)in V.
destruct(Yhn s(a+n2w i)%w)as[x|]eqn:X;destruct(Yhn s(b+n2w i)%w)as[y|]eqn:Y;try discriminate V.
exists x,y;split;[reflexivity|split;[reflexivity|]].
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some val)in V;injection V as<-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YbYC {F} (s t:state 64 F)a b i v:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i") (n2w i) ->evaluate(YFX,s)=(Some(panSem.Return v),t) ->
exists x y j,Yhn s(a+n2w i)%w=Some x/\Yhn s(b+n2w i)%w=Some y/\j<8/\
v=ValWord(n2w(i*8+j)) /\Y82(w2n x)j<>Y82(w2n y)j/\
forall k,k<j ->Y82(w2n x)k=Y82(w2n y)k.
Proof.
intros A Base I E;rewrite diff_structure in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&final&Read&Run&_).
destruct(YbYB _ _ _ _ _ A Base I Read)as(x&y&X&Y& ->).
set(pre:=set_var(strlit "x") (ValWord(n2w(N.lxor(w2n x)(w2n y))))s)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If branch_guard Ya5H panLang.Skip,pre))as[[r|]u]eqn:B;
[injection Run as ->_|unfold Ya5I in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval pre branch_guard)as[[[w]| | ]|]in B;try discriminate B.
destruct(negb _)in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct(returned_decl _ _ _ _ _ _ _ B)as(zero&z& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>destruct(YbYA st z(N.lxor(w2n x)(w2n y))i 0 v ltac:(lia)
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|exact I]])
(YaS _ _ _)Loop)as(j&Bounds&Ret&Hit&Earlier)end.
exists x,y,j;repeat split;try assumption;try lia.
- apply(proj1(YbY8 x y j ltac:(lia)));exact Hit.
- intros k Small;destruct(decide(Y82(w2n x)k=Y82(w2n y)k))as[Same|Diff];[exact Same|].
exfalso;apply(proj2(YbY8 x y k ltac:(lia))Diff);apply Earlier;lia.
Qed.
End QaBF.

Module QaBG.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Theorem YbYD {F} (s t:state 64 F)a b hit size ret:
code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->hit<size ->YbXx s a b hit ->
Ya s(strlit "key_len") (n2w size) ->size*8<dimword 64 ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d/\ w2n d<size*8.
Proof.
intros Code A B Hit Witness L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&u& [= <-] &Body&_).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by
(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Y9g YFX) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Y9g YFX,entry))as[[o|]v]eqn:Loop.
- injection Body as ->_;destruct(YabN entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as(index&Small& ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- exfalso;eapply(YbXy s entry v a b 0 hit size Code eq_refl Witness);[apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
Corollary YbYE {F} (s t:state 64 F)a b hit size x y ret:
code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "key_len")(n2w size) ->
hit<size ->size*8<dimword 64 ->Yhn s(a+n2w hit)%w=Some x ->Yhn s(b+n2w hit)%w=Some y ->x<>y ->
evaluate(Yh guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d/\w2n d<size*8.
Proof. intros C A B L Hit Fit X Y Diff Run;exact(YbYD _ _ _ _ _ _ _ C A B Hit(YbY0 _ _ _ _ _ _ X Y Diff)L Fit Run). Qed.
End QaBG.

Module QaBH.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP QaBF Qac QaBB QaBG.
Import byte alignment.
Lemma YbYF(a b:word 64):a<>b ->byte_align a=byte_align b ->w2n a mod 8<>w2n b mod 8.
Proof.
intros Diff Eq Off;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite !w2n_align in Eq.
change(w2n a/8*8=w2n b/8*8)in Eq;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));pose proof(N.div_mod(w2n b)8 ltac:(discriminate));lia.
Qed.
Theorem YbYG {F} (s t:state 64 F)dst src a b:
eval s dst=Some(ValWord a) ->eval s src=Some(ValWord b) ->
evaluate(StoreByte dst(LoadByte src),s)=(None,t) ->
exists w,Yhn s b=Some w/\Yhn t a=Some w/\
forall other,other<>a ->Yhn t other=Yhn s other.
Proof.
intros D S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite D,S in Run;
cbn[ValWord]in Run;fold(Yhn s b)in Run;destruct(Yhn s b)as[w|]eqn:Read;[|discriminate Run].
unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as<-;exists w;split;[reflexivity|].
assert(W:(w2w(w2w w:word 64):word 8)=w).
{ unfold w2w;rewrite w2n_n2w,N.mod_small;[apply n2w_w2n|pose proof(w2n_lt w)as W;change(dimword 8)with 256 in W;change(dimword 64)with 18446744073709551616;lia]. }
unfold Yhn,mem_load_byte;cbn[memory set_memory be memaddrs];rewrite W.
split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite<-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YbYF;congruence]]|reflexivity].
Qed.
End QaBH.

Module Q4J.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA QjO QaBD QaBE Qbf QaP QaBF Qac QaBB QaBG.
Import byte alignment.
Import QaBH.
Definition byte_offset(base:word 64)(j:N):=(base+n2w j)%w.
Definition copy_prefix {F} (initial now:state 64 F)dst src count:=
(forall j,j<count ->Yhn now(byte_offset dst j)=Yhn initial(byte_offset src j)) /\
(forall addr,(forall j,j<count ->addr<>byte_offset dst j) ->Yhn now addr=Yhn initial addr).
Lemma YbYH {F} (s:state 64 F)dst src:copy_prefix s s dst src 0.
Proof. split;intros;[lia|reflexivity]. Qed.
Lemma Yzq base j:w2n base+j<dimword 64 ->w2n(byte_offset base j)=w2n base+j.
Proof.
intro Fit;unfold byte_offset,word_add;rewrite !w2n_n2w;rewrite(N.mod_small j)by lia;apply N.mod_small;lia.
Qed.
Theorem YbYI {F} (initial s t:state 64 F)dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i<size ->copy_prefix initial s dst src i ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(StoreByte de(LoadByte se),s)=(None,t) ->copy_prefix initial t dst src(i+1).
Proof.
intros D S Sep Small(Copied&Other)DE SE Run.
destruct(YbYG s t de se _ _ DE SE Run)as(w&Read&Write&Kept).
assert(Original:Yhn s(byte_offset src i)=Yhn initial(byte_offset src i)).
{ apply Other;intros j J E;apply(f_equal w2n)in E;rewrite !Yzq in E by lia;lia. }
split.
- intros j J;destruct(N.eq_dec j i)as[->|Diff];[congruence|].
rewrite Kept;[apply Copied;lia|intro E;apply(f_equal w2n)in E;rewrite !Yzq in E by lia;lia].
- intros addr Away;rewrite Kept;[apply Other;intros j J;apply Away;lia|apply Away;lia].
Qed.
End Q4J.

Module QN0.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QgP Qn8 QA6 Qej Qbf Q4g QHD Qa4 Qmk QbS Qg1 Qa34 QcK.

Lemma YbYJ {F} (s t:state 64 F)key:
key<>strlit "b" ->evaluate(YIv,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Diff E.
let p:=eval cbv[YIv Yr2 Ya6E site Yh guestFn_htab_set panLang.body]in YIv in change YIv with p in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e)as[v|]end;try discriminate E.
destruct(bool_decide _)in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st)in*;destruct(evaluate(Seq p q,inner))as[r u]eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in R;cbn[evaluate_body]in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g)as[[[w]| | ]|]in R end;try discriminate R.
destruct(negb _)in R.
- rewrite(evaluate_eqn panLang.Break)in R;injection R as<-.
change(FLOOKUP(res_var(locals inner) (strlit "b",FLOOKUP(locals s) (strlit "b")))key=FLOOKUP(locals s)key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(evaluate_eqn panLang.Skip)in R;cbn[evaluate_body]in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(Yio q eq_refl _ _ _ R)end.
Qed.

Definition YbYK {F} (s:state 64 F) (live:word 64->Prop) :=exists i p,
Ya s(strlit "n")i/\ live i/\ Ya s(strlit "p")p/\ (p=n2w 0 \/live p).

Theorem YbYL {F} (s t:state 64 F)nodes bits live tag d:
YqV s nodes bits live tag ->Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d ->w2n d<=w2n bits ->YbYK s live ->
evaluate(Yr2,s)=(None,t) ->YbYK t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->O B D Cut(i&p&I&Live&P&Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YBz(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YIv,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yli res=true ->YbYK u live/\ YqV u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag&Width&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YabA(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YabA(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:split;[lazymatch goal with|-YbYK(set_var _(ValWord ?child)_)_=>exists child,i end;
split;[apply YaS|split;[assumption|split;[apply Yat;[discriminate|apply YaS]|auto]]]|].
all:split;[exact O|split];repeat(apply Yat;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions&Ou&Bu&Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as<-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(YbYJ _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(YbYJ _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.

Import QYL Qwd QaZ Qay Qac.
End QN0.

Module QaBI.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD.
Lemma YbYM {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi ->Yo s p ->w2n p<=w2n Yz ->eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\
code entry=Yi/\ Yo entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yz/\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\ globals final=globals t.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdT st z bytes val C ltac:(reflexivity)Alloc)
as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yab p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Lemma YbYN {F} key off width q cap stride d(s t:state 64 F)tab heap ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,Yw7 s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
YJX s tab heap cap stride ->
evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),YJX w tab next cap stride/\ w2n heap+(2*cap+1)*d<=w2n next/\
Yj w tab off=panSem.Word heap/\ (forall field,field+8<=88 ->field<>off ->Yj w tab field=Yj s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t/\ globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code&T&Loc&N&Hp&Below&Limit)E.
destruct(YbYM key _ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(Width _ Loc))E)
as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\ Yw7 u cap stride/\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yw7,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(Ydq _ _ _ _ _(Ymh(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (Yez off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAF(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbH _ _ _(Var Local key)_ _(Ybd v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybj _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yw7 w cap stride)by(unfold Yw7,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YJX;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold Yj;rewrite Other,Outside,Mu;[reflexivity|left;rewrite Yq by(pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply Ydn in Eq;[lia|change(field<18446744073709551616);lia|change(off<18446744073709551616);lia].
Qed.
Lemma YbYO {F} (s t:state 64 F)tab heap cap stride ret:
YJX s tab heap cap stride ->Yjs cap stride ->YjC cap stride ->
evaluate(YPl,s)=(Some(panSem.Return ret),t) ->
(YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Entry Fit Large E;unfold YPl in E.
pose proof Entry as(_&_&_&_&_&Low&_).
destruct(YbYN(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)
as(nodes&w&fin&Ew&KeyRoom&Key&KeepK&Run&Result&G1).
destruct(YbYN(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)
as(order&x&z&Ex&NodeRoom&Node&KeepN&Run2&Result2&G2).
destruct(YbYN(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)
as(stop&y&last& (Cy&Ty&Loy&Ny&Hp&Ly&Limit) &OrderRoom&Ord&KeepO&Run3&Result3&G3).
assert(Last:forall f,f=24 \/f=32 \/f=40 \/f=48 ->Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(Yabq cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Yabl,Yj in*;rewrite<-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
assert(Heap:exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz).
{ exists stop;split;[|auto]. unfold Yo in*;rewrite<-G1,<-G2,<-G3.
rewrite(globals_check_sound _ YAF YaaO eq_refl y last _ Cy Run3);exact Hp. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold YlW;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem YbYP {F} (s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydg _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydg pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YbYO st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YJX;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaBI.

Module QaBJ.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QaBI.
Lemma YbYQ {F} (s t:state 64 F)tab heap cap stride:
code s=Yi ->Ya s(strlit "t")tab ->Y03 s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->Yjs cap stride ->YjC cap stride ->
evaluate(Yuq,s)=(None,t) -> (YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yuq in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yh guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YbYP entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma YbYR {F} (s t:state 64 F)tab heap size stride pos cap:
code s=Yi ->Ya s(strlit "t")tab ->Y03 s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->Yjs cap stride ->YjC cap stride ->
YacJ s tab size pos ->w2n pos<=2*cap ->size<=stride ->
evaluate(Yuq,s)=(None,t) ->
exists nodes order stop,YdE t tab heap nodes order pos size stride(2*cap) /\
Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Code T Head Low Lim Fit Large((Dl&Len) & (Dp&Pos) &Dom)P Width Run.
destruct(YbYQ s t tab heap cap stride Code T Head Low Lim Fit Large Run)as
(((nodes&order&Ranges&Start&Room&K&N&O) &Count) &stop&Hstop).
pose proof(Yabx _ _ _ _ _ _ Code T Head Low Lim Fit Large Run)as L.
pose proof(Yabw _ _ _ _ _ _ 8 ltac:(auto)Code T Head Low Lim Fit Large Run)as Str.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
destruct Head as(_&_&_&Ds&S);change(Yj t tab 8=Yj s tab 8)in Str.
exists nodes,order,stop;split;[|exact Hstop].
unfold YdE,Yan;repeat first[assumption|solve[rewrite Dt;apply Dom;auto]|solve[rewrite Dt;assumption]|solve[congruence]|split].
Qed.
Theorem YbYS {F} (s t:state 64 F)tab heap idx size stride pos cap ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydf s tab(n2w 0)idx cap stride ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->
Yjs cap stride ->YjC cap stride ->YacJ s tab size pos ->
cap<w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order stop,YdE t tab heap nodes order pos size stride(2*cap) /\
Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots(Grow&Ix)P Width Size Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydg _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YHK=Some(ValWord(n2w 0)))by(unfold one;cbn[YHK eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(Yez 64)=Some n)in Read;rewrite(Ydg _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydq _ _ _ _ _(fun a b r R=>QcK.Yio(If YzS Yuq panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).

destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:Y03 two tab heap cap stride)by(unfold Y03;auto).
assert(Test:eval two YzS=Some(ValWord(n2w 1))).
{ unfold YzS;cbn[eval];rewrite(Ydg two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yuq,two)=(None,u))in Guard.
destruct(YbYR two u tab heap size stride pos cap Code T2 H Low Lim Fit Large Slots P Width Guard)as
(nodes&order&stop&Layout&Hstop&Lstop&Limit).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxT _ _ _ _ Guard));exact T2).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard) (Code:code two=Yi)).
assert(Gl:globals finish=globals u)by exact(globals_check_sound _ YAF YabW eq_refl u finish _ Cu End).
exists nodes,order,stop;split;[|split;[change(Yo finish stop);unfold Yo;rewrite Gl;exact Hstop|auto]].
pose proof Layout as(Ranges&Start&Room&Bound&W&Len&Str&K&N&Pos&O).
assert(Keep:forall f w,f<64 ->Yan u tab f w ->Yan finish tab f w).
{ intros f w B[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Dom|rewrite(Yabt u finish tab ret f B Tu End);exact Old]. }
change(YdE finish tab heap nodes order pos size stride(2*cap)).
unfold YdE;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split].
Qed.
End QaBJ.

Module QaBK.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QaBJ.
Theorem YbYT {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->
2<=cap ->cap<w2n next<=cap+1 ->YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists ns ord stop,ret=ValWord next/\ Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz/\
Ydf t tab(n2w 0) (next+n2w 1)%w(2*cap)stride/\
YdE t tab heap ns ord(pos+n2w 1)%w size stride(2*cap).
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.


assert(Fit:Yjs cap stride/\ YjC cap stride).
{ unfold Yjs,YjC;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYS entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

destruct(YbWX pre fin tab next(n2w 0) (next+n2w 1)%w size stride heap ns ord pos(2*cap)value ret
Cp Tp(YaS _ _ _)Vp Header Lz ltac:(lia)ltac:(lia)Tail)as(Id&Gl&Hf&Lf).
exists ns,ord,stop;split;[exact Id|split;[change(Yo fin stop);unfold Yo;rewrite Gl;exact Hz|auto]].
Qed.
End QaBK.

Module QaBL.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Definition Y60 {F} (s:state 64 F) (a b:word 64)size:=
exists i x y,i<size/\ Yhn s(a+n2w i)%w=Some x/\Yhn s(b+n2w i)%w=Some y/\x<>y.
Lemma YbYU {F} (s:state 64 F)p w j:
aligned 3 p ->memaddrs s p ->memory s p=Word w ->j<8 ->
Yhn s(p+n2w j)%w=Some(get_byte(n2w j)w(be s)).
Proof.
intros Align Dom Cell J.
assert(A:byte_align(p+n2w j)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact J|change(j<18446744073709551616);lia]]. }
apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
assert(L:w2n(p+n2w j)%w mod 8=j).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(w2n_lt p)as Fit;change(w2n p<18446744073709551616)in Fit.
rewrite(N.mod_small j)by lia;rewrite(N.mod_small(w2n p+j))by lia;rewrite N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
unfold Yhn,mem_load_byte;rewrite A,Cell;destruct(classical_dec _);[|contradiction].
f_equal;rewrite<-(get_byte_cycle(p+n2w j)%w _ _ ltac:(change(8<=64);lia));change(dimindex 64/8)with 8;rewrite L;reflexivity.
Qed.
Theorem YbYV {F} (s:state 64 F)a b off size x y:
let p:=(a+n2w off)%w in let q:=(b+n2w off)%w in
off+8<=size ->aligned 3 p ->aligned 3 q ->memaddrs s p ->memaddrs s q ->
memory s p=Word x ->memory s q=Word y ->x<>y ->Y60 s a b size.
Proof.
intros p q Room AP AQ DP DQ X Y Diff.
assert(W:exists j,j<8/\get_byte(n2w j)x(be s)<>get_byte(n2w j)y(be s)).
{ apply NNPP;intro None;apply Diff;apply(word_eq_of_get_byte _ _(be s));[split;[change(8<=64);lia|exists 8;reflexivity]|].
intros j B;apply NNPP;intros Neq;apply None;exists j;auto. }
destruct W as(j&Small&Ne);exists(off+j),(get_byte(n2w j)x(be s)),(get_byte(n2w j)y(be s));rewrite<-word_add_n2w,!WORD_ADD_ASSOC;fold p q.
split;[lia|split;[exact(YbYU _ _ _ _ AP DP X Small)|split;[exact(YbYU _ _ _ _ AQ DQ Y Small)|exact Ne]]].
Qed.
End QaBL.

Module QaBM.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Lemma YbYW w:ordinaryDomain w ->aligned 3 w.
Proof.
unfold ordinaryDomain;intros D;apply pan_globalsProof.in_addresses in D as(i&E&Bound).
change(i<3888119741)in Bound;change(w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8))by lia;lia.
Qed.

Definition YbYX(single:bool)(a:exp 64):=if single then LoadByte a else panLang.Load One a.
Lemma YbYY {F} (s:state 64 F)a b size off(single:bool)lhs rhs x y:
memaddrs s=ordinaryDomain ->off+(if single then 1 else 8)<=size ->
eval s lhs=Some(ValWord(a+n2w off)%w) ->eval s rhs=Some(ValWord(b+n2w off)%w) ->
eval s(YbYX single lhs)=Some(ValWord x) ->eval s(YbYX single rhs)=Some(ValWord y) ->
x<>y ->Y60 s a b size.
Proof.
intros Dom Room A B X Y Neq;destruct single;cbn[YbYX eval]in X,Y;rewrite A in X;rewrite B in Y.
- cbn[ValWord]in X,Y;fold(Yhn s(a+n2w off)%w)in X;fold(Yhn s(b+n2w off)%w)in Y.
destruct(Yhn s(a+n2w off)%w)as[u|]eqn:U;[|discriminate X].
destruct(Yhn s(b+n2w off)%w)as[v|]eqn:V;[|discriminate Y].
exists off,u,v;split;[lia|split;[exact U|split;[exact V|]]];intros ->;apply Neq;injection X as<-;injection Y as<-;reflexivity.
- cbn[ValWord mem_load mem_load_f is_wf_shape]in X,Y.
destruct(classical_dec _)as[DA|]in X;[|discriminate X];destruct(classical_dec _)as[DB|]in Y;[|discriminate Y].
assert(C:memory s(a+n2w off)%w=Word x)by(destruct(memory s(a+n2w off)%w);injection X as<-;reflexivity);assert(D:memory s(b+n2w off)%w=Word y)by(destruct(memory s(b+n2w off)%w);injection Y as<-;reflexivity).
exact(YbYV _ _ _ _ _ _ _ Room(YbYW _(eq_ind _(fun f=>f(a+n2w off)%w)DA _ Dom))
(YbYW _(eq_ind _(fun f=>f(b+n2w off)%w)DB _ Dom))DA DB C D Neq).
Qed.
End QaBM.

Module QaBN.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM.
Definition YbYZ(x y:exp 64):prog 64:=
If(Cmp NotEqual x y)(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Lemma YbYa {F} x y q(s t:state 64 F):
evaluate(Seq(YbYZ x y)q,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
(exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\a<>b) \/
evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(YbYZ _ _))in Run;
cbn[YbYZ evaluate_body eval]in Run.
destruct(eval s x)as[[[a]| | ]|]eqn:X, (eval s y)as[[[b]| | ]|]eqn:Y;try discriminate Run.
cbn[ValWord word_cmp]in Run;destruct(bool_decide(a=b))eqn:Eq.
- right;change(evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run;exact Run.
- left;exists a,b;repeat split;intro Same;apply(proj2(bool_decide_spec _))in Same;congruence.
Qed.
Definition YbYb k off:=if off=?0 then Var Local k else QU.increment k(n2w off).
Lemma YbYc {F} (s:state 64 F)k a off:Ya s k a ->
eval s(YbYb k off)=Some(ValWord(a+n2w off)%w).
Proof.
intros A;unfold YbYb;destruct(N.eqb_spec off 0)as[->|D];[rewrite(proj1 WORD_ADD_0);exact A|apply Ybd,A].
Qed.
Fixpoint fixed_comparisons(rows:list(bool*N)):prog 64:=
match rows with[]=>panLang.Return(panLang.Const(n2w 1))|(single,off)::tl=>
Seq(YbYZ(YbYX single(YbYb(strlit "a")off))
(YbYX single(YbYb(strlit "b")off)))(fixed_comparisons tl)end.
Definition YbYd size rows:=forall(single:bool)off,List.In(single,off)rows ->off+(if single then 1 else 8)<=size.
Theorem YbYe {F} rows(s t:state 64 F)a b size:
YbYd size rows ->memaddrs s=ordinaryDomain ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
evaluate(fixed_comparisons rows,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
induction rows as[|[single off]tl IH];intros Fit Dom A B Run.
- cbn[fixed_comparisons]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- destruct(YbYa _ _ _ _ _ Run)as[(x&y&X&Y&Ne)|Next].
+exact(YbYY _ _ _ _ _ _ _ _ _ _ Dom(Fit _ _(or_introl eq_refl))
(YbYc s _ a off A)(YbYc s _ b off B)X Y Ne).
+apply IH;try assumption;intros k idx In;exact(Fit k idx(or_intror In)).
Qed.
End QaBN.

Module QaBO.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w.
Definition YbYf:list(bool*N):=[(false,0);(false,8);(true,16);(true,17);(true,18);(true,19)].
Definition YbYg:list(bool*N):=[(false,0);(false,8);(false,16);(false,24);(false,32);(false,40);(true,48);(true,49);(true,50);(true,51)].
Definition size_guard size:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w size)):exp 64.
Example account_comparison_shape:cmp20=If(size_guard 20)(fixed_comparisons YbYf)panLang.Skip.
Proof. reflexivity. Qed.
Example storage_comparison_shape:cmp52=If(size_guard 52)(fixed_comparisons YbYg)panLang.Skip.
Proof. reflexivity. Qed.
Lemma YbYh {F} rows(s t:state 64 F):evaluate(fixed_comparisons rows,s)<>(None,t).
Proof.
induction rows as[|[single off]tl IH];cbn[fixed_comparisons];intro Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(YbYZ _ _))in Run;cbn[evaluate_body YbYZ]in Run.
destruct(eval s _)as[[[w]| | ]|];try discriminate Run;destruct(negb _).
+rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
+exact(IH Run).
Qed.
Lemma YbYi {F} p q(s:state 64 F):
(forall t,evaluate(p,s)<>(None,t)) ->evaluate(Seq p q,s)=evaluate(p,s).
Proof.
intros Done;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate;
destruct(evaluate(p,s))as[[r|]u]eqn:E;[reflexivity|contradiction(Done u eq_refl)].
Qed.
Lemma if_one {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite E;reflexivity. Qed.
Lemma YUB {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite E;reflexivity. Qed.
Lemma YbYj {F} p q(s:state 64 F)v:
evaluate(p,s)=v ->(forall t,v<>(None,t)) ->evaluate(Seq p q,s)=v.
Proof. intros E Exit;rewrite YbYi;[exact E|rewrite E;exact Exit]. Qed.
Lemma YbYk {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->evaluate(Seq p q,s)=evaluate(q,s).
Proof. intros E;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,E;reflexivity. Qed.
Lemma YbYl {F} (s:state 64 F)w k:Ya s(strlit "n")w ->
eval s(size_guard k)=Some(ValWord(if bool_decide(w=n2w k)then n2w 1 else n2w 0)).
Proof. intros N;cbn[size_guard eval];rewrite N;reflexivity. Qed.
Definition YbYm:=Seq cmp20(Seq cmp32(Seq cmp52
(Seq(chunk ci cn 32(wide_block YQa))(chunk ci cn 8(word_block YQa))))).
Lemma YbYn {F} (s:state 64 F):Ya s(strlit "n")(n2w 20) ->
evaluate(YbYm,s)=evaluate(fixed_comparisons YbYf,s).
Proof.
intro N;unfold YbYm;rewrite account_comparison_shape;apply YbYj;[apply if_one;rewrite(YbYl _ _ _ N);reflexivity|apply YbYh].
Qed.
Lemma YbYo {F} (s:state 64 F):Ya s(strlit "n")(n2w 52) ->
evaluate(YbYm,s)=evaluate(fixed_comparisons YbYg,s).
Proof.
intro N;unfold YbYm;rewrite account_comparison_shape;rewrite YbYk by(rewrite YUB;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(YbYl _ _ _ N);reflexivity]).
change cmp32 with(If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
rewrite YbYk by(rewrite YUB;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(YbYl _ _ _ N);reflexivity]).
rewrite storage_comparison_shape;apply YbYj;[apply if_one;rewrite(YbYl _ _ _ N);reflexivity|apply YbYh].
Qed.
End QaBO.

Module QaBP.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO.
Definition YbYp k off:exp 64:=Op Add
(if off=?0 then[Var Local k;Var Local ci]else[Var Local k;Var Local ci;panLang.Const(n2w off)]).
Lemma YbYq {F} (s:state 64 F)k a i off:Ya s k a ->Ya s ci(n2w i) ->
eval s(YbYp k off)=Some(ValWord(a+n2w(i+off))%w).
Proof.
intros A I;unfold YbYp;destruct(N.eqb_spec off 0)as[->|NZ];cbn[eval extra.OPT_MMAP];rewrite A,I.
- change(Some(ValWord(a+(n2w i+n2w 0))%w)=Some(ValWord(a+n2w(i+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(a+(n2w i+(n2w off+n2w 0)))%w)=Some(ValWord(a+n2w(i+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint streaming_checks(offs:list N) (d:N):prog 64:=
match offs with[]=>Assign Local ci(QU.increment ci(n2w d))
|off::tl=>Seq(YbYZ(LoadByte(YbYp(strlit "a")off))
(LoadByte(YbYp(strlit "b")off)))(streaming_checks tl d)end.
Definition YbYr:list N:=[0;1;2;3;4;5;6;7].




Lemma YbYs {F} offs(s t:state 64 F)a b d i size:
(forall off,List.In off offs ->off<d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s ci(n2w i) ->
evaluate(streaming_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
induction offs as[|off tl IH];intros Fit Room Dom A B I Run.
- cbn[streaming_checks]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(is_valid_value _ _ _ _)in Run|];discriminate Run.
- destruct(YbYa _ _ _ _ _ Run)as[(x&y&X&Y&Ne)|Next].
+assert(O:off<d)by(apply Fit;left;reflexivity).
exact(YbYY s a b size(i+off)true _ _ x y Dom ltac:(change(i+off+1<=size);lia)
(YbYq _ _ _ _ _ A I)(YbYq _ _ _ _ _ B I)X Y Ne).
+apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
End QaBP.

Module QaBQ.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP.
Lemma YbYt {F} (s t:state 64 F)a b size:Yl t=Yl s ->
Y60 t a b size ->Y60 s a b size.
Proof.
intros Fr;unfold Y60,Yhn;rewrite(f_equal(@memory 64 F)Fr:memory t=memory s),
(f_equal(@memaddrs 64 F)Fr:memaddrs t=memaddrs s),(f_equal(@be 64 F)Fr:be t=be s);auto.
Qed.
Lemma YbYu {F} (body:prog 64)offs d full(s t:state 64 F)a b i size:
body=streaming_checks offs d ->(forall off,List.In off offs ->off<d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->Ylx(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s)as fuel;revert s Heqfuel i.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
rewrite(YYF _ _ _ _ _ _ _ Cur Le Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Room|];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as(I&Len);pose proof(YoX _ _ _ Inc(dec_clock s)_ I)as Next.
pose proof(YoX _ _ _ Keep(dec_clock s)_ Len)as Same.
destruct(evaluate(body,dec_clock s))as[[rr|]u]eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(YbYs _(dec_clock s)_ _ _ _ _ _ Fits Room(proj2 Map)A B I Step).
- pose proof(@YB9 F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)body RO(dec_clock s)u _(proj1 Map)Step)as Frame.
apply(YbYt s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0)in Same.
eapply(IH(clock u)ltac:(lia)u eq_refl(i+d) (YQ _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+unfold Ya;rewrite(Ybk _ _ FA _ _ _ Step Logic.I);exact A.
+unfold Ya;rewrite(Ybk _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End QaBQ.

Module QaBR.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP QaBQ.
Theorem YbYv {F} (s t:state 64 F)a b i size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=size ->
size+8<dimword 64 ->cursor s ci cn i size ->
evaluate(scan_suffix ci cn YQa,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y60 s a b size.
Proof.
intros M A B Bound Fit Cur Run;destruct YaZj as(_&_&Group&Last).
set(g:=chunk ci cn 8(byte_block YQa)).
pose proof(YaZh i size 8 true _ Bound ltac:(lia)Fit ltac:(discriminate)Group s Cur)as Post.
change(evaluate(Seq g(Seq(While(chunk_guard ci cn 1 false)(last_byte YQa)) (panLang.Return(panLang.Const(n2w 1)))),s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;fold g in Post.
destruct(evaluate(g,s))as[[r|]u]eqn:Loop.
- injection Run as R End;subst r u.
exact(YbYu(byte_block YQa)YbYr 8 true s t a b i size eq_refl
ltac:(intros off In;cbn[YbYr List.In]in In;lia)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Fit M A B Bound Cur Loop).
- unfold g,chunk in Loop;rewrite Loop in Post;specialize(proj2 Post eq_refl)as Next.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While(chunk_guard ci cn 1 false)(last_byte YQa),u))as[[r|]z]eqn:Tail.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run. }
injection Run as R End;subst r z.
pose proof(@YB9 F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)g eq_refl s u _(proj1 M)Loop)as Frame.
apply(YbYt s u _ _ _ Frame).
refine(YbYu(last_byte YQa) [0]1 false u t a b(YAE i size 8)size eq_refl
ltac:(intros off[Eq|Bad];[subst;reflexivity|contradiction])eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(auto)ltac:(lia)
(YQ _ _ _ _ Loop M)_ _(Ya0X _ _ _ Bound)Next Tail).
+unfold Ya;rewrite(Ybk(strlit "a")g eq_refl _ _ _ Loop Logic.I);exact A.
+unfold Ya;rewrite(Ybk(strlit "b")g eq_refl _ _ _ Loop Logic.I);exact B.
Qed.
End QaBR.

Module QaBS.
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
Import Qa1 Q2U QbW QcV QQ QfG Qat QaE QT QU QpD QtP QaD QN QZP QaK Qc9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg QIH QtG Qa4 QaZ Qdl QaB9 Qa35 QaBA Qac Qbf QaP QaBB QjO.
Import alignment byte.
Import QaBL.

Import SourceSemantics Parameters.
Import QaBM QaBN Qa2w QaBO QaBP Qac QaP QaBQ QaBR QaBG.
Theorem YbYw {F} (s t:state 64 F)a b size:
mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w size) ->
(size=20 \/size=52) ->evaluate(Yh guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
Y60 s a b size.
Proof.
intros M A B Len Width Run;rewrite<-YaZf in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero&fin& [= <-] &Body&_).
set(st:=set_var ci(ValWord(n2w 0))s)in*.
assert(AS:Ya st(strlit "a")a)by(apply Yat;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yat;[discriminate|exact B]).
assert(LS:Ya st cn(n2w size))by(apply Yat;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YQa)YbYm panLang.Skip)(scan_suffix ci cn YQa),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YbYt s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YQa))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- destruct Width as[->| ->].
+rewrite(YbYn st LS)in Body;destruct(evaluate(fixed_comparisons YbYf,st))as[[rr|]u]eqn:E;
[injection Body as ->_|contradiction(YbYh _ _ _ E)].
apply(YbYe YbYf st u a b 20);[intros single off In;cbn[YbYf List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;vm_compute;discriminate||reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
+rewrite(YbYo st LS)in Body;destruct(evaluate(fixed_comparisons YbYg,st))as[[rr|]u]eqn:E;
[injection Body as ->_|contradiction(YbYh _ _ _ E)].
apply(YbYe YbYg st u a b 52);[intros single off In;cbn[YbYg List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;vm_compute;discriminate||reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body;
apply(YbYv st fin a b 0 size M AS BS(N.le_0_l _)ltac:(destruct Width as[->| ->];reflexivity) (conj(YaS _ _ _)LS)Body).
Qed.
End QaBS.

Module Qlp.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy QN0 QYL QgP.

Import QaBK Qa37 Qa35 QIH Qwd Qa0B Qoe Q2U Qac QaP QaBS QaBL QaBG QaBQ QaB9 QaBB QjO.
Definition YcT {F} (s:state 64 F)addr(d:word 64):=
option_map(fun byte=>Y82(w2n byte)(w2n d mod 8))(Yhn s(addr+n2w(w2n d/8))%w).
End Qlp.

Module Q2O.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE.
Import alignment.
Import QkV Q23 QaBC Q4J QjO Qlp.
Definition YbYx(order:word 64)cap key:=w2n order+(cap+1)*8<=w2n(key:word 64).
End Q2O.

Module QfB.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE.
Import alignment.
Import QkV Q23 QaBC Q4J QjO Qlp Q2O QaB7 Qy7 Qc9 Qo0 QoT QKT.
Lemma YbYy {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:
code s=Yi ->Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w ->Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->
evaluate(Y7v,s)=(None,t) ->
locals t=locals s/\ (forall off,off+8<=88 ->Yj t tab off=Yj s tab off) /\
(forall a,w2n nodes<=w2n a \/w2n a+8<=w2n tab ->memory t a=memory s a) /\
Qc9.YbL s Y7v(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YZm=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YZm;cbn[eval extra.OPT_MMAP];rewrite(Ydg _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YZm(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof(YaZA s YZm(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
Lemma YbYz {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/w2n a+8<=w2n tab ->~YUF nodes idx a ->a<>Yfl order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbYy two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YbXk u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Lemma YbZ0 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/w2n a+8<=w2n tab ->~YUF nodes next a ->a<>Yfl order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YbYz pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp
(YXG pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.

Definition YzG(tab order:word 64)cap(key:word 64)size:=
YbYx order cap key \/w2n key+size+7<=w2n tab.
Lemma YbZ1 tab nodes order cap key size:
YlW tab nodes order cap ->YzG tab order cap key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j)in(w2n nodes<=w2n a \/w2n a+8<=w2n tab) /\YbY1 tab nodes cap a/\
forall pos,w2n pos<=cap ->a<>Yfl order pos.
Proof.
intros(Header&Room&Lim)Above Fit j J a;unfold YzG,YbYx in Above.
assert(Cell:w2n a=(w2n key+j)/8*8)by(unfold a,byte_align;rewrite w2n_align,Yzq by lia;reflexivity).
split;[lia|split;[split|]].
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite(Yq tab off ltac:(pose proof(w2n_lt nodes);lia))in Eq;lia.
- intros idx off B O Eq;apply(f_equal w2n)in Eq;assert(Small:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yq7 nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)B ltac:(lia))in Eq;lia.
- intros pos Pos Eq;apply(f_equal w2n)in Eq;rewrite(YMy _ _ _ Lim Pos)in Eq;lia.
Qed.
Theorem YbZ2 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->YcT t key d=YcT s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZ1 _ _ _ _ _ _(proj1 Layout)Above Fit j J)as(Lo& (Header&Nodes) &Ord).
pose proof(YbZ0 _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run)as Frame.
unfold YcT;fold j;f_equal;apply(YbY3 _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off&In&Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End QfB.

Module Q3Z.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V QIX Q2F.
Lemma YbZ3 {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j off:
YlW tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->off<32 ->
off<>0 ->(off<>8/\off<>16 \/j<>ni/\j<>p) ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
memory t(YbO nodes j(n2w off))=memory s(YbO nodes j(n2w off)).
Proof.
intros(Low&Room&Limit)BI BL BN BP BJ Small NZ Kind T Read I L N P Run.
destruct(YbXn _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbO nodes j(n2w off)))as[Same|(w&Val&In)];[exact Same|exfalso].
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>YbO nodes j(n2w off))by
(apply(Yy7 tab nodes cap j(n2w off)56 Sep BJ);[rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]|reflexivity]).
unfold YPF in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbO _ ?i(n2w ?k)=_=>pose proof(YbXg nodes order cap i j k off Room ltac:(assumption)BJ ltac:(reflexivity)Small Eq)as[EI EO];intuition congruence end.
Qed.
End Q3Z.

Module QKe.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc.




Lemma link_value {F} (s:state 64 F)nodes i off w:Yfq s nodes i off w ->Ykd s nodes i off=w.
Proof. unfold Yfq,Ykd;intros E;rewrite E;reflexivity. Qed.
End QKe.

Module Q3P.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V Qhu QaP.
Definition YbZ4 {F} (s:state 64 F)tab ni:=
Ya s(strlit "t")tab/\Ya s(strlit "ni")ni/\Ya s(strlit "p")(n2w 0).
Definition YbZ5 {F} p tab ni:=forall(s t:state 64 F)ret,YbZ4 s tab ni ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 56=Word ni.
Lemma YbZ6 {F} head tail tab ni:
all_returns(fun _=>false)head=true ->
framed(strlit "t")head=true ->framed(strlit "ni")head=true ->framed(strlit "p")head=true ->
@YbZ5 F tail tab ni ->@YbZ5 F(Seq head tail)tab ni.
Proof.
intros No FT FI FP Post s t ret(T&I&P)Run.
destruct(Ydq head tail s t ret(YL3(fun _=>false) (fun _=>False)ltac:(intros;discriminate)head No)Run)
as(u&H&E);apply(Post u t ret);[|exact E].
unfold YbZ4,Ya in*;rewrite(Ybk _ _ FT s u None H Logic.I),
(Ybk _ _ FI s u None H Logic.I),(Ybk _ _ FP s u None H Logic.I);auto.
Qed.
Definition YbZ7:=site[right_seq;right_seq;right_seq;right_seq]YZS.
Lemma YbZ8 {F} tab ni:@YbZ5 F YbZ7 tab ni.
Proof.
intros s t ret(T&I&P)Run.
change(evaluate(Seq(site[left_seq]YbZ7) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydq _ _ _ _ _(YL3(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (site[left_seq]YbZ7)eq_refl)Run)
as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
change(evaluate(If(Cmp Equal(Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site[left_seq]YbZ7 with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body eval]in Write;rewrite P in Write.
change(evaluate(Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")),s)=(None,u))in Write.
exact(proj1(proj2(YbH s u _(Var Local(strlit "ni"))_ _(Ybd _ _ _(n2w 56)T)I Write))).
Qed.
Lemma YbZ9 {F} tab ni:@YbZ5 F YZS tab ni.
Proof.
let p:=eval cbv[YZS Yut Yoq Yjy site Yh guestFn_htab_set panLang.body]in YZS in change(@YbZ5 F p tab ni).
do 4(apply YbZ6;[reflexivity|reflexivity|reflexivity|reflexivity|]).
apply YbZ8.
Qed.
Theorem YbZA {F} (s t:state 64 F)tab nodes ni ret:
YbZ4 s tab ni ->eval s(Yez 40)=Some(ValWord nodes) ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->Yj t tab 56=Word ni.
Proof.
intros(T&I&P)Read Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(Yez 40))YZS,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;
cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
eapply YbZ9;[|exact Run];unfold YbZ4;repeat split;apply Yat;[discriminate|exact T|discriminate|exact I|discriminate|exact P].
Qed.
End Q3P.

Module Q5A.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Qjx QgP Qjc Q3Z QKe Q3P QkV Q2F.
Lemma YbZB {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
memory t(Yfl order j)=memory s(Yfl order j).
Proof.
intros Layout BI BL BN BP BJ T Read I L N P Run.
destruct(YbXn _ _ _ _ _ _ _ _ _ T Read I L N P Run(Yfl order j))as[Same|(w&Val&In)];[exact Same|exfalso].
pose proof Layout as(Low&Room&Limit).
assert(Hdr:(tab+n2w 56)%w<>Yfl order j).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy _ _ _ Limit BJ)in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64))with 56 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia. }
unfold YPF in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:first[contradiction|match type of Eq with YbO _ ?i(n2w ?k)=_=>exact(proj1(YbXE tab nodes order cap i i j k Layout ltac:(assumption)ltac:(assumption)BJ ltac:(reflexivity))Eq)end].
Qed.
End Q5A.

Module Q5B.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy.
Lemma YbZC {F} fields(s t:state 64 F)nodes idx bit ret:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k(map fst fields) ->memaddrs s(YbO nodes idx(n2w k)).
Proof.
revert s;induction fields as[|[off use_bit]tl IH];intros s Ns I Bit Run k In;[contradiction|].
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Body).
pose proof(proj1(Ybj _ _ _ _ Put))as Lu.
destruct In as[<-|In].
- assert(V:eval s(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0)))by(destruct use_bit;[exact Bit|reflexivity]).
exact(proj1(YbH _ _ _ _ _ _(YB4 s _ _ _(n2w off)Ns I)V Put)).
- rewrite<-(proj1(evaluate_invariants _ _ _ _ Put)).
apply(IH u ltac:(unfold Ya;rewrite Lu;exact Ns)ltac:(unfold Ya;rewrite Lu;exact I)ltac:(unfold Ya;rewrite Lu;exact Bit)Body k In).
Qed.
Theorem YbZD {F} (s t:state 64 F)tab nodes next cap bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YDT s tab next cap ->w2n next<=w2n cap ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k[0;8;16;24] ->memaddrs s(YbO nodes next(n2w k)).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaZ9 entry z tab next cap id eq_refl Head Bound Call)as(-> &Count&Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes)).
{ apply(Ydg _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w)by(intro Eq;pose proof(proj1(Ydn tab 40 64 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->);change(eval pre(Yez 40)=Some v)in Get;rewrite Read in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
intros k In;change(memaddrs entry(YbO nodes next(n2w k)));rewrite<-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(YbO nodes next(n2w k))).
apply(YbZC YbVy stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init k In).
Qed.
End Q5B.

Module Q7o.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QaB8 QyE Q23 QIX QkV QxG.
Theorem YbZE {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(Yfl order j)=memory s(Yfl order j)).
Proof.
intros M T V H B P Lay Run;pose proof(YbXm _ _ _ _ _ _ _ _ _ _ _ _ _ M T V H B P Lay Run)as Keep.
pose proof(proj1 Lay)as R;pose proof R as(Lo&NR&OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(YbO nodes i(n2w off)))by(rewrite(Yq7 nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YbXE tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k&In&Eq);apply D;exact(proj1(YbXg nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Yfl order j)=w2n order+w2n j*8)by exact(YMy _ _ _ OR J).
assert(A:w2n nodes<=w2n(Yfl order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+intros(k&In&Eq);apply(proj1(YbXE tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YMy _ pos _ OR ltac:(lia))in Eq;lia.
Qed.
End Q7o.

Module Q9N.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA Qa1 Qeg Q9E Qxy Q23.
Theorem YbZF {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall off w,off+8<=88 ->off<>24 ->off<>64 ->Yan s tab off w ->Yan t tab off w.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWW entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros off w Limit CountOff NextOff Slot.
pose proof(YXG pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
destruct(YacC pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail)as(_&Frame).
destruct(Post off w Limit NextOff Slot)as(Domain&Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Domain|change(Yj fin tab off=Word w);rewrite Frame by assumption;exact Cell].
Qed.
End Q9N.

Module QaBT.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P.
Lemma YbZG {F} (s t:state 64 F)tab nodes order cap ni nl n p ret i off child:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n i<=cap ->
i<>ni ->(off=8 \/off=16) ->YkI s nodes i off child ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YkI t nodes i off child \/(i=p/\YkI t nodes i off ni).
Proof.
intros(Hdr&Room&Lim)BI BL BN BP Index Fresh O(V&D)T Read I L N P Run.
assert(D':memaddrs t(YbO nodes i(n2w off)))by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
destruct(YbXn _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbO nodes i(n2w off)))as[Same|(w&Hit&In)].
{ left;split;[unfold Yfq;rewrite Same;exact V|exact D']. }
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
unfold YPF in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as W;apply(f_equal fst)in Eq;cbn[snd]in W;cbn[fst]in Eq;subst w.
all:try match type of Eq with YbO _ ?idx(n2w ?k)=_=>
destruct(YbXg nodes order cap idx i k off Room ltac:(assumption)Index ltac:(reflexivity)ltac:(lia)Eq)as(Same&Offset);
first[solve[exfalso;intuition congruence]|right;split;[symmetry;exact Same|split;assumption]]end.
exfalso;apply(Yy7 tab nodes cap i(n2w off)56 Sep Index);[destruct O as[->| ->];reflexivity|reflexivity|exact Eq].
Qed.
End QaBT.

Module QLe.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P QaBT.
Definition Yj5(live:word 64->Prop)ni nl i:=live i \/i=ni \/i=nl.
Definition Ylb(tag:word 64->word 64)ni nl d bits i:=
if decide(i=ni)then d else if decide(i=nl)then bits else tag i.
Theorem YbZH {F} (s t:state 64 F)tab nodes order cap ni nl n p d bits live tag ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->YqV s nodes bits live tag ->
YkI s nodes ni 24 d ->YkI s nodes nl 24 bits ->
memaddrs s(YbO nodes ni(n2w 8)) ->memaddrs s(YbO nodes ni(n2w 16)) ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
YqV t nodes bits(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP Fresh Free Sub Bound Parent Strict Tree NT LT D8 D16 T Read I L N P Run.
pose proof(Bound n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as End.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Tags:forall i v,w2n i<=cap ->YkI s nodes i 24 v ->YkI t nodes i 24 v).
{ intros i v B(Val&M);split;[unfold Yfq;rewrite(YbZ3 s t tab nodes order cap ni nl n p ret i 24 Range BI BL BN BP B eq_refl ltac:(discriminate)ltac:(left;split;discriminate)T Read I L N P Run);exact Val|rewrite Dom;exact M]. }
set(live':=Yj5 live ni nl);set(tag':=Ylb tag ni nl d bits).
assert(Old:forall i,live i ->tag' i=tag i)by(intros i V;unfold tag',Ylb;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d)by(unfold tag',Ylb;destruct(decide _);congruence).
assert(Leaf:tag' nl=bits)by(unfold tag',Ylb;repeat destruct(decide _);congruence).
assert(VI:live' ni)by(unfold live',Yj5;auto).
assert(VL:live' nl)by(unfold live',Yj5;auto).
assert(VN:live' n)by(unfold live',Yj5;auto).
intros i[Live|[->| ->]].
- rewrite Old by exact Live;destruct(Tree i Live)as(Tag&Upper&Children).
split;[apply Tags;[apply Bound;exact Live|exact Tag]|split;[exact Upper|]].
intro Branch;destruct(Children Branch)as(l&h&EL&EH&LL&LH&LtL&LtH).
assert(Child:forall off c,off=8 \/off=16 ->YkI s nodes i off c ->live c ->w2n(tag i)<w2n(tag c) ->
exists child,YkI t nodes i off child/\ live' child/\w2n(tag i)<w2n(tag' child)).
{ intros off c Port Field LC Lt;destruct(YbZG s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP(Bound i Live)
ltac:(intro Eq;apply Fresh;rewrite<-Eq;exact Live)Port Field T Read I L N P Run)as[Same|(-> &Replacement)].
- exists c;rewrite Old by exact LC;unfold live',Yj5;auto.
- exists ni;rewrite New;auto. }
destruct(Child 8 l(or_introl eq_refl)EL LL LtL)as(l' &Left&LLive&Lrank).
destruct(Child 16 h(or_intror eq_refl)EH LH LtH)as(h' &Right&HLive&Hrank).
exists l',h';auto 8.
- rewrite New;split;[exact(Tags _ _ BI NT)|split;[lia|intros _]].
destruct(YbXh s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist
ltac:(intro Eq;apply Fresh;rewrite Eq;exact Sub)ltac:(intro Eq;apply Free;rewrite Eq;exact Sub)NP T Read I L N P Run)as(_&_&_&Branches&_).
destruct Branches as[(A&B)|(A&B)];[exists nl,n|exists n,nl];rewrite Leaf,(Old n Sub);unfold YkI;rewrite Dom;intuition lia.
- rewrite Leaf;split;[exact(Tags _ _ BL LT)|split;[reflexivity|contradiction]].
Qed.
End QLe.

Module QaBU.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Qjx Q2V QIX Q2F.
Lemma YbZI {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j:
YlW tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->j<>ni ->j<>nl ->j<>n ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
memory t(YbO nodes j(n2w 0))=memory s(YbO nodes j(n2w 0)).
Proof.
intros(Low&Room&Limit)BI BL BN BP BJ DI DL DN T Read I L N P Run.
destruct(YbXn _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbO nodes j(n2w 0)))as[Same|(w&Val&In)];[exact Same|exfalso].
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>YbO nodes j(n2w 0))by
(apply(Yy7 tab nodes cap j(n2w 0)56 Sep BJ);reflexivity).
unfold YPF in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbO _ ?i(n2w ?k)=_=>pose proof(YbXg nodes order cap i j k 0 Room ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];intuition congruence end.
Qed.
End QaBU.
