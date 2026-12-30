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
Module QIT.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ.
Definition push_address:exp 64:=Op Add[Ya9(strlit "ev")8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition YbU9:prog 64:=match Yi guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Definition YbUA:prog 64:=match YbU9 with Seq _ p=>p|_=>panLang.Skip end.
Example push_tail_shape:YbU9=Seq(Store push_address(Var Local(strlit "v")))YbUA.
Proof. reflexivity. Qed.
Lemma YbUB {F} (s:state 64 F)base sp:eval s(Ya9(strlit "ev")8)=Some(ValWord base) ->Ya s(strlit "sp")sp ->eval s push_address=Some(ValWord(base+n2w(32*w2n sp))%w).
Proof.
intros B Sp.
assert(P:eval s(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(sp*n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sp;reflexivity).
pose proof(QjU.YaL6 s _ _ _ _ B P)as Sum.
rewrite<-(n2w_w2n sp)in Sum at 1;rewrite word_mul_n2w,N.mul_comm in Sum;exact Sum.
Qed.
Theorem YbUC {F} (s t:state 64 F)ev rec tail base count sp r:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->YbU0 ev rec tail base count ->Ya s(strlit "sp")sp ->w2n sp<count ->Yj s ev 8=panSem.Word base ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(YbU9,s)=(r,t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place Region Sp Less Base Width E.
assert(D:memaddrs s(ev+n2w 8)%w)by(apply(Ycg _ _ _ M(proj1 Place));vm_compute;congruence).
assert(A:=YbUB s base sp(YeI _ ev 8 base(proj1 Ch)D Base)Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;pose proof(proj1 Region);lia).
rewrite push_tail_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store push_address(Var Local(strlit "v")),s))as[o u]eqn:Put.
destruct(YbU1 s u ev rec tail base _ count(w2n sp)push_address(Var Local(strlit "v"))o Ch Region Less Addr A Width Put)as(Cu&W).
destruct o;[injection E as _<-;split;[exact Cu|lia]|].
set(cap:=Ygt s((ev,rec)::tail)).
assert(Q:cap_check YbSs[]YbU2 YbUA=true)by(vm_compute;reflexivity).
exact(YbSq ev rec tail cap YbSs YbU2 Place YbU3(YbSt _ _ _ _ Place)_[]Q u t r(YQ _ _ _ _ Put M) (fun k In=>False_rect _ In) (conj Cu(N.eq_le_incl _ _ W))E).
Qed.
End QIT.
Module QaAR.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK.
Definition YbUD:prog 64:=QgA.copy_call(Var Local(strlit "ns")) (Ya9(strlit "ev")8)
(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]).
Definition YbUE:prog 64:=Seq YbUD(Seq(Store(Yfs(strlit "ev")8)(Var Local(strlit "ns")))
(Store(Yfs(strlit "ev")232)(Var Local(strlit "ncap")))).
Lemma YbUF ev rec tail base count:Yjo ev rec tail ->w2n base+32*count<=w2n rec ->YbU0 ev rec tail base count.
Proof.
intros Place Low;split;[pose proof(w2n_lt rec);lia|].
refine(Yayb _ _ _ _(YbTy _ _ _ _ Place(N.le_refl(w2n rec))));intros a A;right;lia.
Qed.
Lemma YbUG {F} (s:state 64 F)k w:Ya s k w ->eval s(Panop Mul[Var Local k;panLang.Const(n2w 32)])=Some(ValWord(n2w(32*w2n w))).
Proof.
intros W;cbn[eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(w*n2w 32)%w)=Some(ValWord(n2w(32*w2n w)))).
rewrite<-(n2w_w2n w)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem YbUH {F} (s t:state 64 F)ev rec tail ns sp capacity:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n ns+32*w2n capacity<=w2n rec ->evaluate(YbUE,s)=(None,t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)=Ygt s((ev,rec)::tail) /\
Yj t ev 8=panSem.Word ns/\Yj t ev 232=panSem.Word capacity/\locals t=locals s/\globals t=globals s.
Proof.
intros M Ch Place Ns Sp Cap Bigger Limit Low Run.
destruct(Ya3 _ _ _ _ Run)as(u&Copy&Rest).
destruct(Ya3 _ _ _ _ Rest)as(v&Base&Size).
pose proof(proj1(Yayc _ _ _ Place))as Room.
destruct(QgA.copy_call_range s u(Var Local(strlit "ns")) (Ya9(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YbUG _ _ _ Sp)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt rec);lia)Copy)as(Loc&Around).
pose proof(globals_check_sound _ YAP YbUD eq_refl s u _(proj1 M)Copy)as G.
pose proof(YbTy ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a A;apply Around;right;lia).
destruct Ch as(Ev&Cur&C).
assert(Cu:YaM u ev rec tail).
{ split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact(Yaxa _ _ _ _ _ _ C(fun f I=>proj2(Cells f I))Keep)]]. }
pose proof(Y4C s u _ _ Cells Keep)as W.
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbK _ _ _ _ _ _(YdC u _ ev 8(proj1 Cu)) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_&New&O1).
destruct(Ybl _ _ _ _ Base)as(Lv&Gv).
destruct(YbSe u v ev rec tail 8 Cu Place ltac:(lia)ltac:(cbn[YaxW List.In];intuition lia)Gv O1)as(Cv&W1).
assert(CapV:Ya v(strlit "ncap")capacity)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbK _ _ _ _ _ _(YdC v _ ev 232(proj1 Cv)) (CapV:eval v(Var Local(strlit "ncap"))=Some(ValWord capacity))Size)as(_&NewCap&O2).
destruct(Ybl _ _ _ _ Size)as(Lt&Gt).
destruct(YbSe v t ev rec tail 232 Cv Place ltac:(lia)ltac:(cbn[YaxW List.In];intuition lia)Gt O2)as(Ct&W2).
split;[exact Ct|split;[lia|split;[unfold Yj;rewrite O2;[exact New|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|split;[exact NewCap|split;congruence]]]].
Qed.
End QaAR.
Module QRn.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC.
Definition YbUI:prog 64:=DecCall(strlit "ns")One(strlit "scratch_alloc")
[Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]]YbUE.
Lemma YbUJ {F} key sh f es body(s t:state 64 F):evaluate(DecCall key sh f es body,s)=(None,t) ->exists vs b ls rt val u z,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\
evaluate(body,set_var key val(set_locals(locals s)u))=(None,z) /\ t=YcQ s z key.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[o|]u]eqn:B;[destruct o|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(body,_))as[r z]eqn:Run;injection E as -> <-.
exists vs,b,ls,rt,v,u,z;auto.
Qed.
Lemma YbUK(lc:fmap mlstring(panSem.v 64))k v:res_var(lc|+ (k,v)) (k,FLOOKUP lc k)=lc.
Proof. apply fmap_eq_flookup;intro x;rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence. Qed.
Import Qk5.
Definition YbUL {F} (s t:state 64 F)ev rec tail capacity:=YaM t ev rec tail/\Ygt t((ev,rec)::tail)=Ygt s((ev,rec)::tail) /\
Yj t ev 232=panSem.Word capacity/\locals t=locals s/\
exists ns,Yj t ev 8=panSem.Word ns/\YbU0 ev rec tail ns(w2n capacity) /\w2n ns+32*w2n capacity<=w2n rec/\child_arena t rec.
Theorem YbUM {F} (s t:state 64 F)ev rec tail sp capacity fp top:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<w2n capacity ->w2n capacity<=1024 ->evaluate(YbUI,s)=(None,t) ->YbUL s t ev rec tail capacity.
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below Bigger Limit E.
destruct(YbUJ _ _ _ _ _ s t E)as(vs&b&ls&rt&val&u&z&A&L&B&Install& ->).
pose proof(YbUG _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in*.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(YyZ bytes entry u val(proj1 M)eq_refl B)as(p&low&H&Fp&Lower&Fits& -> &Mem&G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as<-.
set(ns:=Yqi bytes top)in*;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
assert(Low:w2n ns+32*w2n capacity<=w2n rec)by lia.
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YQ _ _ _ _ B M).
destruct Ch as(Ev&Cur&C).
assert(Chx:YaM x ev rec tail).
{ split;[change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev|split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G,FLOOKUP_UPDATE;exact Cur|]].
apply(Yaxa s x ev rec _(fun _=>True)C);[intros f I i In;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a)Mem)]. }
assert(W:Ygt x((ev,rec)::tail)=Ygt s((ev,rec)::tail)).
{ apply(Y4C _ _ _(fun _=>True));[intros f In;split;intros i J;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a)Mem)]. }
assert(K:Ya x(strlit "sp")sp/\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(YbUH x z ev rec tail ns sp capacity Map Chx Place eq_refl(proj1 K) (proj2 K)Bigger Limit Low Install)as(Cz&Wz&Base&Capacity&Loc&Gz).
lazymatch goal with|-YbUL _ ?final _ _ _ _=>destruct(Ysm z final _ _ _ eq_refl Cz)as(Cf&Wf)end.
split;[exact Cf|split;[lia|split;[exact Capacity|split]]].
- unfold YcQ;cbn[set_locals locals];rewrite Loc;apply YbUK.
- exists ns;split;[exact Base|split;[exact(YbUF _ _ _ _ _ Place Low)|split;[exact Low|]]].
exists fp,ns;change(globals(YcQ s z(strlit "ns")))with(globals z);rewrite Gz;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption||lia.
Qed.
End QRn.
Module QJw.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT.
Lemma YbUN {F} k e b(s t:state 64 F)w r:eval s e=Some(ValWord w) ->evaluate(Dec k One e b,s)=(r,t) ->exists u,evaluate(b,set_var k(ValWord w)s)=(r,u) /\Yy t=Yy u.
Proof.
intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E.
assert(S:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite S in E.
destruct(evaluate(b,_))as[o u]eqn:B;injection E as -> <-;exists u;auto.
Qed.
Theorem YbUO {F} (s t:state 64 F)ev rec tail base capacity sp r:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->YbU0 ev rec tail base(w2n capacity) ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Room Limit Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M(proj1 Place));destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp r(YeI s ev 16 sp(proj1 Ch) (D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u capacity r(YeI x ev 232 capacity(proj1 Ch) (D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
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
destruct(Ysm s y ev rec tail eq_refl Ch)as(Cy&W).
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbUC y v ev rec tail base(w2n capacity)sp r M Cy Place Bank S Room Base Wid Body)as(Cv&Bound).
destruct(Ysm v t ev rec tail(eq_trans Last End)Cv)as(Ct&Eq);split;[exact Ct|lia].
Qed.
End QJw.
Module QPz.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw.
Definition YbUP:prog 64:=If(Cmp Lower(panLang.Const(n2w 1024))(Var Local(strlit "ncap")))
(Assign Local(strlit "ncap")(panLang.Const(n2w 1024)))panLang.Skip.
Definition YbUQ:prog 64:=Dec(strlit "ncap")One(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq YbUP YbUI).
Definition Yzg(w:word 64):=N.min 1024(2*w2n w).
Lemma YbUR {F} (s t:state 64 F)size:Ya s(strlit "ncap")(n2w size) ->size<dimword 64 ->evaluate(YbUP,s)=(None,t) ->t=(if 1024<?size then set_var(strlit "ncap")(ValWord(n2w 1024))s else s).
Proof.
intros K Bound E;rewrite evaluate_eqn in E;cbn[YbUP evaluate_body eval]in E;rewrite K in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 1024:word 64))with 1024 in E;rewrite w2n_n2w,N.mod_small in E by exact Bound.
destruct(1024<?size)eqn:C in*.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-;reflexivity|discriminate E].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;reflexivity.
Qed.
Lemma YbUS {F} (s t:state 64 F)ev rec tail sp cap fp top:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->evaluate(YbUQ,s)=(None,t) ->YbUL s t ev rec tail(n2w(Yzg cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo O Below At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[YbUQ evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq YbUP YbUI,x)with(o,u)=>(o,YcQ s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq YbUP YbUI,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya3 _ _ _ _ B)as(y&Clamp&Alloc).
pose proof(YbUR x y size eq_refl Fit Clamp)as Y.
set(n:=Yzg cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yzg;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yy y=Yy s/\ mapped y/\locals y=locals s|+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yzg;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq&My&Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
destruct(Ysm s y _ _ _ Eq Ch)as(Cy&W).
assert(Keys:Ya y(strlit "sp")sp/\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
destruct(YbUM y u ev rec tail sp(n2w n)fp top My Cy Place(proj1 Keys) (proj2 Keys)ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)O Below ltac:(rewrite Ncap;unfold n,Yzg;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Cu&Wu&New&Lu&Base).
lazymatch goal with|-YbUL _ ?final _ _ _ _=>destruct(Ysm u final _ _ _ eq_refl Cu)as(Cf&Wf)end.
split;[exact Cf|split;[lia|split;[exact New|split;[|exact Base]]]].
unfold YcQ;cbn[set_locals locals];rewrite Lu,Loc;apply YbUK.
Qed.
End QPz.
Module QV5.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ.
Definition push_address:exp 64:=Op Add[Ya9(strlit "ev")8;Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]].
Import QIT.
Theorem YbUT {F} (s t:state 64 F)ev base sp cap ret:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->Ya s(strlit "sp")sp ->w2n base+32*w2n cap<=w2n ev ->w2n sp<w2n cap ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(YbU9,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yj t ev 8=panSem.Word base/\Yj t ev 232=panSem.Word cap/\Yj t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Frame Ev B C Sp Gap Space Width R.
assert(Valid:memaddrs s(ev+n2w 8)%w)by(apply(Ycg _ _ _ M Frame);vm_compute;congruence).
assert(D:=YbUB s base sp(YeI _ ev 8 base Ev Valid B)Sp).
pose proof(w2n_lt ev)as EV.
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp)by(apply Yq;lia).
rewrite push_tail_shape in R;destruct(YcO _ _ _ _ _ _ R)as(u&Put&Rest).
destruct(YLG push_address(Var Local(strlit "v"))s u None _ 32 D ltac:(lia)ltac:(intros v V;pose proof(Width v V);lia)Put)as[Gu Keep].
destruct(Ybl _ _ _ _ Put)as[Lu _].
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Su:Ya u(strlit "sp")sp)by(unfold Ya;rewrite Lu;exact Sp).
destruct(YcO _ _ _ _ _ _ Rest)as(z&Write&End).
assert(Plus:eval u(Op Add[Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(sp+n2w 1)%w))by(apply Ybe;exact Su).
destruct(YbK u z _ _ _ _(YdC u _ ev 16 Eu)Plus Write)as(_&Cell&Other).
destruct(Ybl _ _ _ _ Write)as(_&Gz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Room:w2n ev+280<=dimword 64)by(destruct Frame as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[exact(eq_trans Gz Gu)|split;[|split;[|exact Cell]]].
all:unfold Yj;change(memory(empty_locals z))with(memory z);rewrite Other;[rewrite Keep|];try assumption;try solve[intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];right;rewrite Addr;rewrite Yq by lia;lia.
Qed.
End QV5.
Module QpL.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ.
Definition YbUU:prog 64:=match Yi guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq test _))=>test|_=>panLang.Skip end.
Definition YbUV:prog 64:=match Yi guestFn_stack_push with Dec _ _ _(Dec _ _ _(Seq _ p))=>p|_=>panLang.Skip end.
Lemma YbUW {F} (s t:state 64 F)sp cap r:Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->w2n sp=w2n cap ->w2n cap<1024 ->evaluate(YbUU,s)=(r,t) ->evaluate(YbUQ,s)=(r,t).
Proof.
intros S C At Small E;rewrite evaluate_eqn in E;cbn[YbUU Yi guestFn_stack_push body evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,At,N.ltb_irrefl in E;cbn[negb]in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
change(w2n(n2w 1024:word 64))with 1024 in E;apply N.ltb_lt in Small;rewrite Small in E;cbn[negb]in E.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Lemma YbUX {F} (s t:state 64 F)sp r:Ya s(strlit "sp")sp ->w2n sp<1024 ->evaluate(YbUV,s)=(r,t) ->evaluate(YbU9,s)=(r,t).
Proof.
intros S Small E;rewrite evaluate_eqn in E;cbn[YbUV Yi guestFn_stack_push body evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite S in E;cbn[ValWord word_cmp]in E.
destruct(bool_decide(sp=n2w 1024))eqn:Eq in E.
{ apply bool_decide_spec in Eq;subst sp;change(1024<1024)in Small;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Import QV5 Qk5.
Theorem YbUY {F} (s t:state 64 F)ev rec tail sp cap fp top ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail) /\
exists base,YbU0 ev rec tail base(Yzg cap) /\w2n base+32*Yzg cap<=w2n ev/\child_arena t rec/\
Yj t ev 8=panSem.Word base/\Yj t ev 16=panSem.Word(sp+n2w 1)%w/\Yj t ev 232=panSem.Word(n2w(Yzg cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M(proj1 Place));destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp(proj1 Ch) (D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u cap _(YeI x ev 232 cap(proj1 Ch) (D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUU YbUV,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUU,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbUW y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yiq YbUQ eq_refl y v _ R). }
rename Body into After.
destruct(Ysm s y _ _ _ eq_refl Ch)as(Cy&W).
destruct(YbUS y mid ev rec tail sp cap fp top M Cy Place(proj1 K) (proj2 K)Hi Lo Ordered Below At Range(YbUW y mid sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test))as(Cm&WM&New&Loc&ns&Base&Bank&BelowRec&Arena).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(YbUX mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Sz:w2n(n2w(Yzg cap):word 64)=Yzg cap).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yzg;change(dimword 64)with 18446744073709551616;lia]. }
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbUC mid v ev rec tail ns _ sp _(YQ _ _ _ _ Test(M:mapped y))Cm Place Bank Sm ltac:(rewrite Sz;unfold Yzg;lia)Base Wid Tail)as(Cv&Bound).
assert(Gap:w2n ns+32*w2n(n2w(Yzg cap):word 64)<=w2n ev)by(destruct Place as(_&RR&_);lia).
destruct(YbUT mid v ev ns sp(n2w(Yzg cap))ret(YQ _ _ _ _ Test(M:mapped y))
(proj1 Place) (proj1 Cm)Base New Sm Gap ltac:(rewrite Sz;unfold Yzg;lia)Wid Tail)as(Gv&Bv&Capv&Height).
pose proof(eq_trans Last End)as Mt;injection Mt as Mem Gl.
destruct(Ysm v t _ _ _(eq_trans Last End)Cv)as(Ct&Eq);split;[exact Ct|split;[lia|]].
exists ns;rewrite Sz in Bank,Gap;split;[exact Bank|split;[exact Gap|split;[unfold child_arena in*;rewrite Gl,Gv;exact Arena|]]].
unfold Yj in*;rewrite Mem;auto.
Qed.
Theorem YbUZ {F} (s t:state 64 F)ev rec tail sp cap fp top ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
destruct(YbUY s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E)as(Ct&Bound&_);auto.
Qed.
End QpL.
Module QkM.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QJw.
Theorem YbUa {F} (s t:state 64 F)ev sp capacity r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word capacity ->1024<=w2n capacity ->w2n capacity<=w2n sp ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->
(r=Some(Exception(strlit "EvmErr")(ValWord(n2w 3))) \/r=Some Error) /\Yy t=Yy s.
Proof.
intros M Frame Ev Sp Cap Limit Full E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp r(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u capacity r(YeI x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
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
End QkM.
Module QaAS.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QpL QkM.
Theorem YbUb {F} (s t:state 64 F)ev rec tail base sp cap fp top ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->YbU0 ev rec tail base(w2n cap) ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width E.
destruct(N.lt_ge_cases(w2n sp) (w2n cap))as[Room|Full].
- exact(YbUO s t ev rec tail base cap sp _ M Ch Place Bank Base Sp Cap Room(proj2 Range)Width E).
- destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Limit].
+exact(YbUZ s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below ltac:(lia)ltac:(lia)Width E).
+destruct(YbUa s t ev sp cap _ M(proj1 Place) (proj1 Ch)Sp Cap Limit Full E)as([H|H] &_);discriminate H.
Qed.
End QaAS.
Module QaAT.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QY0 QlJ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Avoid.
Variable tag:mlstring.
Variable calls:funname->bool.
Fixpoint avoids_exception(p:prog 64):bool:=match p with|Seq x y|If _ x y=>avoids_exception x&&avoids_exception y|Dec _ _ _ q=>avoids_exception q|DecCall _ _ f _ q=>calls f&&avoids_exception q|Call(Some(None,None))f _=>calls f|Raise label _=>bool_decide(label<>tag)
|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true|_=>nonthrowing_loop_code p end.
Definition YQL {F} p:=forall(s t:state 64 F)err,code s=Yh ->evaluate(p,s)<>(Some(Exception tag err),t).
Hypothesis contracts:forall {F} f(vs:list(panSem.v 64))b ls rt,calls f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->@YQL F b.
Lemma YLE {F} p:avoids_exception p=true ->@YQL F p.
Proof.
induction p;cbn[avoids_exception];intros Q st t err C E;try solve[exact(YbNb(_,st)Q tag err t E)].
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
End QaAT.
Module QaAU.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QY0 QlJ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaAT QPz Qiy.
Lemma YbUc {F}:@YQL(strlit "EvmErr")F(Yi guestFn_trap_with).
Proof.
apply(YLE _(fun _=>false));[intros F0 f vs b ls rt H L;discriminate H|vm_compute;reflexivity].
Qed.
Lemma YbUd {F}:@YQL(strlit "EvmErr")F(Yi guestFn_scratch_alloc).
Proof.
apply(YLE _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L;rewrite YNe in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbUc|discriminate L].
- vm_compute;reflexivity.
Qed.
Theorem YbUe {F}:@YQL(strlit "EvmErr")F YbUQ.
Proof.
apply(YLE _(fun f=>(bool_decide(f=strlit "scratch_alloc") ||bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+rewrite YzS in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbUd|discriminate L].
+rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t err _;exact(YbNc s t _ err).
- vm_compute;reflexivity.
Qed.
End QaAU.
Module Qgk.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QpL QaAU QY0 QkM.
Lemma YbUf {F} (s:state 64 F)sp cap:Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->w2n sp<w2n cap ->evaluate(YbUU,s)=(None,s).
Proof.
intros S C Room;rewrite evaluate_eqn;cbn[YbUU Yi guestFn_stack_push body evaluate_body eval];rewrite S,C;cbn[ValWord word_cmp];rewrite word_lo_w2n;apply N.ltb_lt in Room;rewrite Room;cbn[negb].
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Theorem YPr {F} (s t:state 64 F)ev sp cap err:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->w2n sp<=w2n cap ->w2n cap<=1024 ->evaluate(Yi guestFn_stack_push,s)=(Some(Exception(strlit "EvmErr")err),t) ->w2n sp=1024/\ err=ValWord(n2w 3) /\ Yy t=Yy s.
Proof.
intros M Frame Ev Sp Cap Height Limit E.
destruct(N.eq_dec(w2n sp)1024)as[Full|Below].
{ destruct(YbUa s t ev sp cap _ M Frame Ev Sp Cap ltac:(lia)ltac:(lia)E)as([H|H] &Mem);[injection H as ->;auto|discriminate H]. }
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycg _ _ _ M Frame);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUN _ _ _ s t sp _(YeI s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUN _ _ _ x u cap _(YeI x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp/\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YbUU YbUV,y)=(Some(Exception(strlit "EvmErr")err),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YbUU,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|At].
- rewrite(YbUf y sp cap(proj1 K) (proj2 K)Room)in Test;discriminate Test.
- exfalso;exact(YbUe y v err(proj1 M) (YbUW y v sp cap _(proj1 K) (proj2 K)ltac:(lia)ltac:(lia)Test)). }
assert(Sm:Ya mid(strlit "sp")sp).
{ unfold Ya;rewrite(Ybi(strlit "sp")YbUU eq_refl y mid None Test I);apply K. }
exfalso;exact(YbNb(YbU9,mid)eq_refl _ err v(YbUX mid v sp _ Sm ltac:(lia)Body)).
Qed.
End Qgk.
Module QaAV.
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
Import QNs Qlk Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QaAK Qa9S Qbl Qx3 Qa57 QtQ Qgd QcY QaAQ QWG Qah QcD Qd5.
Lemma YbUg {F} k sh f es q b ls rt(s t:state 64 F)vs tag err:extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->evaluate(DecCall k sh f es q,s)=(Some(Exception tag err),t) ->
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
Lemma YbUh {F} f w b ls rt q(s t:state 64 F)tag err:lookup_code(code s)f[ValWord w]=Some(b,(ls,rt)) ->evaluate(YaTC f w q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\Yy t=Yy u) \/
(exists v u,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_locals(locals s)u)=(Some(Exception tag err),t)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[YaTC evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP eval option.OPTION_BIND]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|right;exists v,u;auto].
- injection E as -> -> <-;left;exists u;auto.
Qed.
End QaAV.
Module QjV.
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
Import QNs Qlk Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QaAK Qa9S Qbl Qx3 Qa57 QtQ Qgd QcY QaAQ QWG Qah QcD Qd5.
Lemma YO4 {F} (s t:state 64 F)tag err:code s=Yh ->evaluate(Yi guestFn_stack_pop,s)=(Some(Exception tag err),t) ->Yy t=Yy s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[Yi guestFn_stack_pop body evaluate_body]in E.
destruct(eval s _)as[v|]in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st)in E;destruct(evaluate(p,entry))as[o u]eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry))as[[res|]v1]eqn:Guard in Run;
[injection Run as -> <-;exact(Yf7 _ Yhb guard eq_refl entry v1 _ C Guard)|]end.
exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run.
cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>destruct(evaluate(Store a e,st))as[[res|]v2]eqn:Put in Run;
[injection Run as -> <-;exact(YbNC a e st _ _ _ Put)|]end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(_<=?_)in Run|];discriminate Run.
Qed.
Lemma YbUi {F} (s t:state 64 F)ev rec tail ret:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->evaluate(Yi guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->Ygh t ev rec=Ygh s ev rec.
Proof.
intros M Ch Place Run;destruct(Yj s ev 16)as[sp]eqn:R.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycg _ _ _ M(proj1 Place));vm_compute;congruence).
destruct(YEH s t ev sp ret(proj1 Ch) (YeI _ ev 16 sp(proj1 Ch)D R)Run)as(_&_&Keep).
destruct(Yayc _ _ _ Place)as(Room&Head&_).
unfold Ygh,Ybj,Yj.
rewrite(Keep(rec+n2w 32)%w(YSY ev _ 16(Head 32 ltac:(cbv[YaxV List.In];tauto))Room ltac:(lia))).
rewrite(Keep(ev+n2w 104)%w);[reflexivity|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia].
Qed.
End QjV.
Module QaAW.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG QaAK Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QaAQ QaAV QjV.
Definition YbUj {F} (s t:state 64 F)ev rec tail:=YaM t ev rec tail/\Ygt t((ev,rec)::tail)+Ygh s ev rec<=Ygt s((ev,rec)::tail)+Ygh t ev rec.
Lemma YbUk {F} (s t:state 64 F)ev rec tail:Yy t=Yy s ->YaM s ev rec tail ->YbUj s t ev rec tail.
Proof.
intros Eq Ch;destruct(Ysm _ _ _ _ _ Eq Ch)as(Ct&W).
pose proof(f_equal fst Eq)as Mem;change(memory t=memory s)in Mem.
assert(Bit:Ygh t ev rec=Ygh s ev rec)by(unfold Ygh,Ybj,Yj;rewrite Mem;reflexivity).
split;[exact Ct|lia].
Qed.
Lemma YbUl {F} p w:paid_body p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail tag err,mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->evaluate(p,s)=(Some(Exception tag err),t) ->YbUj s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail tag err M Ch Place Run;try discriminate Q.
- change(YbU7(Seq p1 p2)=Some w)in Q;unfold YbU7 in Q.
destruct(YaTD(Seq p1 p2))as[[[amount q]Shape]|]eqn:S in Q;[|discriminate Q].
destruct(cap_check YbU4[]YbU2 q)eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;assert(L:=YaTE w);rewrite<-(proj1 M)in L.
destruct(YbUh _ _ _ _ _ _ start fin tag err L Run)as[(u&Failed&End)|(v&u&Pay&Rest)].
+lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(YbND st u tag err(proj1 M)Failed)as Same end.
exact(YbUk start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pay with evaluate(_,?st)=_=>destruct(Ysm start st _ _ _ eq_refl Ch)as(Cs&W);destruct(YbNB st u ev rec tail w v M Cs Place eq_refl Pay)as(Cu&Debit)end.
set(cap:=Ygt u((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(YbSq ev rec tail cap YbU4 YbU2 Place YbU3(YbU5 _ _ _ _ Place)_[]Check st fin _(YQ _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (YbSk _ _ _ _ u st eq_refl(conj Cu(N.le_refl cap)))Rest)as(Cf&End)end.
unfold cap in End;assert(B:Ygh start ev rec<=1)by(unfold Ygh;destruct(_&&_)%bool;lia).
split;[exact Cf|lia].
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then paid_body p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yi guestFn_stack_pop,(FEMPTY,YbTv))).
{ unfold lookup_code;rewrite(proj1 M),YFi;match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YbUg _ _ _[]_ _ _ _ start fin[]tag err eq_refl L Run)as[(u&Bad&End)|(v&u&z&Pop&Body&End)].
+lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YO4 st u tag err(proj1 M)Bad)as Same end.
exact(YbUk start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pop with evaluate(_,?st)=_=>destruct(Ysm start st _ _ _ eq_refl Ch)as(Cs&W);destruct(YbU6 st u ev rec tail v M Cs Place Pop)as(Cu&EqW);pose proof(YbUi st u ev rec tail v M Cs Place Pop)as Bit;change(Ygh st ev rec)with(Ygh start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ysm u st _ _ _ eq_refl Cu)as(Ce&Enter);destruct(IHp Q Pos st z ev rec tail tag err(YQ _ _ _ _ Pop M)Ce Place Body)as(Cz&Paid);change(Ygh st ev rec)with(Ygh u ev rec)in Paid end.
destruct(YbUk z fin ev rec tail End Cz)as(Cf&Final).
split;[exact Cf|lia].
Qed.
End QaAW.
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
Import QT QN QU Qaw QaY QnO Q0L QOV QQ Qdd Qah QcD QdP Qql Qak Qap QaL QiY QFf.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QZ QTt QaG QY QiO QbB QdU QbD.
Section KeptOffset.
Variable i:N.
Definition release_slot(e a:word 64):=w2n e+280<=dimword 64/\ i<280/\ a=(e+n2w i)%w.
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros(Room&Small& ->);rewrite Yq by lia;lia. Qed.
Definition tail_keeps_marks {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280/\w2n off<>i) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(YtR _ _ _ _ Store)as(v&V).
destruct(YawW _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbK _ _ _ _ _ _(Ybe s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybl _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YQ _ _ _ _ Store M)ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybh;rewrite G;exact Empty)ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;destruct Sep as(Room&Small& ->);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;subst off;destruct Off as[_ Diff];apply Diff;rewrite w2n_n2w;apply N.mod_small;lia.
Qed.
Lemma returned_mark_field_tail {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:k<>strlit "e" ->@YawR F f args ->@tail_keeps_marks F(k::keys)p ->mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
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
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@tail_keeps_marks F(k::keys)p ->@tail_keeps_marks F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ymq c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition YbUm:=i=8 \/i=16 \/i=232 \/i=128.
Theorem YbUn {F}:YbUm ->@tail_keeps_marks F[strlit "msg"]after_bitmap.
Proof.
unfold YbUm;intro Protected.
apply(bind_mark_field_tail _(strlit "logs")_ _ _ ltac:(discriminate) (@YawT F)).
do 3(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "del")_ _ _ ltac:(discriminate) (@YawU F)).
do 3(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto|].
apply(assign_mark_field_tail _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
do 4(apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as[->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YLk in Run;subst;reflexivity.
Qed.
End KeptOffset.
End QaAX.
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qa5r Qa63 QaAX.
Theorem YbUo {F} (s t:state 64 F)e msg sm fm ret:code s=Yh ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "mem_mark")fm ->Yj s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->evaluate(YavS,s)=(Some(panSem.Return ret),t) ->exists u last,Yj u e 208=panSem.Word sm/\Yj u e 224=panSem.Word fm/\
(forall i,YbUm i ->Yj u e i=Yj s e i) /\(mapped s ->mapped u) /\Ya u(strlit "e")e/\Ya u(strlit "msg")msg/\YavU s u/\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=YcQ s last(strlit "mem") /\evaluate(Y0V,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&A&L&Call&Body&Finish).
injection A as<-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YavQ in Call;[|exact C];destruct Call as(p&q& -> &Prev&M&Gl&sp&High&Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "mem")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0&Sr0&Mk&Mp).
destruct(YcO _ _ _ _ _ _ Body)as(v&Put&T1).
destruct(Ybl _ _ _ _ Put)as[Lv Gv].
destruct(YbK entry v _(local_arg "mem_mark")_ fm(Ybe _ _ _(n2w 224)De0)Mk Put)as(_&W224&Ov).
assert(Dev:Ya v(strlit "e")e/\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev&Pv).
destruct(YavT 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w&Lw&Gw&Ow&T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YavT 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y&Ly&Gy&Oy&T3).
assert(Keys:Ya y(strlit "e")e/\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
change(evaluate(YavE,y)=(Some(panSem.Return ret),last))in T3;rewrite YavG in T3.
destruct(YavD YavF Y0V y last e msg ret DeY SrY T3)as(u&Lu&Gu&Mu&Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i)by(intros;apply Yq;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)by(intros a b Ha Hb N Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:Yj y e 208=panSem.Word sm).
{ unfold Yj in*;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:Yj y e 224=panSem.Word fm).
{ unfold Yj;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/YbUm j ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;unfold YbUm in J;rewrite Mu;apply Yayf;intros d i In.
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
- intros i In;unfold Yj;rewrite K by auto;unfold YbUm in In;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m(e+n2w i)%w)M).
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
Import QT QN QU Qaw QaY QnO Q0L QOV QQ Qdd Qah QcD QdP Qql Qak Qap QaL QiY QFf.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QTt.
Definition YbUp {F} p:=forall(s t:state 64 F)fp ceiling ret,mapped s ->scratch_below s fp ceiling ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp ceiling.
Lemma YbUq {F} a v p:@YbUp F p ->@YbUp F(Seq(Store a v)p).
Proof.
intros Safe s t fp ceiling ret M A Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Tail).
destruct(Ybl _ _ _ _ Put)as[_ G];apply(Safe u t fp ceiling ret(YQ _ _ _ _ Put M));[unfold scratch_below;rewrite G;exact A|exact Tail].
Qed.
Lemma YbUr {F} key shape f args p:@Yaw6 F f args ->@YbUp F p ->
@YbUp F(DecCall key shape f args p).
Proof.
intros Call Safe s t fp ceiling ret M A Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
destruct(Call s u vs pc ls sh fp ceiling ceiling v M A(N.le_refl _)V L B)as[Au _].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Safe st last fp ceiling ret(YQ _ _ _ _ B M)Au Tail)end.
Qed.
Lemma YbUs {F} k args tail: @YbUp F tail ->
@YbUp F(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Safe s t fp e ret M A Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(Ymq p eq_refl _ _ _ Call). }
assert(Eq:Yy u=Yy s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as<-.
rewrite(proj1 M)in L;exact(YaEw _ _(@Yhb F)_ YawA _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yh)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
exact(Safe u t fp e ret(YQ _ _ _ _ Call M)Au Run).
Qed.
Theorem YbUt {F}:@YbUp F after_bitmap.
Proof.
apply(YbUr _ _ _ _ _(@Yaw8 F));do 3 apply YbUq.
apply(YbUr _ _ _ _ _(@Yaw9 F));do 3 apply YbUq.
apply(YbUr _ _ _ _ _(@YawB F _));apply YbUq;apply YbUs;do 4 apply YbUq.
intros s t fp ceiling ret M A R;apply YLk in R;subst;exact A.
Qed.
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
Import Parameters.
Import QT QN QU QQ Qa3R Qa3S Qa5q Qa5s QcJ Qa5t Qdr Qaw QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YbUu {F}(s t:state 64 F)len pc r:mapped s ->Ya s(strlit "pc")pc ->Ya s(strlit "n")len ->evaluate(YagU,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->r=None/\w2n len<=w2n pc+33*Yagk s.
Proof.
remember(Yagk s)as rank eqn:R;revert s pc R.
induction rank as[k IH]using(well_founded_induction N.lt_wf_0);intros s pc R M P N Run Flow.
change(evaluate(While Yago YQ2,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Yago)as[[[flag]| | ]|]eqn:G;try solve[injection Run as<- <-;destruct Flow as[H|[v H]];discriminate H].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ apply bool_decide_spec in Z;subst flag;injection Run as<- <-;split;[reflexivity|].
cbn[Yago eval]in G;rewrite P,N in G;change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0);[injection Run as<- <-;destruct Flow as[H|[v H]];discriminate H|].
destruct(evaluate(YQ2,dec_clock s))as[[exit|]u]eqn:E.
{ pose proof(Yiq YQ2 eq_refl _ _ _ E)as F0.
destruct exit;try contradiction;injection Run as<- <-;destruct Flow as[H|[returned H]];discriminate H. }
pose proof(Yagl(dec_clock s)u M E)as Drop.
change(Yagk u<Yagk s)in Drop.
destruct(YavK(dec_clock s)u pc P E)as(d&Width&Next).
pose proof(Yo2(strlit "n")YQ2 0 eq_refl(dec_clock s)len N)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
destruct(IH(Yagk u)ltac:(lia)u(pc+d)%w eq_refl(YQ _ _ _ _ E M)Next Same Run Flow)as(Done&Bound).
split;[exact Done|];unfold word_add in Bound;rewrite w2n_n2w in Bound.
pose proof(N.mod_le(w2n pc+w2n d)(dimword 64)ltac:(discriminate));lia.
Qed.
Theorem YbUv {F}(s t:state 64 F)len ret:mapped s ->Ya s(strlit "n")len ->evaluate(Yi guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M N Run;rewrite Yavb in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&rv&u&last&_&_&Alloc&Body& ->).
pose proof(YQ _ _ _ _ Alloc M)as Mu.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Ne:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yqx _ _ _ entry last _ Body)as(args&b&lc&rt&value&z&_&_&Clear&Scan).
pose proof(YQ _ _ _ _ Clear(Mu:mapped(set_locals lc(dec_clock entry))))as Mz.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init&end_& [= <-] &Loop& ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(P:Ya start(strlit "pc")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Len:Ya start(strlit "n")len)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
change(evaluate(Seq YagU YavZ,start)=(Some(panSem.Return ret),end_))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(YagU,start))as[r mid]eqn:E.
assert(Flow:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Loop as ->_;right;eauto|auto]. }
destruct(YbUu start mid len(n2w 0)r Mz P Len E Flow)as(_&Bound).
assert(K:Yagk start<=heapEnd)by(unfold Yagk;destruct(eval start Yagj)as[[[w]| | ]|];lia).
change(w2n(n2w 0:word 64))with 0 in Bound;change heapEnd with 33806089704 in K;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import QbB QJ.
Lemma YbUw {F}(s t:state 64 F)xs b ls sh v:mapped s ->QJ.entry_call s(strlit "compute_jumpdests")xs b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists len,b=Yi guestFn_compute_jumpdests/\ Ya(set_locals ls(dec_clock s))(strlit "n")len/\ w2n len+63<dimword 64.
Proof.
intros M(vs&_&Look&_)Run;unfold lookup_code in Look;rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yh(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
rewrite Fn in Look;destruct(_&&_)%bool eqn:Ok;[|discriminate Look].
apply andb_true_iff in Ok as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|k a ks vs' A Tail];subst;inversion Tail as[|k' n ks' rest Sh End_];subst;inversion End_;subst.
destruct(Yfh n(eq_sym Sh))as[len ->];injection Look as<- <- <-.
assert(N:Ya(set_locals(FUPDATE_LIST FEMPTY[(strlit "code",a);(strlit "n",ValWord len)]) (dec_clock s))(strlit "n")len)by reflexivity.
exists len;split;[reflexivity|split;[exact N|eapply YbUv;[|exact N|exact Run];exact M]].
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
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 Qa5t Qa5q Qa5s.
Definition after_bitmap:=match Y0V with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ Qa64 QbD QTt QaAX QaAZ QaAa.
Theorem YbUx {F} (s t:state 64 F)e msg fp sp ret:mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->evaluate(Y0V,s)=(Some(panSem.Return ret),t) ->scratch_below t fp sp/\ forall i,YbUm i ->Yj t e i=Yj s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room E;pose proof(proj1 Map)as C.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybe s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;destruct(memory s(msg+n2w 120)%w)as[len]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yi guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
pose proof(YbUv entry z len rv Map eq_refl Call)as Fit.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbK next u _(local_arg "jd")_ bm(Ybe next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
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
exact(YbUt u last fp sp ret MapU Ceiling End). }
intros i I;assert(Small:i<280/\ i<>80)by(unfold YbUm in I;lia).
assert(Slot:QaAX.release_slot i e(e+n2w i)%w)by(repeat split;try lia).
unfold Yj;change(memory last(e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(YbUn i I u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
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
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa63 Qa65 QbD Qa66 Qa5n Qa5m QaAY QaAb QaAX.
Lemma fresh_frame_zero_words {F} (s z:state 64 F)base pc ls sh value:code s=Yh ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->aligned 3 base ->w2n base+280<=dimword 64 ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YauV z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,YWO in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
refine(Yaug 280 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room E).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YbUy {F} (s t:state 64 F)e msg sm fm ret:mapped s ->Ybh s ->child_arena s e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->Ya s(strlit "stack_mark")sm ->Ya s(strlit "mem_mark")fm ->aligned 3 e ->w2n e+280<=dimword 64 ->evaluate(YaMb,s)=(Some(panSem.Return ret),t) ->exists base,w2n base+1024<=w2n e/\child_arena t base/\Yj t e 8=panSem.Word base/\Yj t e 16=panSem.Word(n2w 0) /\Yj t e 232=panSem.Word(n2w 32) /\Yj t e 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map)as C.
destruct(Yqx _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&A&L&Clear&Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as<-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct(Y48 s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz&Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc2&ls2&sh2&ptr&v&endstate&A2&L2&Alloc&Stores& ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as<-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YzS in L2.
destruct(_&&_)%bool in L2;[injection L2 as<- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(YyZ(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi&low&Hi&Low&Avail&Cap& -> &Mem&Gl).
set(stack:=Yqi(n2w 1024)hi)in*.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\
Ya entry(strlit "mem_mark")fm/\ Ya entry(strlit "stack_mark")sm/\ Ya entry(strlit "stk")stack)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0&Sr0&Fm0&Sm0&Stk).
destruct(YcO _ _ _ _ _ _ Stores)as(x&Put&T1).
destruct(Ybl _ _ _ _ Put)as[Lx Gx].
destruct(YbK entry x _(local_arg "stack_mark")_ sm(Ybe _ _ _(n2w 208)De0)Sm0 Put)as(_&W208&Ox).
assert(Kx:Ya x(strlit "e")e/\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YcO _ _ _ _ _ _ T1)as(y&Put8&T2).
destruct(Ybl _ _ _ _ Put8)as(Ly&Gy).
destruct(YbK x y _(local_arg "stk")_ stack(Ybe _ _ _(n2w 8)Ex)Sx Put8)as(_&W8&Oy).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YcO _ _ _ _ _ _ T2)as(w&Put232&Tail).
destruct(Ybl _ _ _ _ Put232)as(Lw&Gw).
destruct(YbK y w _(panLang.Const(n2w 32))_(n2w 32) (Ybe _ _ _(n2w 232)Ey)eq_refl Put232)as(_&W232&Ow).
assert(Keys:Ya w(strlit "e")e/\ Ya w(strlit "msg")msg/\ Ya w(strlit "mem_mark")fm)by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew&Sw&Fw).
assert(Cell:Yj w e 208=panSem.Word sm).
{ unfold Yj;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Cw:code w=Yh).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Mw:mapped w)by(exact(YawL _ _ _ _ Tail(YQ _ _ _ _ E Map))).
destruct(YbUo _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)as(u&last&R208&R224&Keep&MapU&Eu&Mu& (q&sp&Gu&Spw&Order) &Out& -> &End).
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
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:Yj w e 128=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(YbUx _ _ _ _ _ _ _(MapU Mw)EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End)as[FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(Yj last e 8=panSem.Word stack/\Yj last e 16=panSem.Word(n2w 0) /\Yj last e 232=panSem.Word(n2w 32) /\Yj last e 128=panSem.Word(n2w 0)).
rewrite !K,!Keep by(unfold YbUm;auto).
repeat split;[unfold Yj;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
End QaAc.
Module QW2.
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
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa67 QbD QaAc QbY.
Lemma YbUz {F}(s t:state 64 F)name key pc ls sh ret:FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->lookup_code(code s)name[]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\code t=code s/\FLOOKUP(globals s)key=Some ret.
Proof.
intros Fn Lookup Run;unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval set_locals globals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)key)as[v|]eqn:Value in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate Run].
Qed.
Theorem YbV0 {F} (s t:state 64 F)msg ret:mapped s ->Ybh s ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child/\w2n child+280<=dimword 64/\w2n fp<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child/\child_arena t base/\Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg E;pose proof(proj1 Map)as C.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&m&u&last&Args&Look&M&Tail& ->).
injection Args as<-;destruct(YbUz _ _ _ _ _ _ _ _ SM Look M)as(Gu&Cu&Smark).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs&pc' &ls' &sh' &m' &v&last' &Args&Look' &M' &Tail' & ->).
injection Args as<-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(YbUz mid _ _ _ _ _ _ _ FM Look' M')as(Gv&Cv&Fmark).
destruct(Ybb _ _ _ _ _ _ _ _ Tail')as(vs&pc'' &ls'' &sh'' &ptr&z&last'' &Args&Look'' &Alloc&Rest& ->).
injection Args as<-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YzS in Look''.
destruct(_&&_)%bool in Look'';[injection Look'' as<- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(YyZ(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(sp&fp&S0&F0&Above&Room& -> &Mz&Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as<-;injection Smark as<-.
set(e:=Yqi(n2w 280)sp)in*;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e/\ Ya entry(strlit "msg")msg/\ Ya entry(strlit "stack_mark")sp/\ Ya entry(strlit "mem_mark")fp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De&Sr&Stack&Mark).
assert(Al:aligned 3 e=true)by(unfold e,Yqi;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
assert(Ret:ret=ValWord e)by(eapply(YYH _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption||lia. }
assert(Ma:mapped entry)by(exact(YawL _ _ _ _ Rest(YQ _ _ _ _ E Map))).
assert(Em:Ybh entry).
{ destruct Empty as[w W];exists w;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;exact W. }
assert(Cells:YdT e).
{ apply YkQ.
- exact(YbPY _ _ _(proj1 constructor_required_stores)entry last'' e ret Ma De Rest).
- exact(YbPY _ _ _(proj2 constructor_required_stores)entry last'' e ret Ma De Rest). }
destruct(YbUy entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al(proj1 Cells)Rest)as(base&Limit&FinalArena&Slot&Height&Cap&Output).
pose proof(proj1 Cells)as End;exists fp,sp,e,base;repeat split;assumption||reflexivity.
Qed.
End QW2.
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
Import QcZ QYC Qk5 QQ QnO QQJ QFf Qdr Qgp Qss.
Theorem YbV1 {F} (s t:state 64 F)child parent kind msg ceiling ret:code s=Yh ->child_arena s ceiling ->Yqo s ->Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaMg,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n ceiling/\child_arena t rec) /\
(forall a,w2n ceiling<=w2n a ->memory t a=memory s a).
Proof.
intros C(fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzS in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyZ(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&OrderedRec&Room& -> &Mem&Gl).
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
split;[exists rec;split;[exact Cur|split;[lia|]]|intros a Above].
{ assert(Ce:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)(eq_trans Cu C))).
exists fp,rec;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord rec) /\ w2n fp<=w2n rec<=w2n rec).
rewrite(Yaz5(strlit "frame_mem_ptr")YaXW eq_refl entry z _ Ce Finish),(Yaz5(strlit "scratch_ptr")YaXW eq_refl entry z _ Ce Finish).
change(globals entry)with(globals w);rewrite Gw;change(globals v)with(globals u);rewrite Gl,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption||lia. }
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.
End QaAd.
Module Qx9.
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
Import QNs Qlk QFf Qv9 Qa5r QQJ QQ Qk5 Qa67 QbD QnO Qgp QYC Qa2 Qa68 QcZ QW2 QaAd.
Theorem YbV2 {F} (s t:state 64 F)parent kind msg ret:mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists fp sp child rec base,FLOOKUP(globals s)YAv=Some(ValWord fp) /\FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec/\w2n rec+104<=w2n base/\w2n base+1024<=w2n child/\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32) /\Yj t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg E.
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
destruct(YbV0 entry u msg val Map Empty eq_refl New)as(fp&sp&child&base&Fp&Sp& -> &Room&Low&Gap&Size&Arena&Base&Height&Cap&Output).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base/\child_arena z ptr) /\ (forall a,w2n base<=w2n a ->memory z a=memory u a)).
{ apply(YbV1 v z child parent kind msg base ret Cv Arena(YaXa _ _ _ _(Cont:Yqo entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as((ptr&Cur&Below&NewArena) &Keep).
exists fp,sp,child,ptr,base;split;[exact Fp|split;[exact Sp|]];repeat first[exact Result|exact Global|exact Cur|exact NewArena|exact Below|exact Size|exact Gap|split].
all:lazymatch goal with|-Yj _ ?c ?i= ?rhs=>change(memory z(c+n2w i)%w=rhs)end;rewrite Keep;try assumption;rewrite Yq by lia;lia.
Qed.
Theorem YbV3 {F} (s t:state 64 F)parent kind msg fp sp len ret:mapped s ->Ybh s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqo s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec base,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec/\w2n rec+104<=w2n base/\w2n base+1024<=w2n child/\w2n child+280<=w2n sp/\
Yj t child 8=panSem.Word base/\Yj t child 16=panSem.Word(n2w 0) /\Yj t child 232=panSem.Word(n2w 32).
Proof.
intros M Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Run.
destruct(YbV2 s t parent kind msg ret M Empty Ev Cont K Msg Run)as(f&p&child&rec&base&F0&S0&R&Current&Active&Arena&Below&Bank&End&Ptr&Height&Cap&_).
rewrite Fp in F0;injection F0 as<-;rewrite Sp in S0;injection S0 as<-;specialize(End Order).
exists child,rec,base;repeat first[assumption|split].
Qed.
End Qx9.
Module QaAe.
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
Import QpS Qdd QdH.
Lemma YbV4 ev rec tail base count:Yjo ev rec tail ->YUV tail(fun a=>w2n ev<=w2n a) ->w2n base+32*count<=w2n ev ->
(w2n base+32*count<=w2n rec \/w2n rec+104<=w2n base) ->YbU0 ev rec tail base count.
Proof.
intros Place Old Upper Gap;pose proof(proj1(Yayc _ _ _ Place))as Room;destruct Place as(_&Pos&_).
split;[lia|intros f[<-|In]].
- split.
+intros i I;cbn[fst];right;assert(i<280)by(cbn[YaxW List.In]in I;intuition lia);rewrite Yq by lia;lia.
+intros i I;cbn[snd];assert(i<=40)by(cbn[YaxV List.In]in I;intuition lia);unfold YlI;rewrite Yq by lia;lia.
- refine(Yayb _ _ _ _ Old f In);intros a A;right;lia.
Qed.
End QaAe.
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
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW.
Lemma YbV5(vs:list(panSem.v 64))b ls rt:lookup_code Yh(strlit "stack_push")vs=Some(b,(ls,rt)) ->b=Yi guestFn_stack_push/\ forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
assert(D:FLOOKUP Yh(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:A;[|intros L;discriminate L].
apply Bool.andb_true_iff in A as[_ A];apply bool_decide_spec in A.
inversion A as[|x val xs vals Shape Rest];subst;inversion Rest;subst.
intros[= <- <- <-];split;[reflexivity|];intros z Z.
change(Some val=Some z)in Z;injection Z as<-.
change(Comb[One;One;One;One]=shape_of val)in Shape.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs). { induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]. }
rewrite Len;rewrite length_flatten_eq_size_of_shape,<-Shape;[reflexivity|rewrite<-Shape;reflexivity].
Qed.
Theorem YbV6 {F} (s t:state 64 F)ev rec tail base sp cap fp top es r:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->YbU0 ev rec tail base(w2n cap) ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->match r with|None=>YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->w2n sp=1024/\err=ValWord(n2w 3) /\Yy t=Yy s|_=>True end.
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;exact I].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(YbV5 _ _ _ _ L)as[->Width].
destruct(clock s=?0);[injection E as<- <-;exact I|];rewrite fix_clock_evaluate in E.
set(x:=set_locals ls(dec_clock s))in E.
destruct(Ysm s x ev rec tail eq_refl Ch)as(Cx&Wx).
destruct(evaluate(_,x))as[[res|]u]eqn:R;[destruct res|];try solve[injection E as<- <-;exact I].
- destruct(negb _)in E;[injection E as<- <-;exact I|injection E as<- <-].
destruct(YbUb x u ev rec tail base sp cap fp top _ M Cx Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width R)as[Cu Le].
destruct(Ysm u(set_locals(locals s)u)_ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia].
- injection E as<- <-;intros ->;exact(YPr x u ev sp cap _ M(proj1 Place) (proj1 Ch)Sp Cap Height(proj2 Range)R).
Qed.
End QaAf.
Module QB6.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qx9 QaAe QaAf Qk5.
Import Parameters.
Definition YSz {F} (s:state 64 F)ev rec tail:=exists base sp cap,YbU0 ev rec tail base(w2n cap) /\Yj s ev 8=panSem.Word base/\Yj s ev 16=panSem.Word sp/\Yj s ev 232=panSem.Word cap/\w2n sp<=w2n cap/\0<w2n cap<=1024/\child_arena s rec.
Corollary YbV7 {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaM s ev rec tail ->Yjo ev rec tail ->YSz s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->match r with|None=>YaM t ev rec tail/\Ygt t((ev,rec)::tail)<=Ygt s((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->Yy t=Yy s|_=>True end.
Proof.
intros M C P(base&sp&cap&Bank&Base&Sp&Cap&Height&Range&fp&top&Lo&Hi&Ord&Below)Run.
pose proof(YbV6 s t ev rec tail base sp cap fp top es r M C P Bank Base Sp Cap Hi Lo Ord Below Height Range Run)as Bound.
destruct r as[[]|];try exact I;try exact Bound;intros T;exact(proj2(proj2(Bound T))).
Qed.
End QB6.
Module QBX.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW QB6 Qk5 Qih.
Lemma YbV8 {F} (s t:state 64 F)ev rec tail:globals t=globals s ->(forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->YSz s ev rec tail ->YSz t ev rec tail.
Proof.
intros G Cells(base&sp&cap&Region&B&S&C&Height&Range&Arena).
exists base,sp,cap;rewrite !Cells by(cbn;auto);split;[exact Region|];unfold child_arena in*;rewrite G;auto 8.
Qed.
Lemma YbV9 {F} (s t:state 64 F)ev rec tail:Yy t=Yy s ->YSz s ev rec tail ->YSz t ev rec tail.
Proof.
intros Eq;injection Eq as Mem Gl;apply YbV8;[exact Gl|intros;unfold Yj;rewrite Mem;reflexivity].
Qed.
Theorem YbVA {F} (s t:state 64 F)ev rec tail v:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YSz s ev rec tail ->evaluate(Yi guestFn_charge_gas,s)=(Some(panSem.Return v),t) ->YSz t ev rec tail.
Proof.
intros Ev Layout R;destruct(YID s t ev v Ev R)as(G&W).
apply(YbV8 s t ev rec tail G);[|exact Layout].
intros i[<-|[<-|[<-|[]]]];unfold Yj;apply W;intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QBX.
Module QIA.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qk5 Qih QBX QB6.
Definition YPM:prog 64:=match Yi guestFn_op_push with Seq _ q=>q|_=>panLang.Skip end.
Definition YbVB(n:word 64):word 64:=if bool_decide(n=n2w 0)then n2w 2 else n2w 3.
Theorem YbVC {F} (s:state 64 F)n:Ya s(strlit "nbytes")n ->evaluate(Yi guestFn_op_push,s)=evaluate(YaTC(strlit "charge_gas")(YbVB n)YPM,s).
Proof.
intros N;unfold YaTC;rewrite(evaluate_eqn(Yi guestFn_op_push)),(evaluate_eqn(Seq _ _));cbn[Yi guestFn_op_push body evaluate_body YPM].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite N;cbn[ValWord word_cmp];unfold YbVB.
destruct(bool_decide(n=n2w 0));reflexivity.
Qed.
End QIA.
Module QaAg.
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
Import Qpm QaAD Qdr QdI Qi6 QgA Qac Qbc Qnh QaO Qah QaG.
Definition YbVD:prog 64:=match Yi guestFn_buffer_read with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Definition YbVE:prog 64:=If(Cmp Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))
(Assign Local(strlit "avail")(Var Local(strlit "size")))panLang.Skip.
Lemma YbVF {F} (s t:state 64 F)size avail:Ya s(strlit "size")size ->Ya s(strlit "avail")avail ->evaluate(YbVE,s)=(None,t) ->exists n,w2n n<=w2n size/\Ya t(strlit "avail")n/\Yy t=Yy s/\
(forall k,k<>strlit "avail" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros S A E;rewrite evaluate_eqn in E;cbn[YbVE evaluate_body eval]in E;rewrite S,A in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n size)(w2n avail)).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite S in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exists size;split;[lia|split;[apply YaS|split;[reflexivity|]]];intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip)in E;injection E as<-;exists avail;repeat split;auto;lia.
Qed.
Theorem YbVG {F} (s t:state 64 F)base size len start:code s=Yh ->Ya s(strlit "out")base ->Ya s(strlit "size")size ->Ya s(strlit "avail")(n2w 0) ->Ya s(strlit "buf_len")len ->Ya s(strlit "start")start ->w2n size+32<dimword 64 ->w2n base+w2n size<=dimword 64 ->evaluate(YbVD,s)=(None,t) ->exists n,w2n n<=w2n size/\Ya t(strlit "avail")n/\Ya t(strlit "out")base/\Ya t(strlit "size")size/\globals t=globals s/\YdH s t(w2n base)(w2n size).
Proof.
intros C Out S A Len Start Fit Room E.
destruct(Yqs _ _ _ _ E)as[(w&_&_&R)| ->].
2:{exists(n2w 0);repeat first[exact A|exact Out|exact S|reflexivity|split|intros a H;reflexivity|apply N.le_0_l]. }
destruct(Ya3 _ _ _ _ R)as(x&Assign&Rest);destruct(Ya3 _ _ _ _ Rest)as(y&Clip&Copy).
destruct(YcY _ _ _ _ Assign)as(v&Sub& ->).
cbn[eval extra.OPT_MMAP]in Sub;rewrite Len,Start in Sub;injection Sub as<-.
lazymatch type of Clip with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Su:Ya u(strlit "size")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
destruct(YbVF u y size _ Su ltac:(apply YaS)Clip)as(n&Bound&Av&Same&Keys).
assert(Oy:Ya y(strlit "out")base)by(unfold Ya;rewrite Keys by discriminate;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sy:Ya y(strlit "size")size)by(unfold Ya;rewrite Keys by discriminate;exact Su).
injection Same as Mem G;assert(Cy:code y=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Clip)C)).
lazymatch type of Copy with evaluate(Call _ _[_;?src;_],y)=_=>destruct(copy_call_range y t(Var Local(strlit "out"))src(Var Local(strlit "avail"))base(w2n n)Cy Oy ltac:(rewrite n2w_w2n;exact Av)ltac:(lia)ltac:(lia)Copy)as(L&W)end.
lazymatch type of Copy with evaluate(?p,_)=_=>pose proof(globals_check_sound _ YAP p eq_refl y t _ Cy Copy)as Gt end.
exists n;split;[exact Bound|];unfold Ya;rewrite L;repeat split;try assumption.
- exact(eq_trans Gt G).
- intros a H;rewrite W by lia;exact(f_equal(fun m=>m a)Mem).
Qed.
End QaAg.
Module QqK.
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
Import Qpm QaAD Qdr QdI Qi6 QgA Qac Qbc Qnh QaO Qah QaG QaAg QcJ.
Definition buffer_end:prog 64:=match Yi guestFn_buffer_read with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YbVH {F} (s t:state 64 F)base size len start ret:code s=Yh ->Ya s(strlit "out")base ->Ya s(strlit "size")size ->Ya s(strlit "buf_len")len ->Ya s(strlit "start")start ->w2n size+32<dimword 64 ->w2n base+w2n size<dimword 64 ->evaluate(Yi guestFn_buffer_read,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdH s t(w2n base)(w2n size).
Proof.
intros C Out S Len Start Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(z&last& [= <-] &Run& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:forall k w,k<>strlit "avail" ->Ya s k w ->Ya entry k w).
{ intros k w Ne H;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact H. }
destruct(Ydv YbVD buffer_end entry last ret(fun a b v R=>Yiq YbVD eq_refl a b _ R)Run)as(u&Pref&End).
destruct(YbVG entry u base size len start C(Keys(strlit "out")_ ltac:(discriminate)Out) (Keys(strlit "size")_ ltac:(discriminate)S)ltac:(apply YaS)
(Keys(strlit "buf_len")_ ltac:(discriminate)Len)(Keys(strlit "start")_ ltac:(discriminate)Start)Fit ltac:(lia)Pref)as(n&Small&Av&Ou&Su&Gu&Prefix).
destruct(Yqx _ _ _ _ _ _ End)as(vs&b&ls&sh&rv&mid&A&L&Clear&Return).
rewrite(Ypj _ _ _ Return).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Pref)C)).
cbn[extra.OPT_MMAP eval]in A;rewrite Ou,Av,Su in A;injection A as<-.
unfold lookup_code in L;rewrite Cu,YWO in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(dst:=(base+(n+n2w 0))%w).
assert(At:w2n dst=w2n base+w2n n).
{ unfold dst;rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n n)at 1;apply Yq;lia. }
assert(Bytes:(size-n)%w=n2w(w2n size-w2n n))by(rewrite<-(n2w_w2n(size-n)%w);rewrite word_sub_w2n by(apply WORD_LS;exact Small);reflexivity).
lazymatch type of Clear with evaluate(_,?st)=_=>set(inner:=st)in Clear end.
assert(N:Ya inner(strlit "n")(n2w(w2n size-w2n n)))by(rewrite<-Bytes;reflexivity).
pose proof(YbS0 inner mid dst(w2n size-w2n n)rv eq_refl N ltac:(lia)ltac:(lia)Clear)as Z.
split;[exact(eq_trans(YbS1 inner mid _ Cu Clear)Gu)|].
intros a Outside;change(memory mid a=memory s a);rewrite Z by lia;exact(Prefix a Outside).
Qed.
End QqK.
Module QaAh.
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
Import Qpm QaAD Qdr QdI Qi6 QgA Qac Qbc Qnh QaO Qah QaG QaAg QcJ QqK.
Lemma YbVI(a b c d e:mlstring) (vs:list(panSem.v 64)):list.LIST_REL(fun p v=>snd p=shape_of v) [(a,One);(b,One);(c,One);(d,One);(e,One)]vs ->exists wa wb wc wd we,vs=[ValWord wa;ValWord wb;ValWord wc;ValWord wd;ValWord we].
Proof.
intro H;repeat match goal with|R:list.LIST_REL _(_::_)_|- _=>inversion R;subst;clear R|R:list.LIST_REL _[]_|- _=>inversion R;subst;clear R end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>change(One=shape_of v)in H;destruct v as[[?]| | ];try discriminate H end;repeat eexists.
Qed.
Lemma YbVJ {F} (s t:state 64 F)buf len start size out n dst:code s=Yh ->eval s size=Some(ValWord n) ->eval s out=Some(ValWord dst) ->w2n n+32<dimword 64 ->w2n dst+w2n n<dimword 64 ->evaluate(Call(Some(None,None))(strlit "buffer_read")[buf;len;start;size;out],s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)(w2n n).
Proof.
intros C Sz Out Fit Room E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Sz,Out in E.
destruct(eval s buf)as[v0|],(eval s len)as[v1|],(eval s start)as[v2|];cbn[option.OPTION_BIND Basics.compose]in E;try discriminate E.
assert(Fn:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool eqn:A in E;[|discriminate E];apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
destruct(YbVI _ _ _ _ _ _ Shape)as(a&b&c&d&e&Eq);injection Eq as -> -> -> <- <-.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E;lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(_,entry))as[[r|]u]eqn:Call;[destruct r|];try discriminate E;destruct(negb _)in E;[discriminate E|injection E as<-].
split;[reflexivity|exact(YbVH entry u dst n b c v C eq_refl eq_refl eq_refl eq_refl Fit Room Call)].
Qed.
End QaAh.
Module QI2.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 Qbb QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qih QBX QB6 QIA QdA Qad Qk5.
Definition Y3l:prog 64:=match YPM with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Lemma YbVK {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")n ->evaluate(YPM,s)=(Some(panSem.Return ret),t) ->exists(x last:state 64 F),mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\
w2n hp+32<=w2n Yz/\evaluate(Y3l,x)=(Some(panSem.Return ret),last) /\Yy t=Yy last.
Proof.
intros M Hp Hcap N E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YOL).
pose proof(YawN s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMd _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdU entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YQ _ _ _ _ Alloc(YQ _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
End QI2.
Module QlM.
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
Import QNs Qlk Qah Qgp QQ QnO QbD Qgw QV1 QdG Qde Qac Qui QbV Qa8 QaAG QW1 QUR Qe5 Qa2j QaAM QaAL Q8Q QaAN Qjo QEh QeU QWG Qa9S Qbl Qx3 Qa57 QtQ QcD Qgd QcY QdH QaAQ QIT QgA QdI Qi6 QpS Qa0 QaG QaAK QaAR Qiy QaC QRn QJw QPz QcJ QaAS Qgk QaAW Qih QBX QB6 QIA QdA Qad Qk5 QaAh QI2 Qbe Qbb.
Definition YQZ:prog 64:=match Y3l with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma YbVL {F} (s t:state 64 F)mark:code s=Yh ->Ya s(strlit "mark")mark ->evaluate(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")],s)=(None,t) ->locals t=locals s/\memory t=memory s/\globals t=globals s|+ (strlit "heap_ptr",ValWord mark).
Proof.
intros C Mk Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP eval]in Run;rewrite Mk in Run;cbn[option.OPTION_BIND]in Run.
unfold lookup_code in Run;rewrite C,YafJ in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate,(evaluate_eqn(Yi guestFn_heap_release))in Run.
cbn[Yi guestFn_heap_release body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body eval]in Run.
lazymatch type of Run with context[FLOOKUP ?ls(strlit "m")]=>change(FLOOKUP ls(strlit "m"))with(Some(ValWord mark))in Run end.
cbn iota in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run];rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[|discriminate Run];destruct(negb _)in Run;[discriminate Run|injection Run as<-;auto].
Qed.
Lemma YbVM {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y3l,s)=(Some(panSem.Return ret),t) ->exists(x z:state 64 F),mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\YdH s x(w2n dst)(w2n n) /\
evaluate(YQZ,x)=(Some(panSem.Return ret),z) /\Yy t=Yy z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y3l with Seq ?p ?q=>destruct(Ydv p q s t ret(fun a b w R=>Ymq p eq_refl a b w R)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVJ s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbV 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydv p q entry z ret(fun a b w R=>Ymq p eq_refl a b w R)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVL entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(YQ _ _ _ _ Release(YQ _ _ _ _ Decode(YQ _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QlM.
Module QEi.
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
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH.
Definition YbVN:=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(loc "r")).
Definition YbVO(p:prog 64):=match p with Seq(Call _ f _) (panLang.Return _)=>bool_decide(f=strlit "heap_release")|_=>false end.
Definition YbVP:=Yi guestFn_ws_account_leaf.
Definition YbVQ:=match YbVP with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example leaf_heap_mark_path:prefix_target YbVO[strlit "mark"]YbVQ=Some YbVN.
Proof. reflexivity. Qed.
Local Opaque Yh guestAst evaluate YbVQ.
Definition YbVR(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]tail.
Definition YbVS(e:exp 64):=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return e).
Lemma YbVT {F}(x v:state 64 F)e ret:evaluate(panLang.Return e,x)=(Some(panSem.Return ret),v) ->v=empty_locals x.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval x e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma YbVU {F} tail result_expr(s t:state 64 F)hp ret:prefix_target YbVO[strlit "mark"]tail=Some(YbVS result_expr) ->code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(YbVR tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros Capture C Hp E;unfold YbVR in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&p&ls&rt&mark&z&last&_&L&B&Run& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL L)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))hp mark Hp B)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(M:Ya en(strlit "mark")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgK _ _ _ _ Capture _ _ _ _ _(reached_root _ en)Run)as(u&v&Path&Site&Slots&End).
assert(Mu:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(YrC _ _ _ _ _ Path _ _ End)as(last' &R&Data);rewrite Run in R;injection R as<-.
destruct(YaD(Call(Some(None,None))(strlit "heap_release")[loc "mark"]) (panLang.Return result_expr)u v ret eq_refl End)as(x&Release&Exit).
destruct(YbVL u x hp(YP tail en C _ _ Site)Mu Release)as(_&_&G).
apply YbVT in Exit;subst v;pose proof(f_equal snd Data)as Gl;change(globals last=globals x)in Gl.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbVV {F}(s t:state 64 F)hp ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(YbVP,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof. exact(YbVU YbVQ(loc "r")s t hp ret leaf_heap_mark_path). Qed.
Definition YbVW:=match Yi guestFn_compute_contract_address with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YbVX:prefix_target YbVO[strlit "mark"]YbVW=Some(YbVS(Const(n2w 0))).
Proof. reflexivity. Qed.
End QEi.
Module QAc.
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
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc.
Definition YbVY f:=if decide(f=strlit "alloc")then true else if decide(f=strlit "ws_account_leaf")then true else enabled(YFr(strlit "heap_ptr"))f.
Lemma YbVZ {F} low:@YsC(YaJ low)F YbVY.
Proof.
intros f;unfold YbVY;destruct(decide _)as[->|_];[intro H;exact(YbJD low(strlit "alloc")eq_refl)|].
destruct(decide _)as[->|_].
- intros _ vs p ls sh L s t val Map(hp&Hp&Range)E.
assert(Fn:FLOOKUP Yh(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(YbVP,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)Fn ltac:(rewrite(proj1 Map);exact L))as ->.
exists hp;split;[exact(YbVV(set_locals ls s)t hp val(proj1 Map)Hp E)|exact Range].
- intros Ok vs p ls sh L s t val Map(hp&Hp&Range)E;exists hp;split;[|exact Range].
rewrite(YmU(strlit "heap_ptr")f Ok _ _ _ _ L(set_locals ls s)t _(proj1 Map)E);exact Hp.
Qed.
Definition YbVa:=List.map strlit["htab_new";"htab_find_leaf";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"memeq";"htab_set";"acct_new";"acct_empty";"htab_get";"record_pre_state_read";"memzero";"mpt_fail";"rlp_fail";"rlp_read_length";"rlp_item_header";"_rlp_validate_items_body";"scratch_mark";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices"].
Definition YbVb:=fold_left Yqn YbVa YbVY.
Lemma YbVc {F} low:@YsC(YaJ low)F YbVb.
Proof. exact(YoE Yqn(@YsC(YaJ low)F)
(@YCP(YaJ low)(YsP low)F)YbVa YbVY(YbVZ low)). Qed.
Example floor_decode_calls:YbVb(strlit "rlp_decode_fully")=true/\arena_check YbVb account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbVd {F} low:@Yb6U(YaJ low)F(strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP Yh(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yi guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E)as(it&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(err&z&_&T& ->).
lazymatch type of T with evaluate(_,?entry)=_=>destruct(Yafo 20(strlit "it") (strlit "rlp_decode_fully")_ account_tail entry z v(proj1 M)T)as(args&pc&lc&rt&item&out&_&found&call&tail);pose proof(YbVc low(strlit "rlp_decode_fully") (proj1 floor_decode_calls)_ _ _ _ found(dec_clock entry)out item M A call)as Kept end.
lazymatch type of tail with evaluate(_,?entry)=_=>exact(YpQ _(YsP low)_(YbVc low)account_tail(proj2 floor_decode_calls)entry z _(YQ _ _ _ _ call M)Kept tail Logic.I)end.
Qed.
Definition YbVe f:=if decide(f=strlit "decode_account_from_leaf")then true else YbVb f.
Lemma YbVf {F} low:@YsC(YaJ low)F YbVe.
Proof. intros f;unfold YbVe;destruct(decide _)as[->|_];[intros _;apply YbVd|apply YbVc]. Qed.
Definition YbVg:=List.map strlit["heap_mark";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"compute_contract_address"].
Definition YbVh:=fold_left Yqn YbVg YbVe.
Lemma YbVi {F} low:@YsC(YaJ low)F YbVh.
Proof. exact(YoE Yqn(@YsC(YaJ low)F)
(@YCP(YaJ low)(YsP low)F)YbVg YbVe(YbVf low)). Qed.
Definition YbVj f:=if decide(f=strlit "compute_contract_address")then true else YbVh f.
Lemma YbVk {F} low:@YsC(YaJ low)F YbVj.
Proof.
intros f;unfold YbVj;destruct(decide _)as[->|_];[|apply YbVi].
intros _ vs p ls sh L s t val Map(hp&Hp&Range)E.
assert(Fn:FLOOKUP Yh(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(YbVR YbVW,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)Fn ltac:(rewrite(proj1 Map);exact L))as ->.
exists hp;split;[exact(YbVU _ _(set_locals ls s)t hp val YbVX(proj1 Map)Hp E)|exact Range].
Qed.
End QAc.
Module Qd9.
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
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QbC QaX QaO Qbw Qcf.
Fixpoint spine_check ds(origin stop:prog 64->bool)(p:prog 64):bool:=match ds,p with|[],_=>stop p|seq_second::rest,Seq a b=>negb(stop p)&&negb(YNY rest origin a)&&spine_check rest origin stop b|declaration_tail::rest,Dec _ _ _ b|binding_tail::rest,DecCall _ _ _ _ b=>negb(stop p)&&spine_check rest origin stop b|_,_=>false end.
Local Opaque Yh guestAst evaluate.
Theorem YtK {F} ds origin stop p goal(s t:state 64 F):unique_route ds origin p goal ->spine_check ds origin stop p=true ->code s=Yh ->follows_route ds p s goal t ->caller_path stop goal t p s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s U Check C Path.
- destruct Path as[<- <-];apply at_mark;exact Check.
- destruct Path as(b&u&D&Edge&Tail).
assert(Next:unique_route rest origin b goal)by(cbn[unique_route]in U;rewrite D in U;exact(proj2 U)).
assert(Cu:code u=Yh)by exact(Yfi _ _ _ _ C Edge).
destruct d,p;try discriminate Check;injection D as<-;cbn[spine_check]in Check;repeat rewrite andb_true_iff in Check.
+destruct Check as((Off&Other) &Ok);apply negb_true_iff in Off,Other.
inversion Edge;subst;[pose proof(YbQg _ _ _ _ Next);congruence|].
eapply after_seq;[exact Off|eassumption|eapply IH;eassumption].
+destruct Check as(Off&Ok);apply negb_true_iff in Off;inversion Edge;subst.
eapply after_dec;[exact Off|eassumption|reflexivity|eapply IH;eassumption].
+destruct Check as(Off&Ok);apply negb_true_iff in Off;destruct U as(((Decl&_) &_) &_);inversion Edge;subst.
*match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb2W(YNY rest origin)YlH Decl _ _ _ _ _ _ C E(YbQg _ _ _ _ Next))as Bad;discriminate Bad end.
*eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IH;eassumption].
Qed.
End Qd9.
Module QDG.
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
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw.
Definition YbVl:=match YYW with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YbVm:=spine_route YOj YbVl.
Definition YbVn:=before_mark Ym6 YbVl.
Definition YbVo:=YafY(fold_left Yqn(YbVa++YbVg)Yag0) (strlit "compute_contract_address").
Lemma YbVp {F}:@YOp F YbVo.
Proof. apply YafZ;exact(YaD9 _ _(@Yag1 F)). Qed.
Example priced_heap_prefix:arena_check YbVo YbVn=true/\arena_check YbVj YbVn=true/\
spine_check YbVm YOj Ym6 YbVl=true/\slot_route(strlit "m")YbVm YbVl=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YbVq:unique_route YbVm YOj YbVl YcP.
Proof. exact(proj2 transaction_constructor_route). Qed.
End QDG.
Module QB7.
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
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG.
Lemma YbVr {F}(s t:state 64 F)msg:Yy t=Yy s ->YXr s msg ->YXr t msg.
Proof.
intros E(hp&fp&sp&Ptr&Ord&End&Gas);unfold Yy in E;injection E as M G.
exists hp,fp,sp;split;[unfold YaK;rewrite G;exact Ptr|split;[exact Ord|split;[exact End|unfold Ybj,Yj in*;rewrite M;exact Gas]]].
Qed.
Local Opaque Yh Yho Ycj Yhl YcP Ye5.
End QB7.
Module QEx.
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
Import QzF QbD QcJ.
Definition YCL:=match create_branch with DecCall _ _ _ _(Seq(If g _ _)_)=>g|_=>Const(n2w 0)end.
Definition creation_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_create_message")[Var Local(strlit "msg")].
Definition YDS:=[panLang.Load One(increment(strlit "msg")(n2w 32))].
Example creation_shape:create_branch=DecCall(strlit "dep")One(strlit "account_deployable")YDS(Seq(If YCL Ys6 Skip)creation_call).
Proof. reflexivity. Qed.
Local Opaque YCL creation_call Ys6.
End QEx.
Module QEt.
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
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH.
Definition YbVs:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"htab_item";"trap_with";"alloc";"htab_del";"jdel";"sk_make";"destroy_storage";"mark_account_created";"acct_copy";"u256_is_zero";"acct_is_empty";"jset";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"state_snapshot"].
Definition YbVt:=fold_left Yqn YbVs YbVo.
Lemma YbVu {F}:@YOp F YbVt.
Proof. exact(YaD9 _ _(@YbVp F)). Qed.
Definition before_child:=before_mark YbRt creation_body.
Example child_prefix_plan:spine_check YbRw YbRt YbRt creation_body=true/\
slot_route(strlit "msg")YbRw creation_body=true/\arena_check YbVt before_child=true/\Ypt before_child=true/\
YbVt(strlit "account_deployable")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh guestAst evaluate before_child creation_body Ye5.
End QEt.
Module Qbz.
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
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa.
Lemma YdJ {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->reached p s q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[<- <-];apply reached_root|].
destruct R as(b&u&_&Edge&Tail);eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact(IH _ _ Tail)].
Qed.
Lemma YbVv {F}(s t:state 64 F):evaluate(If YCL Ys6 panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s YCL)as[[[w]| | ]|];try discriminate.
destruct(negb _);[intro E;exact(False_rect _(YbIO Ys6 eq_refl s t E))|rewrite evaluate_eqn;intro E;injection E;auto].
Qed.
Definition YJw:=Seq(If YCL Ys6 panLang.Skip)creation_call.
Lemma YbVw:unique_route[binding_tail;seq_second](YbRs(strlit "process_create_message"))create_branch creation_call.
Proof. exact(proj2(proj2(proj2(proj2(proj2(proj2 create_route_checked)))))). Qed.
Local Opaque Yh guestAst evaluate Yho creation_call YdG.
End Qbz.
Module QPu.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC.
Import Qnl Qvk Qeo Qef QiO.
Lemma YbVx {F} (s t:state 64 F)tab free ret:Ya s(strlit "t")tab ->Ya s(strlit "f")free ->evaluate(YabV,s)=(Some(panSem.Return ret),t) ->ret=ValWord free/\ forall addr,addr<>(tab+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros T Fv E;destruct(returned_decl _ _ _ _ _ _ _ E)as(nodes&u&_&Run& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(nf&v&Read&Writes& ->).
destruct(YRn _ _ _ Read)as(x& ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Te:Ya entry(strlit "t")tab/\ Ya entry(strlit "f")free).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Te as(Te&Fe).
assert(N:eval entry(Var Local(strlit "nf"))=Some(Val x))by(unfold entry;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcO _ _ _ _ _ _ Writes)as(z&Put&End).
pose proof(Yabs _ _ _ _ _ _(Ybe _ _ _(n2w 72)Te)N Put)as Other.
destruct(Ybl _ _ _ _ Put)as[L _].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L,Fe in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|exact Other].
Qed.
Lemma YbVy {F} (s t:state 64 F)tab free ret:Ya s(strlit "t")tab ->memaddrs s(tab+n2w 72)%w ->Yj s tab 72=panSem.Word free ->free<>n2w 0 ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord free/\ forall addr,addr<>(tab+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros T Dom Cell Nonzero Run;rewrite YabY in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Dom Cell)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord free)s)in*.
assert(Fv:Ya one(strlit "f")free)by apply YaS.
assert(G:eval one YH9=Some(ValWord(n2w 1))).
{ cbn[YH9 eval];rewrite Fv;cbn[ValWord word_cmp].
destruct(bool_decide(free=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite G in Body.
destruct(evaluate(YabV,one))as[[r|]endst]eqn:E;[injection Body as -> <-|exact(False_ind _(Yaba _ _ E))].
eapply(YbVx one endst tab free ret);[apply Yat;[discriminate|exact T]|exact Fv|exact E].
Qed.
End QPu.
Module QLC.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3.
Lemma grow_call_arrays {F} (s t:state 64 F)tab heap cap stride:code s=Yh ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) ->YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yuy in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yi guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YacI entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Import Qdi QPu.
End QLC.
Module QOa.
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
Import QT QaY QN Qak QU QY Qeo QaH Qae QaC QgQ.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint initialize_node(fields:list(N*bool)) :prog 64:=match fields with| [] =>panLang.Return(Var Local(strlit "n"))
| (off,use_bit)::rest=>Seq(Store(YHD(strlit "n") (n2w off))
(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))) (initialize_node rest)end.
Definition YbVz:list(N*bool) := [(0,false);(8,false);(16,false);(24,true)].
Lemma YbW0 {F} fields(s t:state 64 F)tab nodes order cap idx bit ret:forallb(fun f=>fst f<? 32)fields=true ->Yl5 tab nodes order cap ->w2n idx<=cap ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\ memaddrs t=memaddrs s/\ forall off,off<88 ->Yj t tab off=Yj s tab off.
Proof.
revert s;induction fields as[|[off use_bit]rest IH];intros s Checked R Id Nodes Ix Bit Run.
- cbn[initialize_node]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Ix in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate Run].
- cbn[forallb fst]in Checked;apply andb_true_iff in Checked as[Small Checked];apply N.ltb_lt in Small.
cbn[initialize_node]in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Write&Tail).
assert(Off:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]).
assert(Fr:header_frame s u tab).
{ destruct use_bit.
- exact(Yac7 s u tab nodes order idx cap _(Var Local(strlit "bit")) (panSem.Word bit)R Id Off Nodes Ix Bit Write).
- exact(Yac7 s u tab nodes order idx cap _(panLang.Const(n2w 0)) (panSem.Word(n2w 0))R Id Off Nodes Ix eq_refl Write). }
destruct Fr as(L&D&Header).
destruct(IH u Checked R Id ltac:(unfold Ya;rewrite L;exact Nodes)ltac:(unfold Ya;rewrite L;exact Ix)ltac:(unfold Ya;rewrite L;exact Bit)Tail)as(Val&Dt&H).
split;[exact Val|split;[congruence|intros j B;rewrite H,Header by exact B;reflexivity]].
Qed.
Definition Y3p:=match Yi guestFn_htab_new_internal with|DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Theorem YbW1 {F} (s t:state 64 F)tab nodes order cap idx bit ret:Yl5 tab nodes order cap ->w2n idx<=cap ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->evaluate(Y3p,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\ memaddrs t=memaddrs s/\ forall off,off<88 ->Yj t tab off=Yj s tab off.
Proof.
intros R I Nodes Ix Bit Run.
change(evaluate(Dec(strlit "nodes")One(YeB 40) (initialize_node YbVz),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Body& ->).
rewrite Nodes in Read;injection Read as<-.
eapply(YbW0 YbVz(set_var(strlit "nodes") (ValWord nodes)s)u tab nodes order cap idx bit ret eq_refl R I);[| | |exact Body].
all:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QOa.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec.
Section ReturnsLocal.
Context {F:Type} (key:decname).
Definition YbQC p:=forall(s t:state 64 F)w ret,Ya s key w ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord w.
Lemma YbW2:YbQC(panLang.Return(Var Local key)).
Proof.
intros s t w ret I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite I in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YbW3 k sh e p:k<>key ->YbQC p ->YbQC(Dec k sh e p).
Proof.
intros Other Tail s t w ret I Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&E&_).
eapply(Tail(set_var k v s)u);[apply Yat;[congruence|exact I]|exact E].
Qed.
Lemma YbW4 a e p:YbQC p ->YbQC(Seq(Store a e)p).
Proof.
intros Tail s t w ret I Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&E).
eapply(Tail u t);[unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact I|exact E].
Qed.
Lemma YbW5 f args p:YbQC p ->YbQC(Seq(Call(Some(None,None))f args)p).
Proof.
intros Tail s t w ret I Run.
destruct(Ydv _ _ _ _ _(Ymq(Call(Some(None,None))f args)eq_refl)Run)as(u&C&E).
eapply(Tail u t);[unfold Ya;rewrite(YhL _ _ _ _ C);exact I|exact E].
Qed.
End ReturnsLocal.
Lemma YbW6 {F}: @YbQC F(strlit "n")Y1G.
Proof.
let p:=eval cbv[Y1G Y7R copy_call YaZC Yi guestFn_htab_new_leaf panLang.body]in Y1G in change(@YbQC F(strlit "n")p).
repeat first[apply YbW3;[discriminate|] |apply YbW4|apply YbW5|apply YbW2].
Qed.
End QaAi.
Module QaAj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QOa.
Fixpoint initialized_word(fields:list(N*bool))(nodes idx bit cell:word 64)(old:word_lab 64):word_lab 64:=match fields with[]=>old|(off,use_bit)::tl=>initialized_word tl nodes idx bit cell(if decide(cell=YbQ nodes idx(n2w off))then Word(if use_bit then bit else n2w 0)else old)end.
Theorem YbW7 {F} fields(s t:state 64 F)nodes idx bit ret:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\forall cell,memory t cell=initialized_word fields nodes idx bit cell(memory s cell).
Proof.
revert s;induction fields as[|[off use_bit]tl IH];intros s Nodes Id Bit Run.
- cbn[initialize_node]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Id in Run;destruct(_<=?_)in Run;[injection Run as<- <-;auto|discriminate Run].
- cbn[initialize_node]in Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Body).
pose proof(proj1(Ybl _ _ _ _ Put))as Lu.
assert(V:eval s(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0)))by(destruct use_bit;[exact Bit|reflexivity]).
destruct(YbK _ _ _ _ _ _(YCo s _ _ _(n2w off)Nodes Id)V Put)as(_&Written&Other).
destruct(IH u ltac:(unfold Ya;rewrite Lu;exact Nodes)ltac:(unfold Ya;rewrite Lu;exact Id)ltac:(unfold Ya;rewrite Lu;exact Bit)Body)as(Result&Mem).
split;[exact Result|intros cell;rewrite Mem;cbn[initialized_word];destruct(decide _)as[->|D];[rewrite Written|rewrite Other by exact D];reflexivity].
Qed.
Lemma YbW8 nodes idx a b:a<32 ->b<32 ->a<>b ->YbQ nodes idx(n2w a)<>YbQ nodes idx(n2w b).
Proof.
intros A B Diff Eq;unfold YbQ in Eq;apply(proj1(WORD_EQ_ADD_LCANCEL _ _ _))in Eq;apply(proj1(WORD_EQ_ADD_LCANCEL _ _ _))in Eq.
apply(f_equal w2n)in Eq;rewrite !w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;contradiction.
Qed.
Lemma YbW9 nodes idx bit old off:off=0 \/off=8 \/off=16 \/off=24 ->initialized_word YbVz nodes idx bit(YbQ nodes idx(n2w off))old=Word(if off=?24 then bit else n2w 0).
Proof.
intros[O|[O|[O|O]]];subst off;cbn[initialized_word YbVz];repeat match goal with|-context[decide(?a= ?b)]=>let E:=fresh "Eq" in destruct(decide(a=b))as[E|E];first[reflexivity|contradiction|exfalso;eapply YbW8 in E;[exact E|lia|lia|lia]|idtac]end;reflexivity.
Qed.
End QaAj.
Module Qx4.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Definition YbWA:=map strlit["ni";"nl";"n";"p"].
Definition YbWB {F} (s:state 64 F)tab nodes cap:=Ya s(strlit "t")tab/\ Ya s(strlit "nodes")nodes/\
forall k,List.In k YbWA ->exists i,Ya s k i/\ w2n i<=cap.
Lemma Yzd tab nodes cap i off field:Yvj tab nodes cap ->w2n i<=cap ->w2n off<32 ->field<88 ->
(tab+n2w field)%w<>YbQ nodes i off.
Proof.
intros(T&N&D)I O Hfield Eq;apply(f_equal w2n)in Eq;rewrite(Yri _ _ _ _ N I O)in Eq.
unfold word_add in Eq;rewrite !w2n_n2w in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
Section LinkEffects.
Variable field:N.
Hypothesis inside:field<88.
Hypothesis keep:field<>56.
Context {F:Type} (tab nodes:word 64) (cap:N) (layout:Yvj tab nodes cap).
Definition YbWC(p:prog 64) :=forall(s t:state 64 F)r,YbWB s tab nodes cap ->evaluate(p,s)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->Yj t tab field=Yj s tab field/\ (r=None ->locals t=locals s).
Lemma YbWD p q:YbWC p ->YbWC q ->YbWC(Seq p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[result|]u]eqn:E.
- injection Run as<- <-;exact(P _ _ _ B E Ok).
- destruct(P _ _ _ B E(or_introl eq_refl))as[Cell L];specialize(L eq_refl).
assert(Bu:YbWB u tab nodes cap)by(unfold YbWB,Ya in*;rewrite L;exact B).
destruct(Q _ _ _ Bu Run Ok)as[Cell' L'];split;[congruence|intros H;rewrite(L' H);exact L].
Qed.
Lemma YbWE g p q:YbWC p ->YbWC q ->YbWC(If g p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|];try solve[injection Run as<- <-;split;[reflexivity|discriminate]].
destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YbWF e:YbWC(panLang.Return e).
Proof.
intros s t r B Run Ok;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e);[destruct(_<=?_)|];injection Run as<- <-;split;[reflexivity|discriminate|reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma YbWG key off val:List.In key YbWA ->List.In val YbWA ->w2n off<32 ->YbWC(Store(YHD key off) (Var Local val)).
Proof.
intros Key Val Off s t r[Tab[Base B]]Run Ok.
destruct(B _ Key)as(i&I&Bound);destruct(B _ Val)as(w&W&_).
destruct Ok as[->|(v& ->)].
- split;[|intros _;exact(proj1(Ybl _ _ _ _ Run))].
unfold Yj;eapply(Yabs s t _(Var Local val)_(panSem.Word w));[exact(YCo s key nodes i off Base I)|exact W|exact Run|].
pose proof(Yzd _ _ _ _ _ _ layout Bound Off inside);congruence.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YCo _ _ _ _ _ Base I)in Run;cbn[eval]in Run;rewrite W in Run;cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
Qed.
Lemma YbWH:YbWC(Store(QU.increment(strlit "t") (n2w 56)) (Var Local(strlit "ni"))).
Proof.
intros s t r[T[Base B]]Run Ok;destruct(B(strlit "ni")ltac:(cbn;auto))as(w&W&_).
destruct Ok as[->|(v& ->)].
- split;[|intros _;exact(proj1(Ybl _ _ _ _ Run))].
unfold Yj;eapply(Yabs s t _(Var Local(strlit "ni"))_(panSem.Word w));
[exact(Ybe s _ tab(n2w 56)T)|exact W|exact Run|].
intro E;apply Yds in E;[congruence|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybe s _ tab(n2w 56)T)in Run;cbn[eval]in Run;rewrite W in Run;cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
Qed.
Definition Y0k:=match YuB with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbWI:YbWC Y0k.
Proof.
let p:=eval cbv[Y0k YuB Yox YjH site Yi guestFn_htab_set panLang.body]in Y0k in change(YbWC p).
repeat first[apply YbWD|apply YbWE|apply YbWF|exact YbWH|lazymatch goal with|- YbWC(Store(Op Add[_;Panop Mul[Var Local ?k;_];panLang.Const ?o]) (Var Local ?v)) =>exact(YbWG k o v ltac:(cbn;intuition)ltac:(cbn;intuition)ltac:(reflexivity))end].
Qed.
End LinkEffects.
Theorem YbWJ {F} (s t:state 64 F)tab nodes order cap pos field ret:field<88 ->field<>56 ->Yl5 tab nodes order cap ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Yan s tab field pos ->
(forall k,List.In k YbWA ->exists i,Ya s k i/\ w2n i<=cap) ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->Yan t tab field pos.
Proof.
intros Inside Keep[Low[Room Limit]]T Read[D P]Ind Run.
change(evaluate(Seq(Assign Local(strlit "nodes") (YeB 40))Y0k,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;try discriminate Run.
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in*end.
assert(B:YbWB mid tab nodes cap).
{ split;[apply Yat;[discriminate|exact T]|split;[apply YaS|]].
intros k InK;destruct(Ind k InK)as(i&I&Bound);exists i;split;[|exact Bound].
apply Yat;[intro Eq;subst k;cbn in InK;intuition discriminate|exact I]. }
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
destruct(YbWI field Inside Keep tab nodes cap Sep mid t _ B Run(or_intror(ex_intro _ ret eq_refl)))as[Same _].
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|rewrite Same;exact P].
Qed.
End Qx4.
Module QaAk.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QaAj Qx4.
Theorem YbWK {F} (s t:state 64 F)tab nodes idx bytes pos order ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yj s tab 48=panSem.Word order ->let tag:=YbQ nodes idx(n2w 24)in let ordinal:=Yfq order pos in(tab+n2w 48)%w<>tag ->tag<>ordinal ->tag<>(tab+n2w 24)%w ->ordinal<>(tab+n2w 24)%w ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->forall q,q<>tag ->q<>ordinal ->q<>(tab+n2w 24)%w ->memory t q=memory s q.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YaYn in E.
destruct(YcO _ _ _ _ _ _ E)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbK _ _ _ _ _ _(YCo s _ _ _(n2w 24)B I)Bits Mark)as(Mapped&Tag&Other).
destruct(Ybl _ _ _ _ Mark)as(Lu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(YeB 48)=Some(ValWord order)).
{ apply(Ydj _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YbK _ _ _(Var Local(strlit "n"))_ _(YaYo _ _ _ Ord Pu)Iu Index)as(_&At&NotAt).
destruct(Ybl _ _ _ _ Index)as(Lv&_).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcO _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(YbK _ _ _ _ _ _(Ybe v _ _(n2w 24)Tv) (Ybe v _ _(n2w 1)Pv)Count)as(_&New&NotCount).
destruct(Ybl _ _ _ _ Count)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros q A B' C;change(memory z q=memory s q);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma YbWL {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret:Yl5 tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yan s tab 48 order ->Yft s nodes idx 16 pos ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->Yft t nodes idx 16 pos.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZR _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWK s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
unfold Yft;rewrite Mem;[exact Pos|apply YbW8;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yz)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yri nodes idx(n2w 16)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Yfq,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(w2n(n2w 16:word 64))with 16 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaYA tab nodes cap idx(n2w 16));[destruct R as(Lo&NR&OR);unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
End QaAk.
Module QRW.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QaAk.
Theorem YbWM {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:Yl5 tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->YkP t nodes idx 24(bytes*n2w 8)%w/\ memory t(Yfq order pos)=panSem.Word idx/\ Yft t nodes idx 16 pos.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydj _ _ _ _ T Dn Mn)in Read;injection Read as<-.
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
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydj _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcO _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac7 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Fields:ret=ValWord idx/\ YkP fin nodes idx 24(bytes*n2w 8)%w/\
memory fin(Yfq order pos)=panSem.Word idx/\ Yj fin tab 24=panSem.Word(pos+n2w 1)%w).
{ eapply(YaZS endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
split;[exact(proj1(proj2 Fields))|split;[exact(proj1(proj2(proj2 Fields)))|]].
change(Yft fin nodes idx 16 pos).
eapply(YbWL endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
exact(proj1(proj2(YbK pre endst _(Var Local(strlit "pos"))_ _(YCo pre _ _ _(n2w 16)Bp Ip)P S16))).
Qed.
Theorem YbWN {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzI s tab idx size stride keys nodes order pos cap ->evaluate(Y1G,s)=(Some(panSem.Return ret),t) ->YkP t nodes idx 24((n2w size)*n2w 8)%w/\ memory t(Yfq order pos)=panSem.Word idx/\ Yft t nodes idx 16 pos.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydj _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydv _ _ _ _ _(Ymq Y7R eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(YbWM u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
Import QPu QdO.
End QRW.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa.
Definition YbWO:N:=(w2n Yz-88)/40-1.
Example reflected_heap_node_limit:YbWO=73819747.
Proof. vm_compute;reflexivity. Qed.
Lemma YbWP tab nodes order cap:Yl5 tab nodes order cap ->cap<=YbWO.
Proof.
intros(Header&Nodes&Order);change(w2n order+(cap+1)*8<=2952790016)in Order;rewrite reflected_heap_node_limit;lia.
Qed.
End QaAl.
Module QSs.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QRW QaAl.
Definition YbWQ {F} (t:state 64 F)tab pos size cap(idx:word 64) :=exists nodes order capacity,cap<=capacity/\ capacity<=YbWO/\ w2n idx<=capacity/\
Yl5 tab nodes order capacity/\ Yan t tab 24(pos+n2w 1)%w/\
Yan t tab 40 nodes/\ Yan t tab 48 order/\ Yan t tab 56 idx/\
memory t(Yfq order pos)=panSem.Word idx/\
Yq8 t nodes(n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)).
Lemma YbWR {F} (s t:state 64 F)tab idx nodes order pos size cap capacity ret:cap<=capacity ->Yl5 tab nodes order capacity ->w2n idx<=capacity ->w2n pos<=capacity ->Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->Yan s tab 24(pos+n2w 1)%w ->Yan s tab 40 nodes ->Yan s tab 48 order ->YkP s nodes idx 24(n2w(size*8)) ->memory s(Yfq order pos)=panSem.Word idx ->evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->YbWQ t tab pos size cap idx.
Proof.
intros Mon R Bound P T I Count Nodes Ord Tag Entry Run.
pose proof(YaZR _ _ _ _ _ _ R Bound P)as(_&_&_&_&Apart).
pose proof(YaYr _ _ _ _ _ _ _ T I Tag Apart Run)as(_&Root&Tree).
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbK _ _ _(Var Local(strlit "nl"))_ _(Ybe _ _ _(n2w 56)T)I Put)as(Valid&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off val,off<56 ->Yan s tab off val ->Yan u tab off val).
{ intros off val Small[D Cell];split;[rewrite Dom;exact D|unfold Yj;rewrite Other;[exact Cell|]].
intro Eq;apply Yds in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
exists nodes,order,capacity;split;[exact Mon|split;[exact(YbWP _ _ _ _ R)|split;[exact Bound|split;[exact R|]]]].
split;[exact(Keep 24 _ ltac:(reflexivity)Count)|split;[exact(Keep 40 _ ltac:(reflexivity)Nodes)|split;[exact(Keep 48 _ ltac:(reflexivity)Ord)|]]].
split;[split;[change(memaddrs u(tab+n2w 56)%w);rewrite Dom;exact Valid|exact Root]|split;[|exact Tree]].
change(memory u(Yfq order pos)=panSem.Word idx);rewrite Other;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
destruct R as(Lo&NodeRoom&OrderRoom);change(w2n Yz)with 2952790016 in OrderRoom.
unfold Yfq,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
End QSs.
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
Import QT QU Qak QgQ Qeo Qbc QgZ Qos QaG QaL QY.
Open Scope N_scope.
Import Qg1 Qad Qaw QaC QN Qa5 Qef.
Local Opaque evaluate Yh.
Import Qae.
Lemma YbWS {F} k e q(s t:state 64 F)p bytes ret:code s=Yh ->Yo s p ->w2n p<=w2n Yz ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,next=Yab p bytes/\locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\
code entry=Yh/\ Yo entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yz/\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yab p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
End QaAm.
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
Import QT QU Qak QgQ Qeo Qbc QgZ Qos QaG QaL QY.
Open Scope N_scope.
Import Qg1 Qad Qaw QaC QN Qa5 Qef.
Local Opaque evaluate Yh.
Import Qae.
Fixpoint YaZT(fs:list(N*exp 64)) (q:prog 64):=match fs with| []=>q| (off,e)::tail=>Seq(write_field off e)(YaZT tail q)end.
Fixpoint header_values {F} (s:state 64 F) (fs:list(N*exp 64)) (ws:YaAS):Prop:=match fs,ws with| [],[]=>True| (off,e)::tail,(j,w)::rest=>off=j/\ (forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w)) /\ header_values s tail rest|_,_=>False end.
Import Qv2 QaAm.
End QaAn.
Module QyO.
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
Import QT QU Qak QgQ Qeo Qbc QgZ Qos QaG QaL QY.
Open Scope N_scope.
Import Qg1 Qad Qaw QaC QN Qa5 Qef.
Local Opaque evaluate Yh.
Import Qae Qv2 Qgy QaY QaAn QaAm.
Definition table_stride(len:word 64):=word_and(len+(n2w 7+n2w 0))%w(n2w 0-n2w 8)%w.
Definition initial_node_array tab len(raw:word 64):=Yab(Yab tab(n2w 88))(n2w(N.max 2(w2n raw)+1)*table_stride len)%w.
End QyO.
Module QSG.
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
Import QT QU Qak QgQ Qeo Qbc QgZ Qos QaG QaL QY.
Open Scope N_scope.
Import Qg1 Qad Qaw QaC QN Qa5 Qef.
Local Opaque evaluate Yh.
Import Qae Qv2 Qgy QaY QaAn QaAm QyO.
Theorem YbWT {F} (s t:state 64 F)tab keys len stride raw cap ret:code s=Yh ->Yo s keys ->w2n tab+88<=w2n keys ->w2n keys<=w2n Yz ->Ya s(strlit "t")tab ->Ya s(strlit "key_len")len ->Ya s(strlit "stride")stride ->Ya s(strlit "cap")raw ->Ya s(strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->evaluate(YaZY,s)=(Some(panSem.Return ret),t) ->Yj t tab 8=panSem.Word stride.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert(Values:Qv2.header_values s YaZV(YaZZ len stride raw)).
{ unfold YaZV,YaZZ;cbn[Qv2.header_values];repeat split;intros u Lu;cbn[eval];rewrite ?Lu;assumption||reflexivity. }
destruct(YaZU s tab _ _ _ Values s t ret eq_refl T Run)as(u&Lu&Gu&Cu&Init&KeyRun).
assert(bytes:eval u YaZW=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn[YaZW eval extra.OPT_MMAP];rewrite Lu,K,S;change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Hu:Yo u keys)by(unfold Yo;rewrite Gu;exact Hp).
destruct(YaZJ _ _ _ _ _ _ _ _(eq_trans Cu C)Hu Fit bytes KeyRun)as(v&last&nodes&Lv&Mv&Cv&Nv&KeyRoom&NodeFit&Stores&End).
assert(Tv:Ya v(strlit "t")tab/\ Ya v(strlit "keys")keys/\ Ya v(strlit "ncap") (n2w cap)).
{ unfold Ya;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as(Tv&Key&Kv);destruct(YcO _ _ _ _ _ _ Stores)as(z&Put&Tail).
destruct(YbK _ _ _(Var Local(strlit "keys"))_ _(Ybe v _ _(n2w 32)Tv)Key Put)as(_&KeySlot&Old).
destruct(Ybl _ _ _ _ Put)as(Lz&Gz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz;exact Tv).
assert(Kz:Ya z(strlit "ncap") (n2w cap))by(unfold Ya;rewrite Lz;exact Kv).
assert(Nz:Yo z nodes)by(unfold Yo;rewrite Gz;exact Nv).
destruct(YaZQ z last tab nodes cap ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv)Tz Kz Nz ltac:(lia)NodeFit Small Tail)as(order& -> &Ranges&No&Or&Root&Next&Free&Capacity&Lower).
unfold Yj in*;rewrite<-End,Lower by reflexivity;rewrite Old,Mv,Init,YUa;try reflexivity;try solve[repeat constructor];intro Eq;apply Yds in Eq;try reflexivity;discriminate.
Qed.
Theorem YbWU {F} (s t:state 64 F)tab len raw ret:code s=Yh ->Yo s tab ->w2n tab<=w2n Yz ->Ya s(strlit "key_len")len ->Ya s(strlit "cap")raw ->
(N.max 2(w2n raw)+1)*32<dimword 64 ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->Yj t tab 8=Word(table_stride len).
Proof.
intros C Hp Fit Key Cap Small E.
destruct(YbWS _(Const(n2w 88))_ _ _ _(n2w 88)_ C Hp Fit eq_refl E)as(entry&final&keys&Exact&L&M&Cu&Hu&Room&Limit&Tail&End).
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
eapply(YbWT _ _ tab keys len(table_stride len)raw(N.max 2(w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Guard.
eapply(YbWT before _ tab keys len(table_stride len)raw(N.max 2(w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold Yj in*;rewrite<-End;exact Result.
Qed.
End QSG.
Module Qgj.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Theorem YbWV {F} (s:state 64 F)tab size stride cap:mapped s ->sourceBase<=w2n tab ->w2n tab mod 8=0 ->YaZb s tab(n2w size)cap ->Yj s tab 8=panSem.Word(n2w stride) ->size<=stride -> (cap+1)*stride<dimword 64 ->cap+1<dimword 64 ->exists keys nodes order,YdI s tab keys nodes order(n2w 0)size stride cap/\
Ydh s tab(n2w 0) (n2w 1)cap stride/\Yd7 s tab.
Proof.
intros[_ Dom]Low Al(ns&ord&R&Len&Count&Nodes&Ord&Root&Next&Free&Cap&ks&st&Str&Keys&KL&KR)S Width Fit Small.
rewrite S in Str;injection Str as<-.
assert(StrideSmall:stride<dimword 64)by nia.
unfold word_mul in KR;rewrite !w2n_n2w in KR;rewrite(N.mod_small _ _ Small),(N.mod_small _ _ StrideSmall),(N.mod_small _ _ Fit)in KR.
destruct R as(NL&NR&OR).
assert(D:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros;rewrite Dom;apply YaaH;try assumption;lia. }
exists ks,ns,ord;split.
- unfold YdI,Yan,Yl5;repeat first[assumption|solve[change(0<=cap);lia]|solve[apply D;reflexivity]|split].
- split;[|exact Root];intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;split;try assumption;apply D;reflexivity.
Qed.
Theorem YbWW {F} (s t:state 64 F)tab size stride cap ret:mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->w2n tab mod 8=0 ->Ya s(strlit "key_len")(n2w size) ->Ya s(strlit "cap")(n2w cap) ->2<=cap -> (cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride -> (cap+1)*stride<dimword 64 ->evaluate(Yi guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->ret=ValWord tab/\ exists keys nodes order,YdI t tab keys nodes order(n2w 0)size stride cap/\
Ydh t tab(n2w 0) (n2w 1)cap stride/\ Yd7 t tab.
Proof.
intros M Hp Low Hi Al K C Min Fit Str Width Space Run.
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
assert(Small:(N.max 2(w2n(n2w cap:word 64))+1)*32<dimword 64)by(rewrite Cap;exact Fit).
destruct(YaaG s t tab(n2w size) (n2w cap)ret(proj1 M)Hp Hi K C Small Run)as[R Fresh].
rewrite Cap in Fresh;split;[exact R|].
pose proof(YbWU s t tab _ _ ret(proj1 M)Hp Hi K C Small Run)as S;rewrite Str in S.
exact(YbWV t tab size stride cap(YQ _ _ _ _ Run M)Low Al Fresh S Width Space ltac:(lia)).
Qed.
End Qgj.
Module Qx0.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi.
Lemma YbWX {F} (s t:state 64 F)tab next cap ret:code s=Yh ->Ya s(strlit "t")tab ->YEd s tab next cap ->w2n next<=w2n cap ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros C T Fields Bound Run.
destruct(Fields _ _(or_introl eq_refl))as(Df&Mf).
destruct(Fields _ _(or_intror(or_introl eq_refl)))as(Dn&Mn).
destruct(Fields _ _(or_intror(or_intror eq_refl)))as(Dc&Mc).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
change(eval s(YeB 72)=Some f)in Read.
rewrite(Ydj s tab 72 _ T Df Mf)in Read;injection Read as<-.
set(u:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(Tu:Ya u(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Fz:eval u YH9=Some(ValWord(n2w 0))).
{ cbn[YH9 eval];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply(YaZ5 _ _ _ _ _ _ Fz)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last2&Read&Tail& ->).
change(eval u(YeB 64)=Some v)in Read.
rewrite(Ydj u tab 64 next Tu Dn Mn)in Read;injection Read as<-.
set(v:=set_var(strlit "next") (ValWord next)u)in*.
assert(Tv:Ya v(strlit "t")tab)by(apply Yat;[discriminate|exact Tu]).
assert(NoGrow:eval v Yz5=Some(ValWord(n2w 0))).
{ unfold Yz5;cbn[eval];rewrite(Ydj v tab 80 cap Tv Dc Mc);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "next"=strlit "next"))as[_|Bad];[|contradiction];cbn[ValWord word_cmp]. rewrite word_lo_w2n;destruct(N.ltb_spec(w2n cap) (w2n next));[lia|reflexivity]. }
apply(YaZ5 _ _ _ _ _ _ NoGrow)in Tail.
exact(globals_check_sound _ YAP YabW eq_refl v _ _ C Tail).
Qed.
Lemma YbWY {F} (s t:state 64 F)tab leaf free next size stride keys nodes order pos cap value ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "n")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab free next cap stride ->YdI s tab keys nodes order pos size stride cap ->w2n leaf<=cap ->w2n pos<cap ->evaluate(Y1G,s)=(Some(panSem.Return ret),t) ->ret=ValWord leaf/\ globals t=globals s/\ Ydh t tab free next cap stride/\
YdI t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
assert(Lp:YzI s tab leaf size stride keys nodes order pos cap).
{ assert(Times:w2n leaf*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold YzI;repeat first[assumption|split|lia]. }
destruct(YacC s t tab leaf size stride keys nodes order pos cap value ret C T I V Lp Run)as(New&Frame).
assert(Keep:forall off w,off+8<=88 ->off<>24 ->Yan s tab off w ->Yan t tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|rewrite Frame by assumption];assumption. }
split;[exact(YbW6 s t leaf ret I Run)|split;[exact(globals_check_sound _ YAP Y1G eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- assert(Succ:w2n(pos+n2w 1)%w=w2n pos+1)by(unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n pos+1<dimword 64);lia]).
unfold YdI;repeat first[assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem Y5F {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\ globals t=globals s/\ Ydh t tab(n2w 0) (next+n2w 1)%w cap stride/\
YdI t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWX entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YbWY pre fin tab next(n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Id&Gl&Hf&Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qx0.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaAj Qx0.
Theorem YbWZ {F} (s t:state 64 F)tab nodes next cap bit ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEd s tab next cap ->w2n next<=w2n cap ->Yan s tab 40 nodes ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\forall a,memory t a=initialized_word YbVz nodes next bit a(if decide(a=(tab+n2w 64)%w)then Word(next+n2w 1)%w else memory s a).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaZ9 entry z tab next cap id eq_refl Head Bound Call)as(-> &Count&Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydj _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w)by(intro Eq;pose proof(proj1(Yds tab 40 64 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->);change(eval pre(YeB 40)=Some v)in Get;rewrite Read in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
destruct(YbW7 YbVz stores last nodes next bit ret ltac:(apply YaS)ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init)as(-> &Mem).
split;[reflexivity|intros a];change(memory(last)a=initialized_word YbVz nodes next bit a(if decide(a=(tab+n2w 64)%w)then Word(next+n2w 1)%w else memory s a));rewrite Mem;change(memory stores a)with(memory z a).
destruct(decide(a=(tab+n2w 64)%w))as[->|Ne];[unfold Yj in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End QaAo.
Module QaAp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Fixpoint YbWa(p:prog 64):option(list(exp 64*mlstring)) :=match p with|Seq a b|If _ a b=>match YbWa a,YbWa b with|Some l,Some h=>Some(l++h)%list|_,_=>None end|panLang.Store addr(Var Local k)=>Some[(addr,k)]
|panLang.Return _|panLang.Skip=>Some[]|_=>None end.
Theorem YbWb {F} p:forall writes,YbWa p=Some writes ->forall(s t:state 64 F)r(P:word 64->word 64->Prop),
(forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)writes ->exists dest w,eval u a=Some(ValWord dest) /\Ya u k w/\P dest w) ->evaluate(p,s)=(r,t) ->
(forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w/\ P cell w) /\
(r=None ->locals t=locals s).
Proof.
induction p;cbn[YbWa];intros writes Q st fin out P Facts Run;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as<- <-;split;[intro;left;reflexivity|auto].
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as<-.
destruct(Facts st e _ eq_refl(or_introl eq_refl))as(addr&w&A&W&Allowed).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite A,W in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _);injection Run as<- <-;split;try(intro;reflexivity).
+intro cell;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Diff];[subst;right;exists w;auto|left;reflexivity].
+intro;left;reflexivity.
- destruct(YbWa p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWa p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[rr u]eqn:L.
destruct(IHp1 l eq_refl st u rr P ltac:(intros;apply Facts;[assumption|apply List.in_or_app;auto])L)as(First&Loc).
destruct rr as[v|];[injection Run as<- <-;auto|specialize(Loc eq_refl)].
destruct(IHp2 h eq_refl u fin out P ltac:(intros;apply Facts;[congruence|apply List.in_or_app;auto])Run)as(Last&More).
split;[intro cell;destruct(Last cell)as[E|W];[rewrite E;apply First|right;exact W]|intro E;rewrite(More E);exact Loc].
- destruct(YbWa p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWa p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| | ]|];try(injection Run as<- <-;split;[intro;left;reflexivity|auto]).
destruct(negb _);[apply(IHp1 l eq_refl st fin out P)|apply(IHp2 h eq_refl st fin out P)];try exact Run;intros;apply Facts;[assumption|apply List.in_or_app;auto|assumption|apply List.in_or_app;auto].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as<- <-;split;[intro;left;reflexivity|auto|intro;left;reflexivity|auto|intro;left;reflexivity|auto].
all:discriminate.
Qed.
End QaAp.
Module Q1a.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import QaAp Qx4.
Definition YbWc:list(exp 64*mlstring):=[
(YHD(strlit "ni")(n2w 0),strlit "p");
(YHD(strlit "nl")(n2w 0),strlit "ni");
(YHD(strlit "n")(n2w 0),strlit "ni");
(YHD(strlit "ni")(n2w 8),strlit "nl");
(YHD(strlit "ni")(n2w 16),strlit "n");
(YHD(strlit "ni")(n2w 8),strlit "n");
(YHD(strlit "ni")(n2w 16),strlit "nl");
(QU.increment(strlit "t")(n2w 56),strlit "ni");
(YHD(strlit "p")(n2w 8),strlit "ni");
(YHD(strlit "p")(n2w 16),strlit "ni")].
Example checked_relink_terms:YbWa Y0k=Some YbWc.
Proof. vm_compute;reflexivity. Qed.
Definition YP8(tab nodes ni nl n p:word 64):list(word 64*word 64):=[
(YbQ nodes ni(n2w 0),p);
(YbQ nodes nl(n2w 0),ni);
(YbQ nodes n(n2w 0),ni);
(YbQ nodes ni(n2w 8),nl);
(YbQ nodes ni(n2w 16),n);
(YbQ nodes ni(n2w 8),n);
(YbQ nodes ni(n2w 16),nl);
((tab+n2w 56)%w,ni);
(YbQ nodes p(n2w 8),ni);
(YbQ nodes p(n2w 16),ni)].
Theorem YbWd {F} (s t:state 64 F)tab nodes ni nl n p r:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Y0k,s)=(r,t) ->forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(YP8 tab nodes ni nl n p).
Proof.
intros T Nodes I Leaf Sub Parent Run.
refine(proj1(YbWb Y0k _ checked_relink_terms s t r _ _ Run)).
intros u a k Loc In;unfold YbWc in In;cbn[List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:eexists;eexists;split;[first[eapply YCo;apply B;eassumption|apply Ybe;apply B;exact T]|split;[apply B;eassumption|unfold YP8;cbn[List.In];tauto]].
Qed.
End Q1a.
Module Q8j.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QRW Qx0 QgZ.
Theorem YbWe {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YkP t nodes next 24(n2w(size*8)) /\ memory t(Yfq order pos)=panSem.Word next/\ Yft t nodes next 16 pos.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWX entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:YzI pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold YzI;repeat first[assumption|split|lia]. }
pose proof(YbWN pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
rewrite word_mul_n2w in Result;exact Result.
Qed.
End Q8j.
Module Qs6.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QRW QaAl QSs Q8j Qx0 Qx4.
Definition YbWf {F} (t:state 64 F)tab keys nodes order pos idx size stride cap:=YdI t tab keys nodes order(pos+n2w 1)%w size stride cap/\
Ydh t tab(n2w 0) (idx+n2w 1)%w cap stride/\ Yan t tab 56 idx/\
Yq8 t nodes(n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)) /\
memory t(Yfq order pos)=panSem.Word idx/\ Yft t nodes idx 16 pos.
Lemma YbWg {F} (s t:state 64 F)tab keys nodes order pos idx size stride cap ret:Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->w2n idx<=cap ->w2n pos<=cap ->YdI s tab keys nodes order(pos+n2w 1)%w size stride cap ->Ydh s tab(n2w 0) (idx+n2w 1)%w cap stride ->YkP s nodes idx 24(n2w(size*8)) ->memory s(Yfq order pos)=panSem.Word idx ->Yft s nodes idx 16 pos ->evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ YbWf t tab keys nodes order pos idx size stride cap.
Proof.
intros T I Ix P Layout Head Tag Entry Back Run.
destruct Layout as(R&KL&KR&PC&Width&L&S&K&N&C&O).
destruct(YbWR s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)as(ns&ord&capacity&_&_&_&_&_&NewN&NewO&Root&Order&Tree).
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbK _ _ _(Var Local(strlit "nl"))_ _(Ybe _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yan s tab off w ->Yan u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yj;rewrite Other;[exact Old|]].
intro Eq;apply Yds in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yan u tab 40 ns)in NewN;change(Yan u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as<-;injection EO as<-.
split;[exact(proj2(Ybl _ _ _ _ Put))|].
split;[unfold YdI;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
assert(Apart:(tab+n2w 56)%w<>YbQ nodes idx(n2w 16)).
{ apply(Yzd tab nodes cap idx(n2w 16)56);[destruct R as(Lo&NR&OR);unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity]. }
assert(BackU:Yft u nodes idx 16 pos)by(unfold Yft;rewrite Other by congruence;exact Back).
split;[|exact(conj Root(conj Tree(conj Order BackU)))].
intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
Qed.
Lemma YbWh {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(YrL,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ YbWf t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5F entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
destruct(YbWe entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag&Order&Back).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
destruct(YbWg pre u tab keys nodes order pos idx size stride cap ret ltac:(apply Yat;[discriminate|exact T]) (YaS _ _ _)Ix ltac:(lia)Lay H Tag Order Back Tail)as(Out&All).
split;[change(globals u=globals s);rewrite Out;exact G|exact All].
Qed.
End Qs6.
Module QeW.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac Qs6.
Theorem YbWi {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yd7 s tab ->Ydh s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\ YbWf t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyQ entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Yms=Some(ValWord(n2w 1)))by(cbn[Yms eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Yms YrL panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrL,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydh st0 tab(n2w 0)idx cap stride)by(unfold Ydh,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdI st0 tab keys nodes order pos size stride cap)by(change(YdI z tab keys nodes order pos size stride cap);unfold YdI,Yan,Yj;rewrite Dom,Mem;exact Layout).
destruct(YbWh st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Globals&Result).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|exact Result].
Qed.
End QeW.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Definition YbWj(tab nodes i:word 64)off:=(tab+n2w 24)%w<>YbQ nodes i(n2w off).
Lemma YbWk {F} (entry:state 64 F)tab nodes key i off src v:YbWj tab nodes i off ->Ya entry(strlit "nodes")nodes ->Ya entry key i ->Ya entry src v ->Yaa1 entry tab(panLang.Store(YHD key(n2w off))(Var Local src)).
Proof.
intros Diff Nodes Index Value s t Loc Put;split;[exact(eq_trans(proj1(Ybl _ _ _ _ Put))Loc)|].
assert(N:Ya s(strlit "nodes")nodes)by(unfold Ya;rewrite Loc;exact Nodes).
assert(K:Ya s key i)by(unfold Ya;rewrite Loc;exact Index).
assert(V:eval s(Var Local src)=Some(ValWord v))by(cbn[eval];rewrite Loc;exact Value).
destruct(YbK _ _ _ _ _ _(YCo s _ _ _ _ N K)V Put)as(_&_&Other).
apply Other;exact Diff.
Qed.
Lemma YbWl {F} (entry:state 64 F)tab nodes key i off p:YbWj tab nodes i off ->Ya entry(strlit "nodes")nodes ->Ya entry key i ->Yaa1 entry tab(panLang.Store(YHD key(n2w off))(panLang.Load One p)).
Proof.
intros Diff Nodes Index s t Loc Put;split;[exact(eq_trans(proj1(Ybl _ _ _ _ Put))Loc)|].
unfold Yj;eapply YaXL;[apply(YCo s key nodes i);unfold Ya;rewrite Loc;assumption|exact Put|exact Diff].
Qed.
Definition YbWm tab nodes p g sibling:=YbWj tab nodes sibling 0/\YbWj tab nodes g 8/\YbWj tab nodes g 16/\YbWj tab nodes p 0.
Lemma YbWn {F} (entry:state 64 F)tab nodes p g sibling:YbWm tab nodes p g sibling ->Ya entry(strlit "nodes")nodes ->Ya entry(strlit "t")tab ->Ya entry(strlit "p")p ->Ya entry(strlit "g")g ->Ya entry(strlit "s")sibling ->Yaa1 entry tab YaYR.
Proof.
intros(S&G8&G16&P)Nodes T Parent Grand Sibling.
apply Yaa2;[eapply YbWk;[exact S|exact Nodes|exact Sibling|exact Grand]|].
apply Yaa2;[apply Yaa3|].
- eapply Yaa4;[frame_offsets|exact T|exact Sibling].
- apply Yaa3;eapply YbWk;[exact G8|exact Nodes|exact Grand|exact Sibling|exact G16|exact Nodes|exact Grand|exact Sibling].
- apply Yaa2;[eapply YbWl;[exact P|exact Nodes|exact Parent]|].
eapply Yaa4;[frame_offsets|exact T|exact Parent].
Qed.
End QaAq.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq.
Theorem YbWo {F} (s t:state 64 F)tab nodes leaf p g left right:YbWm tab nodes p g(if bool_decide(left=leaf)then right else left) ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->Yft s nodes leaf 0 p ->Yft s nodes p 0 g ->Yft s nodes p 8 left ->Yft s nodes p 16 right ->evaluate(YaY6,s)=(None,t) ->Yj t tab 24=Yj s tab 24.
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
{ apply(YbWn _ _ _ _ _ _ Safe);try(apply Yat;[discriminate|assumption]);apply YaS. }
destruct(C _ _ eq_refl R)as[_ Z];unfold Yj in*;rewrite<-Mz;exact Z.
- destruct(YbWn _ _ _ _ _ _ Safe B0 T0 P0 G0 S0 _ _ eq_refl R)as[_ Z].
unfold Yj in*;rewrite<-Mz;exact Z.
Qed.
Theorem YbWp {F} (s t:state 64 F)tab nodes leaf p g left right test val:YbWj tab nodes leaf 0 ->YbWm tab nodes p g(if bool_decide(left=leaf)then right else left) ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->Yft s nodes leaf 0 p ->Yft s nodes p 0 g ->Yft s nodes p 8 left ->Yft s nodes p 16 right ->eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=false ->evaluate(YaY0,s)=(Some(panSem.Return val),t) ->Yj t tab 24=Yj s tab 24.
Proof.
intros Leaf Safe T B L Mp Mg Ml Mr Guard No E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Guard in E;cbn[ValWord]in E;rewrite No in E.
destruct(evaluate(YaY6,s))as[[r|]u]eqn:Rep in E.
{ injection E as -> ->;exact(False_ind _(Yiq YaY6 eq_refl _ _ _ Rep)). }
pose proof(YbWo _ _ _ _ _ _ _ _ _ Safe T B L Mp Mg Ml Mr Rep)as Count.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Ybi(strlit "t")YaY6 eq_refl _ _ _ Rep Logic.I);exact T).
assert(Lu:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite(Ybi(strlit "leaf")YaY6 eq_refl _ _ _ Rep Logic.I);exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite(Ybi(strlit "nodes")YaY6 eq_refl _ _ _ Rep Logic.I);exact B).
unfold Yj;rewrite(YaY8 _ _ _ _ _ _ Tu Lu(YCo u _ _ _(n2w 0)Bu Lu)E).
- exact Count.
- exact Leaf.
- frame_offsets.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4.
Lemma YbWq {F} (s:state 64 F)tab idx:Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->Yan s tab 56 idx ->eval s YaY4=Some(ValWord(n2w 1)).
Proof.
intros T I[D R];change(eval s(Cmp Equal(Var Local(strlit "leaf")) (YeB 56))=Some(ValWord(n2w 1))).
cbn[eval];rewrite I,(Ydj s tab 56 idx T D R);cbn[ValWord word_cmp].
assert(Same:bool_decide(idx=idx)=true)by(apply bool_decide_spec;reflexivity);rewrite Same;reflexivity.
Qed.
Theorem YbWr {F} (s t:state 64 F)tab nodes idx free cap ret:Yvj tab nodes cap ->w2n idx<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")idx ->Yan s tab 56 idx ->Yan s tab 72 free ->evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->Yan t tab 56(n2w 0) /\ Yan t tab 72 idx/\
Yft t nodes idx 0 free/\
(forall addr,addr<>(tab+n2w 56)%w ->addr<>(tab+n2w 72)%w ->addr<>YbQ nodes idx(n2w 0) ->memory t addr=memory s addr).
Proof.
intros Sep Ix T B I Root Free Run.
pose proof(YbWq s tab idx T I Root)as Test.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Test in Run.
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(evaluate(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)),s))as[[r|]u]eqn:Clear in Run.
{ injection Run as -> ->;exfalso;exact(Yiq(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))eq_refl _ _ _ Clear). }
destruct(YbK s u _(panLang.Const(n2w 0))_(n2w 0) (Ybe s _ _(n2w 56)T)eq_refl Clear)as(_&RootU&OtherU).
destruct(YcO _ _ _ _ _ _ Run)as(v&Chain&Tail).
pose proof(proj1(Ybl _ _ _ _ Clear))as Lu.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "leaf")idx)by(unfold Ya;rewrite Lu;exact I).
assert(Du:memaddrs u=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Clear)).
assert(Fu:eval u(YeB 72)=Some(ValWord free)).
{ apply(Ydj u tab 72 free Tu);[rewrite Du;exact(proj1 Free)|unfold Yj;rewrite OtherU;[exact(proj2 Free)|frame_offsets]]. }
destruct(YbK _ _ _ _ _ _(YCo u _ _ _(n2w 0)Bu Iu)Fu Chain)as(_&Link&OtherV).
pose proof(proj1(Ybl _ _ _ _ Chain))as Lv.
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Iv:Ya v(strlit "leaf")idx)by(unfold Ya;rewrite Lv;exact Iu).
destruct(YcO _ _ _ _ _ _ Tail)as(z&Head&End).
destruct(YbK v z _(Var Local(strlit "leaf"))_ _(Ybe v _ _(n2w 72)Tv)Iv Head)as(_&New&OtherZ).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
assert(Dom:memaddrs z=memaddrs u)by(rewrite(proj1(evaluate_invariants _ _ _ _ Head)),(proj1(evaluate_invariants _ _ _ _ Chain));reflexivity).
assert(F56:(tab+n2w 56)%w<>YbQ nodes idx(n2w 0))by exact(Yzd tab nodes cap idx(n2w 0)56 Sep Ix ltac:(reflexivity)ltac:(reflexivity)).
assert(F72:(tab+n2w 72)%w<>YbQ nodes idx(n2w 0))by exact(Yzd tab nodes cap idx(n2w 0)72 Sep Ix ltac:(reflexivity)ltac:(reflexivity)).
split;[split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dom,Du;exact(proj1 Root)|change(memory z(tab+n2w 56)%w=panSem.Word(n2w 0));rewrite OtherZ,OtherV;[exact RootU|exact F56|frame_offsets]]|].
split;[split;[change(memaddrs z(tab+n2w 72)%w);rewrite Dom,Du;exact(proj1 Free)|exact New]|].
split;[change(memory z(YbQ nodes idx(n2w 0))=panSem.Word free);rewrite OtherZ by congruence;exact Link|].
intros addr A B' C;change(memory z addr=memory s addr);rewrite OtherZ,OtherV,OtherU by assumption;reflexivity.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4 QaAs.
Lemma YbWs {F} (s:state 64 F)pos:Ya s(strlit "pos")pos ->Ya s(strlit "count")pos ->evaluate(Y2Y,s)=(None,s).
Proof.
intros P C;rewrite evaluate_eqn;cbn[Y2Y YaXz site Yi guestFn_htab_del panLang.body evaluate_body eval].
rewrite P,C;cbn[ValWord word_cmp].
assert(Same:bool_decide(pos=pos)=true)by(apply bool_decide_spec;reflexivity);rewrite Same.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem YbWt {F} (s t:state 64 F)tab nodes idx free cap ret:Yvj tab nodes cap ->w2n idx<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")idx ->Ya s(strlit "pos")(n2w 0) ->Yan s tab 24(n2w 1) ->Yan s tab 56 idx ->Yan s tab 72 free ->evaluate(YaXz,s)=(Some(panSem.Return ret),t) ->Yan t tab 24(n2w 0) /\ Yan t tab 56(n2w 0) /\
Yan t tab 72 idx/\ Yft t nodes idx 0 free/\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>YbQ nodes idx(n2w 0) ->memory t a=memory s a).
Proof.
intros Sep Ix T B I P Count Root Free Run.
pose proof(Ydj s tab 24(n2w 1)T(proj1 Count) (proj2 Count))as Read.
rewrite YaY2 in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&V&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V;rewrite Read in V;change(Some(ValWord(n2w 0))=Some v)in V;injection V as<-.
set(start:=set_var(strlit "count")(ValWord(n2w 0))s)in*.
assert(C:Ya start(strlit "count")(n2w 0))by apply YaS.
assert(Ts:Ya start(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(YbWs start(n2w 0)ltac:(apply Yat;[discriminate|exact P])C)in Rest.
destruct(YcO _ _ _ _ _ _ Rest)as(u&Put&Repair).
destruct(YbK start u _(Var Local(strlit "count"))_ _(Ybe _ _ _(n2w 24)Ts)C Put)as(_&New&Frame).
pose proof(proj1(Ybl _ _ _ _ Put))as L.
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as D.
assert(R:Yan u tab 56 idx)by(split;[rewrite D;exact(proj1 Root)|unfold Yj;rewrite Frame by frame_offsets;exact(proj2 Root)]).
assert(F0:Yan u tab 72 free)by(split;[rewrite D;exact(proj1 Free)|unfold Yj;rewrite Frame by frame_offsets;exact(proj2 Free)]).
destruct(YbWr u last tab nodes idx free cap ret Sep Ix ltac:(unfold Ya;rewrite L;exact Ts)ltac:(unfold Ya;rewrite L;apply Yat;[discriminate|exact B])ltac:(unfold Ya;rewrite L;apply Yat;[discriminate|exact I])R F0 Repair)as(Zero&Head&Link&Other).
split;[split;[change(memaddrs last(tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),D;exact(proj1 Count)|]|split;[exact Zero|split;[exact Head|split;[exact Link|]]]].
- change(memory last(tab+n2w 24)%w=panSem.Word(n2w 0));rewrite Other;[exact New|frame_offsets|frame_offsets|exact(YaYA tab nodes cap idx(n2w 0)Sep Ix ltac:(reflexivity))].
- intros a A B' C' N;change(memory last a=memory s a);rewrite Other,Frame by assumption;reflexivity.
Qed.
End QaAt.
Module QaAu.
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
Import Qec QgZ Qos QAQ Qeo Qbc Q4I QIp Qa1 Ql2 QbM Qgu Qa34 QcJ.
Lemma YbWu {F} (s t:state 64 F)key:key<>strlit "b" ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Diff E.
let p:=eval cbv[leaf_body Yi guestFn_htab_find_leaf panLang.body]in leaf_body in change leaf_body with p in E.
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
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(Yiq q eq_refl _ _ _ R)end.
Qed.
Lemma YbWv {F} (s t:state 64 F)nodes bits live tag i:Yq8 s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->evaluate(YAw,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf.
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YAw with(While(YBM(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YBM(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yk8 res=true ->exists child,live child/\ Ya u(strlit "n")child/\
Yq8 u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YaYZ(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;split;[assumption|split;[apply YaS|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWu _ _(strlit "n")ltac:(discriminate)E);exact I|exact Live].
Qed.
Import QgQ QZv QcQ Qay QaY QaH.
Theorem YbWw {F} (s t:state 64 F)tab bytes nodes root live tag ret:Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yq8 s nodes(bytes*n2w 8)%w live tag ->live root ->evaluate(Yi guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->exists i,ret=ValWord i/\ live i.
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite(Ydj s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydj one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydj two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydv YAw(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y84(strlit "t")YAw eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YbWv entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf&L&Valid).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QaAu.
Module QaAv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4 QaAs QaAt QaAu QgZ Qac.
Lemma YbWx {F} g p(s t:state 64 F):evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[v]| | ]|];try discriminate E;destruct(negb _)in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;exact E.
Qed.
Theorem YbWy {F} (s t:state 64 F)tab nodes root bytes pos:code s=Yh ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yq8 s nodes(bytes*n2w 8)%w(fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->Yft s nodes root 16 pos ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists(entry fin:state 64 F),Yl entry=Yl s/\ Yl fin=Yl t/\
Ya entry(strlit "t")tab/\Ya entry(strlit "leaf")root/\Ya entry(strlit "nodes")nodes/\
Ya entry(strlit "pos")pos/\evaluate(YaXz,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Pos Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in*end.
destruct(YbWw findst z tab bytes nodes root(fun i=>i=root) (fun _=>(bytes*n2w 8)%w)val eq_refl Len Ns Root Tree eq_refl Call)as(i& -> & ->).
pose proof(YyQ findst z _ Code Call)as F1.
apply YbWx in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys&last3&_&K& ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in*end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")root)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ K)as(args&body&env&shape&result&cmp&out&_&Look&Compare&Body& ->).
assert(Fn2:FLOOKUP Yh(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yi guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in*end.
pose proof(Y09 cmpentry cmp _ Ck Compare)as F2.
apply YbWx in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in*end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yat;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")root)by(apply Yat;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&last&Read&More& ->).
change(eval compared(YeB 40)=Some ptr)in Read.
assert(Ptr:Yan compared tab 40 nodes)by(unfold Yan,Yj;rewrite Mem,Dom;exact Ns).
rewrite(Ydj _ _ _ _ Tc(proj1 Ptr) (proj2 Ptr))in Read;injection Read as<-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared)in*.
destruct(returned_decl _ _ _ _ _ _ _ More)as(p&fin&ReadPosition&Final& ->).
assert(Ip:Ya pre(strlit "leaf")root)by(apply Yat;[discriminate|exact Ic]).
assert(P:Yft pre nodes root 16 pos)by(unfold Yft;change(memory pre)with(memory compared);rewrite Mem;exact Pos).
destruct p as[[w]| | ];[| |];pose proof(YaYT pre(strlit "leaf")nodes root 16 pos _(YaS _ _ _)Ip P ReadPosition)as Eq;try discriminate Eq.
injection Eq as ->.
exists(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Fr|split;[reflexivity|]].
split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Tc]]|split;[apply Yat;[discriminate|exact Ip]|split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|exact Final]]]].
Qed.
End QaAv.
Module QSp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4 QaAs QaAt QaAu QgZ Qac QaAv.
Theorem YbWz {F} (s t:state 64 F)tab nodes root bytes free cap:code s=Yh ->Ya s(strlit "t")tab ->Yvj tab nodes cap ->w2n root<=cap ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yan s tab 24(n2w 1) ->Yan s tab 72 free ->Yq8 s nodes(bytes*n2w 8)%w(fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->Yft s nodes root 16(n2w 0) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yan t tab 24(n2w 0) /\Yan t tab 56(n2w 0) /\Yan t tab 72 root/\
Yft t nodes root 0 free/\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>YbQ nodes root(n2w 0) ->memory t a=memory s a).
Proof.
intros Code T Sep Ix Len Ns Root Count Free O Pos Run.
destruct(YbWy s t tab nodes root bytes(n2w 0)Code T Len Ns Root O Pos Run)as(entry&fin&FE&FT&Te&Le&Ne&Pe&Stage).
pose proof(f_equal(@memory 64 F)FE:memory entry=memory s)as ME.
pose proof(f_equal(@memaddrs 64 F)FE:memaddrs entry=memaddrs s)as DE.
pose proof(f_equal(@memory 64 F)FT:memory fin=memory t)as MT.
pose proof(f_equal(@memaddrs 64 F)FT:memaddrs fin=memaddrs t)as DT.
assert(At:forall off w,Yan s tab off w ->Yan entry tab off w)by(unfold Yan,Yj;intros;rewrite ME,DE;assumption).
pose proof(YbWt entry fin tab nodes root free cap _ Sep Ix Te Ne Le Pe(At _ _ Count) (At _ _ Root) (At _ _ Free)Stage)as Removed.
unfold Yan,Yft,Yj in*;rewrite MT,DT,ME in Removed;exact Removed.
Qed.
End QSp.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4 QaAs Qef QaAt.
Definition YbX0 key:exp 64:=Op Add[Var Local(strlit "order");Panop Mul[Var Local key;panLang.Const(n2w 8)]].
Lemma YbX1 {F} (s:state 64 F)order key i:Ya s(strlit "order")order ->Ya s key i ->eval s(YbX0 key)=Some(ValWord(Yfq order i)).
Proof.
intros O I;cbn[YbX0 eval extra.OPT_MMAP];rewrite O,I;change(Some(ValWord(order+((i*n2w 8)+n2w 0))%w)=Some(ValWord(Yfq order i)));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition YbX2:=match Y2Y with If _(Dec _ _ _(Dec _ _ _ p))_=>p|_=>panLang.Skip end.
Definition YbX3:=Dec(strlit "moved")One(panLang.Load One(YbX0(strlit "count")))YbX2.
Definition YbX4:=Dec(strlit "order")One(YeB 48)YbX3.
Lemma YbX5:Y2Y=If(Cmp NotEqual(Var Local(strlit "pos"))(Var Local(strlit "count")))YbX4 panLang.Skip.
Proof. reflexivity. Qed.
Lemma YbX6 {F} (s t:state 64 F)tab nodes order pos last moved:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "count")last ->Yan s tab 48 order ->memory s(Yfq order last)=panSem.Word moved ->evaluate(Y2Y,s)=(None,t) ->forall addr,(addr<>Yfq order pos ->addr<>YbQ nodes moved(n2w 16) ->memory t addr=memory s addr) /\
(memory t addr=memory s addr \/memory t addr=panSem.Word pos \/memory t addr=panSem.Word moved).
Proof.
intros T B P C[D Ord]Old Run cell.
destruct(decide(pos=last))as[->|Ne].
{ rewrite(YbWs s last P C)in Run;injection Run as<-;auto. }
rewrite YbX5,evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite P,C in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(YbX4,s)=(None,t))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(ptr&fin&Read&Next& ->).
change(eval s(YeB 48)=Some ptr)in Read;rewrite(Ydj _ _ _ _ T D Ord)in Read;injection Read as<-.
set(one:=set_var(strlit "order")(ValWord order)s)in*.
destruct(YdV _ _ _ _ _ _ Next)as(v&out&Read&Stores& ->).
assert(Co:Ya one(strlit "count")last)by(apply Yat;[discriminate|exact C]).
change(eval one(panLang.Load One(YbX0(strlit "count")))=Some v)in Read.
cbn[eval]in Read;rewrite(YbX1 one order _ last(YaS _ _ _)Co)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
change(memory one)with(memory s)in Read;rewrite Old in Read;injection Read as<-.
set(two:=set_var(strlit "moved")(ValWord moved)one)in*.
assert(O:Ya two(strlit "order")order)by(apply Yat;[discriminate|apply YaS]).
assert(P2:Ya two(strlit "pos")pos)by(repeat(apply Yat;[discriminate|]);exact P).
assert(B2:Ya two(strlit "nodes")nodes)by(repeat(apply Yat;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn[YbX2 Y2Y YaXz site Yi guestFn_htab_del panLang.body evaluate_body]in Stores;rewrite fix_clock_evaluate in Stores.
change(set_var(strlit "moved")(Val(Word moved))one)with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two))as[[rr|]u]eqn:First in Stores end;try discriminate Stores.
destruct(YbK two u _(Var Local(strlit "moved"))_ _(YbX1 two order _ pos O P2) (YaS _ _ _)First)as(_&Written&Rest).
pose proof(proj1(Ybl _ _ _ _ First))as L.
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite L;exact B2).
assert(Mu:Ya u(strlit "moved")moved)by(unfold Ya;rewrite L;exact(YaS one _ _)).
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite L;exact P2).
destruct(YbK u out _(Var Local(strlit "pos"))_ _(YCo u _ _ _(n2w 16)Bu Mu)Pu Stores)as(_&Second&Frame).
split;[intros A B';change(memory out cell=memory s cell);rewrite Frame,Rest by assumption;reflexivity|].
change(memory out cell=memory s cell \/memory out cell=Word pos \/memory out cell=Word moved).
destruct(decide(cell=YbQ nodes moved(n2w 16)))as[->|Other];[auto|rewrite Frame by exact Other].
destruct(decide(cell=Yfq order pos))as[->|Diff];[auto|rewrite Rest by exact Diff;left;reflexivity].
Qed.
End QaAw.
Module Qjl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr.
Definition Ykl {F} (s:state 64 F)nodes i off:word 64:=match memory s(YbQ nodes i(n2w off))with Word w=>w end.
Lemma YbX7 {F} (s:state 64 F)nodes i off:Yft s nodes i off(Ykl s nodes i off).
Proof. unfold Yft,Ykl;destruct(memory s _);reflexivity. Qed.
Definition YbX8(tab nodes i:word 64)off:=bool_decide((tab+n2w 24)%w<>YbQ nodes i(n2w off)).
Definition YbX9 {F} (s:state 64 F)tab nodes leaf(test:word 64):bool:=YbX8 tab nodes leaf 0&&
(negb(bool_decide(test=n2w 0)) ||let p:=Ykl s nodes leaf 0 in let g:=Ykl s nodes p 0 in
let l:=Ykl s nodes p 8 in let sib:=if bool_decide(l=leaf)then Ykl s nodes p 16 else l in
YbX8 tab nodes sib 0&&YbX8 tab nodes g 8&&YbX8 tab nodes g 16&&YbX8 tab nodes p 0).
Lemma YbXA {F} (s t:state 64 F)tab nodes leaf test v:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->eval s YaY4=Some(ValWord test) ->YbX9 s tab nodes leaf test=true ->evaluate(YaY0,s)=(Some(panSem.Return v),t) ->Yj t tab 24=Yj s tab 24.
Proof.
intros T B L G Safe Run;unfold YbX9 in Safe;apply Bool.andb_true_iff in Safe as[Leaf Other].
unfold YbX8 in Leaf;apply bool_decide_spec in Leaf.
destruct(negb(bool_decide(test=n2w 0)))eqn:D.
- exact(YaY9 s t tab leaf _ test v T L(YCo s _ _ _(n2w 0)B L)Leaf G D Run).
- cbn[orb]in Other.
eapply YbWp;[exact Leaf| |exact T|exact B|exact L|apply YbX7|apply YbX7|apply YbX7|apply YbX7|exact G|exact D|exact Run].
repeat rewrite Bool.andb_true_iff in Other;unfold YbX8 in Other;repeat rewrite bool_decide_spec in Other.
unfold YbWm;tauto.
Qed.
End Qjl.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 Qjl QaAq.
Lemma YbXB tab nodes cap i off:Yvj tab nodes cap ->w2n i<=cap ->off<32 ->YbX8 tab nodes i off=true.
Proof.
intros Sep I O;apply bool_decide_spec;apply(YaYA tab nodes cap);[exact Sep|exact I|].
rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia].
Qed.
Theorem YbXC {F} (s:state 64 F)tab nodes leaf test cap:Yvj tab nodes cap ->w2n leaf<=cap ->
(test=n2w 0 ->let p:=Ykl s nodes leaf 0 in let g:=Ykl s nodes p 0 in
let l:=Ykl s nodes p 8 in let sib:=if bool_decide(l=leaf)then Ykl s nodes p 16 else l in
w2n p<=cap/\w2n g<=cap/\w2n sib<=cap) ->YbX9 s tab nodes leaf test=true.
Proof.
intros Sep Leaf Bounds;unfold YbX9;apply Bool.andb_true_iff;split;[apply(YbXB _ _ cap);[exact Sep|exact Leaf|lia]|].
destruct(bool_decide(test=n2w 0))eqn:E;[apply bool_decide_spec in E|reflexivity].
cbn[negb orb];destruct(Bounds E)as(P&G&S).
repeat rewrite Bool.andb_true_iff;repeat split;apply(YbXB _ _ cap);assumption||lia.
Qed.
End QaAx.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 Qjl.
Definition YbXD:=match YaY0 with Seq p _=>p|_=>panLang.Skip end.
Lemma YbXE {F} (s t:state 64 F)v:evaluate(YaY0,s)=(Some(panSem.Return v),t) ->exists nodes leaf test,Ya s(strlit "nodes")nodes/\Ya s(strlit "leaf")leaf/\eval s YaY4=Some(ValWord test).
Proof.
intros Run;change(evaluate(Seq YbXD YaY7,s)=(Some(panSem.Return v),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YbXD,s))as[[out|]u]eqn:C in Run.
{ injection Run as -> <-;exfalso;exact(Yiq YbXD eq_refl _ _ _ C). }
assert(G:exists w,eval s YaY4=Some(ValWord w)).
{ change(evaluate(If YaY4(panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))YaY6,s)=(None,u))in C.
rewrite(evaluate_eqn(If _ _ _))in C;cbn[evaluate_body]in C.
destruct(eval s YaY4)as[[[w]| | ]|]eqn:G;try discriminate C;exists w;reflexivity. }
destruct G as[test G];destruct(YcO _ _ _ _ _ _ Run)as(x&Store&_).
assert(Inputs:exists nodes leaf,Ya u(strlit "nodes")nodes/\Ya u(strlit "leaf")leaf).
{ change(evaluate(panLang.Store(YHD(strlit "leaf")(n2w 0))(YeB 72),u)=(None,x))in Store.
rewrite evaluate_eqn in Store;cbn[evaluate_body YHD eval extra.OPT_MMAP]in Store.
destruct(FLOOKUP(locals u)(strlit "nodes"))as[[[nodes]| | ]|]eqn:N;destruct(FLOOKUP(locals u)(strlit "leaf"))as[[[leaf]| | ]|]eqn:L;try discriminate Store.
exists nodes,leaf;auto. }
destruct Inputs as(nodes&leaf&N&L);exists nodes,leaf,test;split;[|split;[|exact G]];unfold Ya in*;[rewrite<-(Ybi(strlit "nodes")YbXD eq_refl s u None C I)|rewrite<-(Ybi(strlit "leaf")YbXD eq_refl s u None C I)];assumption.
Qed.
End QaAy.
Module Qk0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4 QaAs Qef QaAt Qad QaAw QaAx Qjl.
Lemma YMW(order pos:word 64)cap:w2n order+(cap+1)*8<=w2n Yz ->w2n pos<=cap ->w2n(Yfq order pos)=w2n order+w2n pos*8.
Proof.
intros Room Ix;change(w2n order+(cap+1)*8<=2952790016)in Room.
unfold Yfq,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YbXF tab nodes order cap i moved pos off:Yl5 tab nodes order cap ->w2n i<=cap ->w2n moved<=cap ->w2n pos<=cap ->off<32 ->YbQ nodes i(n2w off)<>Yfq order pos/\
(off<>16 ->YbQ nodes i(n2w off)<>YbQ nodes moved(n2w 16)).
Proof.
intros(Lo&NR&OR)Ix M P O.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(YbQ nodes i(n2w off))=w2n nodes+w2n i*32+off)by(rewrite(Yri nodes i(n2w off)cap Fit Ix ltac:(lia)),Of;reflexivity).
split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite A,(YMW order pos cap OR P)in Eq;lia.
- intros Ne Eq;apply(f_equal w2n)in Eq;rewrite A,(Yri nodes moved(n2w 16)cap Fit M ltac:(reflexivity))in Eq.
change(w2n(n2w 16:word 64))with 16 in Eq;destruct(N.lt_trichotomy(w2n i) (w2n moved))as[Less|[Same|More]];lia.
Qed.
Definition YbXG {F} (s:state 64 F)nodes leaf cap:=let p:=Ykl s nodes leaf 0 in let g:=Ykl s nodes p 0 in let l:=Ykl s nodes p 8 in
let sib:=if bool_decide(l=leaf)then Ykl s nodes p 16 else l in
w2n p<=cap/\ w2n g<=cap/\ w2n sib<=cap.
Theorem YbXH {F} (s t:state 64 F)tab nodes order pos last moved leaf cap:Yl5 tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "count")last ->Yan s tab 48 order ->memory s(Yfq order last)=panSem.Word moved ->YbXG s nodes leaf cap ->evaluate(Y2Y,s)=(None,t) ->YbXG t nodes leaf cap.
Proof.
intros R P M I T B L C Ord Last Old Run.
pose proof(YbX6 s t tab nodes order pos last moved T B L C Ord Last Run)as Changed.
assert(Same:forall i off,w2n i<=cap ->off<32 ->off<>16 ->Ykl t nodes i off=Ykl s nodes i off).
{ intros i off Ix Small Ne;destruct(YbXF _ _ _ _ _ _ _ _ R Ix M P Small)as(A&D).
unfold Ykl;rewrite(proj1(Changed _)A(D Ne));reflexivity. }
unfold YbXG in*;cbv zeta in*.
rewrite(Same leaf 0 I ltac:(reflexivity)ltac:(discriminate)).
set(p:=Ykl s nodes leaf 0)in*;destruct Old as(Parent&Grand&Sibling).
rewrite(Same p 0 Parent ltac:(reflexivity)ltac:(discriminate)),(Same p 8 Parent ltac:(reflexivity)ltac:(discriminate)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(Ykl s nodes p 8=leaf));[|exact Sibling].
destruct(proj2(Changed(YbQ nodes p(n2w 16))))as[Eq|[Eq|Eq]];unfold Ykl in*;rewrite Eq;assumption.
Qed.
End Qk0.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Fixpoint bounded_write_block(keys:list mlstring)(p:prog 64):bool:=match p with Seq a b|If _ a b=>bounded_write_block keys a&&bounded_write_block keys b|panLang.Store _(Var Local k)=>List.existsb(fun x=>bool_decide(k=x))keys|panLang.Return _|panLang.Skip=>true|_=>false end.
End QaAz.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAr Qae QaH Qos Qx4 QaAs Qef QaAt Qad QaAw QaAx Qjl QaAy Qk0 QaAz QaAq.
Theorem YbXI {F} (s t:state 64 F)tab nodes order pos current moved leaf root cap ret:Yl5 tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->Ya s(strlit "pos")pos ->Yan s tab 48 order ->Yan s tab 56 root ->Yan s tab 24 current ->memory s(Yfq order(current-n2w 1)%w)=panSem.Word moved ->
(leaf<>root ->YbXG s nodes leaf cap) ->evaluate(YaXz,s)=(Some(panSem.Return ret),t) ->Yan t tab 24(current-n2w 1)%w.
Proof.
intros R P M I T B L Pos Ord Root Count Last Bounds Run.
pose proof R as(Lo&NR&OR).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
pose proof(Ydj s tab 24 current T(proj1 Count) (proj2 Count))as Read.
rewrite YaY2 in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&V&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V;rewrite Read in V;injection V as<-.
set(last:=(current-n2w 1)%w)in*;set(start:=set_var(strlit "count")(ValWord last)s)in*.
assert(Ts:Ya start(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bs:Ya start(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(Ps:Ya start(strlit "pos")pos)by(apply Yat;[discriminate|exact Pos]).
assert(Cs:Ya start(strlit "count")last)by apply YaS.
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y2Y,start))as[[r|]u]eqn:Sh in Rest.
{ injection Rest as -> ->;exfalso;exact(Yiq Y2Y eq_refl _ _ _ Sh). }
assert(Kept:forall k w,Ya start k w ->framed k Y2Y=true ->Ya u k w).
{ intros k w H Safe;unfold Ya;rewrite(Ybi k Y2Y Safe _ _ _ Sh Logic.I);exact H. }
assert(Tu:Ya u(strlit "t")tab)by exact(Kept _ _ Ts eq_refl).
destruct(YcO _ _ _ _ _ _ Rest)as(z&Put&Repair).
destruct(YbK u z _(Var Local(strlit "count"))_ _(Ybe u _ _(n2w 24)Tu) (Kept _ _ Cs eq_refl)Put)as(_&Written&Other).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Loc;exact Tu).
assert(Bz:Ya z(strlit "nodes")nodes)by(unfold Ya;rewrite Loc;exact(Kept _ _ Bs eq_refl)).
assert(Lz:Ya z(strlit "leaf")leaf)by(unfold Ya;rewrite Loc;exact(Kept(strlit "leaf")leaf ltac:(apply Yat;[discriminate|exact L])eq_refl)).
assert(Dz:memaddrs z=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Sh));reflexivity).
assert(Rz:Yan z tab 56 root).
{ split;[rewrite Dz;exact(proj1 Root)|unfold Yj;rewrite Other by frame_offsets].
rewrite(proj1(YbX6 start u tab nodes order pos last moved Ts Bs Ps Cs Ord Last Sh _)).
- exact(proj2 Root).
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW order pos cap OR P)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64))with 56 in Eq;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt order);rewrite N.mod_small in Eq by lia;lia.
- exact(Yzd tab nodes cap moved(n2w 16)56 Sep M ltac:(reflexivity)ltac:(reflexivity)). }
destruct(YbXE z fin ret Repair)as(bn&id&test&BB&LL&G).
unfold Ya in BB,LL;rewrite Bz in BB;rewrite Lz in LL;injection BB as<-;injection LL as<-.
assert(Safe:YbX9 z tab nodes leaf test=true).
{ apply(YbXC z tab nodes leaf test cap Sep I);intro Zero.
assert(Ne:leaf<>root)by(intros<-;rewrite(YbWq z tab leaf Tz Lz Rz)in G;rewrite Zero in G;discriminate).
pose proof(YbXH start u tab nodes order pos last moved leaf cap R P M I Ts Bs Ps Cs Ord Last(Bounds Ne)Sh)as Old.
assert(K:forall i off,w2n i<=cap ->off<32 ->Ykl z nodes i off=Ykl u nodes i off).
{ intros i off Ix Small;unfold Ykl;rewrite Other;[reflexivity|intro Eq;pose proof(YbXB tab nodes cap i off Sep Ix Small)as H;unfold YbX8 in H;apply bool_decide_spec in H;congruence]. }
change(YbXG z nodes leaf cap);unfold YbXG in*;cbv zeta in*.
rewrite(K leaf 0 I ltac:(reflexivity));set(p:=Ykl u nodes leaf 0)in*.
destruct Old as(Bound&GBound&SBound);rewrite(K p 0 Bound ltac:(reflexivity)),(K p 8 Bound ltac:(reflexivity)),(K p 16 Bound ltac:(reflexivity));auto. }
split;[change(memaddrs fin(tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),Dz;exact(proj1 Count)|].
change(Yj fin tab 24=Word last);rewrite(YbXA z fin tab nodes leaf test ret Tz Bz Lz G Safe Repair);exact Written.
Qed.
End QaB0.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QgZ Qos QAQ Qeo Qbc Q4I QIp Qa1 Ql2 QbM Qgu Qa34 QcJ.
Import QaAu.
Lemma YbXJ {F} (s t:state 64 F)nodes i bits b:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->YkP s nodes i 24 b ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->b=bits.
Proof.
intros B I Bits(Val&Dom)E.
pose proof(YaYY s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yi,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YHD in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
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
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(Yiq q eq_refl _ _ _ Body)end.
Qed.
Lemma YbXK {F} (s t:state 64 F)nodes bits live tag i:Yq8 s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->live i ->evaluate(YAw,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\ live leaf/\ (leaf=n2w 0 \/tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->O B K I Live Run.
change YAw with(While(YBM(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YBM eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yk8 res=true ->exists child,live child/\ Ya u(strlit "n")child/\
Yq8 u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag&_&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(YaYZ(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff&_);contradiction.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YaYZ(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child end;split;[assumption|split;[apply YaS|split;[exact O|split;apply Yat;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&Valid&J&O' &B' &K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbWu _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YbXJ(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
Import QgQ QZv QcQ Qay QaY QaH.
Theorem YbXL {F} (s t:state 64 F)tab bytes nodes root live tag ret:Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yq8 s nodes(bytes*n2w 8)%w live tag ->live root ->evaluate(Yi guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->exists i,ret=ValWord i/\ live i/\ (i=n2w 0 \/tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite(Ydj s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydj one tab 40 nodes ltac:(apply Yat;[discriminate|exact T])D40 H40)in Read;injection Read as<-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydj two tab 56 root ltac:(repeat(apply Yat;[discriminate|]);exact T)D56 H56)in Read;injection Read as<-.
set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(Ydv YAw(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y84(strlit "t")YAw eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YbXK entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf&L&Valid&Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QRf.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAq QaAr Qae QaH Qos Qx4 QaAs QaAt QaAu QgZ Qac QaAv QRf Qjl.
Theorem YbXM {F} (s t:state 64 F)tab nodes root bytes live tag:code s=Yh ->Ya s(strlit "t")tab ->Yan s tab 0 bytes ->Yan s tab 40 nodes ->Yan s tab 56 root ->Yq8 s nodes(bytes*n2w 8)%w live tag ->live root ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists leaf(entry fin:state 64 F),live leaf/\ leaf<>n2w 0/\ tag leaf=(bytes*n2w 8)%w/\ Yl entry=Yl s/\ Yl fin=Yl t/\
Ya entry(strlit "t")tab/\Ya entry(strlit "leaf")leaf/\Ya entry(strlit "nodes")nodes/\
Ya entry(strlit "pos")(Ykl s nodes leaf 16) /\evaluate(YaXz,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Live Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybb _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in*end.
destruct(YbXL findst z tab bytes nodes root live tag val eq_refl Len Ns Root Tree Live Call)as(i& -> &Valid&Terminal).
pose proof(YyQ findst z _ Code Call)as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st)in Tail end.
assert(ReadZero:Ya checked(strlit "leaf")(n2w 0))by apply YaS.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval]in Tail;rewrite ReadZero in Tail;cbn[ValWord word_cmp]in Tail.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;destruct(_<=?_)in Tail;discriminate Tail. }
destruct Terminal as[Z|Terminal];[contradiction|].
apply YbWx in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys&last3&_&K& ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in*end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")i)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ K)as(args&body&env&shape&result&cmp&out&_&Look&Compare&Body& ->).
assert(Fn2:FLOOKUP Yh(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yi guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in*end.
pose proof(Y09 cmpentry cmp _ Ck Compare)as F2.
apply YbWx in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in*end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yat;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")i)by(apply Yat;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&last&Read&More& ->).
change(eval compared(YeB 40)=Some ptr)in Read.
assert(Ptr:Yan compared tab 40 nodes)by(unfold Yan,Yj;rewrite Mem,Dom;exact Ns).
rewrite(Ydj _ _ _ _ Tc(proj1 Ptr) (proj2 Ptr))in Read;injection Read as<-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared)in*.
destruct(returned_decl _ _ _ _ _ _ _ More)as(p&fin&ReadPosition&Final& ->).
assert(Ip:Ya pre(strlit "leaf")i)by(apply Yat;[discriminate|exact Ic]).
set(pos:=Ykl s nodes i 16).
assert(P:Yft pre nodes i 16 pos)by(unfold Yft;change(memory pre)with(memory compared);rewrite Mem;apply YbX7).
destruct p as[[w]| | ];[| |];pose proof(YaYT pre(strlit "leaf")nodes i 16 pos _(YaS _ _ _)Ip P ReadPosition)as Eq;try discriminate Eq.
injection Eq as ->.
exists i,(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Valid|split;[exact Nonzero|split;[exact Terminal|]]];split;[exact Fr|split;[reflexivity|]].
split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Tc]]|split;[apply Yat;[discriminate|exact Ip]|split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|exact Final]]]].
Qed.
End QaB1.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAr Qae QaH Qos Qx4 QaAs Qef QaAt Qad QaAw QaAx Qjl QaAy Qk0 QaAz QaAq QaB0 QaB1 QgZ.
Definition YbXN {F} (s:state 64 F)tab current:Prop:=exists nodes order root bytes cap live tag moved,Yl5 tab nodes order cap/\ Yan s tab 0 bytes/\Yan s tab 40 nodes/\
Yan s tab 48 order/\Yan s tab 56 root/\
memory s(Yfq order(current-n2w 1)%w)=panSem.Word moved/\w2n moved<=cap/\
live root/\Yq8 s nodes(bytes*n2w 8)%w live tag/\
forall leaf,live leaf ->leaf<>n2w 0 ->tag leaf=(bytes*n2w 8)%w ->w2n leaf<=cap/\ w2n(Ykl s nodes leaf 16)<=cap/\ (leaf<>root ->YbXG s nodes leaf cap).
Lemma YbXO {F} (s t:state 64 F)tab current:memory t=memory s ->memaddrs t=memaddrs s ->YbXN s tab current ->YbXN t tab current.
Proof.
intros M D;unfold YbXN,Yan,Yj,Yq8,YkP,Yft,YbXG,Ykl;rewrite M,D;auto.
Qed.
Theorem YbXP {F} (s t:state 64 F)tab current:code s=Yh ->Ya s(strlit "t")tab ->Yan s tab 24 current ->YbXN s tab current ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yan t tab 24(current-n2w 1)%w.
Proof.
intros Code T Count(nodes&order&root&bytes&cap&live&tag&moved&R&Len&Ns&Ord&Root&Last&M&Live&O&Indices)Run.
destruct(YbXM s t tab nodes root bytes live tag Code T Len Ns Root O Live Run)as(leaf&entry&fin&Valid&NZ&Terminal&Fe&Ft&Te&Le&Ne&Pe&Stage).
destruct(Indices leaf Valid NZ Terminal)as(I&P&Links).
pose proof(f_equal(@memory 64 F)Fe:memory entry=memory s)as Mem.
pose proof(f_equal(@memaddrs 64 F)Fe:memaddrs entry=memaddrs s)as Dom.
assert(Slot:forall off value,Yan s tab off value ->Yan entry tab off value)by(unfold Yan,Yj;intros;rewrite Mem,Dom;assumption).
pose proof(YbXI entry fin tab nodes order(Ykl s nodes leaf 16)current moved leaf root cap _
R P M I Te Ne Le Pe(Slot _ _ Ord) (Slot _ _ Root) (Slot _ _ Count)ltac:(rewrite Mem;exact Last)ltac:(unfold YbXG,Ykl in*;rewrite Mem;exact Links)Stage)as Result.
unfold Yan,Yj in Result;rewrite(f_equal(@memory 64 F)Ft:memory fin=memory t),(f_equal(@memaddrs 64 F)Ft:memaddrs fin=memaddrs t)in Result;exact Result.
Qed.
End QaB2.
Module QjQ.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 QaB2 Qk0 Qjl QaAl.
Definition YI3 {F} (s:state 64 F)nodes root bits cap live tag:=Yq8 s nodes bits live tag/\live root/\(forall i,live i ->w2n i<=cap) /\
forall i,live i ->tag i=bits ->w2n(Ykl s nodes i 16)<=cap/\
(i<>root ->let p:=Ykl s nodes i 0 in live p/\tag p<>bits/\w2n(Ykl s nodes p 0)<=cap).
Lemma YbXQ {F} (s:state 64 F)nodes root bits cap live tag leaf:YI3 s nodes root bits cap live tag ->live leaf ->tag leaf=bits ->leaf<>root ->YbXG s nodes leaf cap.
Proof.
intros(O&_&B&Parents)L Leaf Diff;destruct(Parents leaf L Leaf)as(_&P).
destruct(P Diff)as(V&Internal&Grand).
set(p:=Ykl s nodes leaf 0)in*;destruct(O p V)as(_&_&Edges).
destruct(Edges Internal)as(l&h& (Left&_) & (Right&_) &VL&VH&_).
unfold YbXG;fold p;split;[exact(B _ V)|split;[exact Grand|]].
unfold Ykl,Yft in*;rewrite Left;destruct(bool_decide(l=leaf));[rewrite Right;exact(B _ VH)|exact(B _ VL)].
Qed.
Definition YCR {F} (s:state 64 F)tab nodes order root bytes current cap live tag:=Yl5 tab nodes order cap/\w2n current<=cap/\
Yan s tab 0 bytes/\Yan s tab 24 current/\Yan s tab 40 nodes/\
Yan s tab 48 order/\Yan s tab 56 root/\
YI3 s nodes root(bytes*n2w 8)%w cap live tag/\
forall j,w2n j<w2n current ->exists i,memory s(Yfq order j)=Word i/\ live i.
Theorem YbXR {F} (s:state 64 F)tab nodes order root bytes current cap live tag:0<w2n current ->YCR s tab nodes order root bytes current cap live tag ->YbXN s tab current.
Proof.
intros Pos(R&C&Len&Count&N&Ord&Root&Tree&Index).
pose proof Tree as(O&V&B&Leaf).
destruct(Index(current-n2w 1)%w ltac:(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1<w2n current);lia))as(moved&Last&Valid).
exists nodes,order,root,bytes,cap,live,tag,moved.
split;[exact R|split;[exact Len|split;[exact N|split;[exact Ord|split;[exact Root|]]]]].
split;[exact Last|split;[exact(B _ Valid)|split;[exact V|split;[exact O|]]]].
intros i Li NZ Tag;split;[exact(B _ Li)|split;[exact(proj1(Leaf _ Li Tag))|apply(YbXQ _ _ _ _ _ _ _ _ Tree Li Tag)]].
Qed.
End QjQ.
Module Q3n.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QPu QLC QuW QdI QcQ Qou Qac QSs QRW QSF Qv2 QSG QyO QLR.
Import Parameters.
Import Qgj QeW Qs6 QPK QgZ QSp Qx4 QaB2 Qk0 Qjl QaAl QjQ.
Inductive indexed_cell(tab nodes order:word 64) (cap:N):word 64->Prop:=
|indexed_header off:off<88 ->indexed_cell tab nodes order cap(tab+n2w off)%w|indexed_node i off:w2n i<=cap ->off<32 ->indexed_cell tab nodes order cap(YbQ nodes i(n2w off))
|indexed_order j:w2n j<=cap ->indexed_cell tab nodes order cap(Yfq order j).
Theorem YbXS {F} (s t:state 64 F)tab nodes order root bytes current cap live tag:YCR s tab nodes order root bytes current cap live tag ->
(forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a/\ (memaddrs s a ->memaddrs t a)) ->YCR t tab nodes order root bytes current cap live tag.
Proof.
intros(Ranges&Count&Len&C&N&Ord&Top& (Tree&Root&B&Parents) &Index)Frame.
assert(Header:forall off w,off<88 ->Yan s tab off w ->Yan t tab off w).
{ intros off w Small(D&V);destruct(Frame _(indexed_header _ _ _ _ off Small))as(E&Dom).
split;[auto|unfold Yj in*;rewrite E;exact V]. }
assert(Field:forall i off w,live i ->off<32 ->YkP s nodes i off w ->YkP t nodes i off w).
{ intros i off w L Small(V&D);destruct(Frame _(indexed_node _ _ _ _ i off(B i L)Small))as(E&Dom).
split;[unfold Yft in*;rewrite E;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->Ykl t nodes i off=Ykl s nodes i off).
{ intros i off L Small;unfold Ykl;rewrite(proj1(Frame _(indexed_node _ _ _ _ i off(B i L)Small)));reflexivity. }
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
End Q3n.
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
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6 QaAp QaG.
Definition YbXT:Type:=(exp 64*mlstring)%type.
Definition write_path:Type:=(bool*list YbXT)%type.
Definition YbXU(left right:list write_path):list write_path:=flat_map(fun(row:write_path)=>let '(stops,terms):=row in if stops then[(true,terms)]else
map(fun tail=>(fst tail,(terms++snd tail)%list))right)left.
Fixpoint scalar_paths(p:prog 64):list write_path:=match p with|panLang.Return _=>[(true,[])]|panLang.Skip=>[(false,[])]
|panLang.Store addr(Var Local k)=>[(false,[(addr,k)])]
|Seq a b=>YbXU(scalar_paths a)(scalar_paths b)
|If _ a b=>(scalar_paths a++scalar_paths b)%list|_=>[]end.
Definition returned {A:Type} (r:option A):=match r with None=>false|Some _=>true end.
Definition YbXV(dst v:word 64) (m:word 64->word_lab 64)cell:=if decide(cell=dst)then Word v else m cell.
Fixpoint replay_words(decode:YbXT->word 64*word 64) (path:list YbXT)
(m:word 64->word_lab 64):word 64->word_lab 64:=match path with[]=>m|step::tl=>let '(addr,w):=decode step in replay_words decode tl(YbXV addr w m)end.
Lemma YbXW decode a b m:replay_words decode(a++b)m=replay_words decode b(replay_words decode a m).
Proof. revert m;induction a as[|step tl IH];intros m;cbn;[reflexivity|destruct(decode step);apply IH]. Qed.
Theorem YbXX {F} p terms:YbWa p=Some terms ->forall(s t:state 64 F)r decode,
(forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)terms ->eval u a=Some(ValWord(fst(decode(a,k)))) /\Ya u k(snd(decode(a,k)))) ->evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->exists path,List.In(returned r,path)(scalar_paths p) /\
memory t=replay_words decode path(memory s) /\(r=None ->locals t=locals s).
Proof.
revert terms;induction p;intros terms Q st fin out decode Read Run Ok;cbn[YbWa]in Q;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as<- <-;exists[];cbn;auto.
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as<-.
destruct(Read st e _ eq_refl(or_introl eq_refl))as(Addr&V).
destruct(decode(e,_))as[dst w]eqn:DE;cbn in Addr,V.
destruct Ok as[->|(v& ->)].
+destruct(YbK st fin e(Var Local m)dst w Addr V Run)as(_&Hit&Miss).
eexists[(e,_)];split;[left;reflexivity|split;[|intros _;exact(proj1(Ybl _ _ _ _ Run))]].
apply functional_extensionality;intros cell;cbn[replay_words];rewrite DE;unfold YbXV;destruct(decide _)as[->|D];auto.
+rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Addr,V in Run;cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run;destruct(classical_dec _)in Run;discriminate Run.
- destruct(YbWa p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWa p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[v|]u]eqn:L.
+injection Run as<- <-;destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])L Ok)as(path&In&M&Loc).
exists path;split;[apply List.in_flat_map;exists(true,path);split;[exact In|left;reflexivity]|auto].
+destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])L(or_introl eq_refl))as(first&In&M&Loc).
specialize(Loc eq_refl);destruct(IHp2 h eq_refl u fin out decode ltac:(intros;apply Read;[congruence|apply List.in_or_app;auto])Run Ok)as(last&In' &M' &Loc').
exists(first++last)%list;split;[apply List.in_flat_map;exists(false,first);split;[exact In|apply List.in_map_iff;exists(returned out,last);auto]|].
rewrite YbXW,<-M;split;[exact M'|intro E;rewrite(Loc' E);exact Loc].
- destruct(YbWa p1)as[l|]eqn:A;[|discriminate Q];destruct(YbWa p2)as[h|]eqn:B;[|discriminate Q];injection Q as<-.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e)as[[[w]| | ]|];try solve[injection Run as<- <-;destruct Ok as[Bad|(v&Bad)];discriminate Bad].
destruct(negb _);
[destruct(IHp1 l eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])Run Ok)as(path&In&Rest)
|destruct(IHp2 h eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto])Run Ok)as(path&In&Rest)];exists path;split;[apply List.in_or_app;auto|exact Rest|apply List.in_or_app;auto|exact Rest].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as<- <-;try solve[destruct Ok as[Bad|(v&Bad)];discriminate Bad];exists[];cbn;auto.
all:try discriminate.
all:intuition discriminate.
Qed.
End QaB3.
Module QaB4.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import QaAp Qx4 QaB3 Q1a.
Definition YbXY {F} (s:state 64 F)e:word 64:=match eval s e with Some(Val(Word w))=>w|_=>n2w 0 end.
Definition YbXZ {F} (s:state 64 F) (step:YbXT):word 64*word 64:=
(YbXY s(fst step),YbXY s(Var Local(snd step))).
Definition YbXa {A} (a b c d e f g h i j:A):list(list A):=
[[a;b;c;d;e;h];[a;b;c;d;e;i];[a;b;c;d;e;j];
[a;b;c;f;g;h];[a;b;c;f;g;i];[a;b;c;f;g;j]].
Definition YbXb {A} (rows:list A):list(list A):=match rows with|[a;b;c;d;e;f;g;h;i;j]=>YbXa a b c d e f g h i j|_=>[]end.
Definition YbXc(tab nodes ni nl n p:word 64):=YbXb(YP8 tab nodes ni nl n p).
Lemma YbXd:map snd(scalar_paths Y0k)=YbXb YbWc.
Proof. vm_compute;reflexivity. Qed.
Lemma YbXe {A B} (f:A->B)rows:map(map f)(YbXb rows)=YbXb(map f rows).
Proof. do 10(destruct rows as[|? rows];[reflexivity|]);destruct rows;reflexivity. Qed.
Fixpoint replay_links(path:list(word 64*word 64))(m:word 64->word_lab 64) :=match path with[]=>m|(dst,w)::tl=>replay_links tl(YbXV dst w m)end.
Lemma YbXf decode path m:replay_words decode path m=replay_links(map decode path)m.
Proof. revert m;induction path;intros m;cbn;[reflexivity|destruct(decode a);apply IHpath]. Qed.
Theorem YbXg {F} (s t:state 64 F)tab nodes ni nl n p ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Y0k,s)=(Some(panSem.Return ret),t) ->exists path,List.In path(YbXc tab nodes ni nl n p) /\
memory t=replay_links path(memory s).
Proof.
intros T Ns I Leaf Sub Parent Run.
assert(Stable:forall(u:state 64 F)a k,locals u=locals s ->List.In(a,k)YbWc ->eval u a=Some(ValWord(fst(YbXZ s(a,k)))) /\Ya u k(snd(YbXZ s(a,k)))).
{ intros u a k Loc In;unfold YbWc in In;cbn[List.In]in In.
assert(B:forall key v,Ya s key v->Ya u key v)by(unfold Ya;intros;rewrite Loc;assumption).
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-.
all:unfold YbXZ,YbXY;cbn[fst snd];rewrite ?(YCo s _ _ _ _ Ns I),?(YCo s _ _ _ _ Ns Leaf),?(YCo s _ _ _ _ Ns Sub),?(YCo s _ _ _ _ Ns Parent),?(Ybe s _ _ _ T);cbn[eval];rewrite ?I,?Leaf,?Sub,?Parent;split;[first[apply YCo;apply B;eassumption|apply Ybe;apply B;exact T]|apply B;eassumption]. }
destruct(YbXX _ _ checked_relink_terms s t _(YbXZ s)Stable Run(or_intror(ex_intro _ ret eq_refl)))as(terms&In&Mem&_).
exists(map(YbXZ s)terms);split;[|rewrite<-YbXf;exact Mem].
assert(Symbolic:List.In terms(YbXb YbWc)).
{ rewrite<-YbXd;apply List.in_map_iff;exists(true,terms);auto. }
assert(Concrete:map(YbXZ s)YbWc=YP8 tab nodes ni nl n p).
{ unfold YbWc,YP8,YbXZ,YbXY;cbn[map fst snd].
rewrite !(YCo s _ _ _ _ Ns I),!(YCo s _ _ _ _ Ns Leaf),!(YCo s _ _ _ _ Ns Sub),!(YCo s _ _ _ _ Ns Parent),(Ybe s _ _ _ T).
cbn[eval];rewrite I,Leaf,Sub,Parent;reflexivity. }
unfold YbXc;rewrite<-Concrete,<-YbXe;apply List.in_map;exact Symbolic.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QaB4 QaB3.
Theorem YbXh {F} (s t:state 64 F)tab nodes ni nl n p ret:Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->exists left right addr,
((left=nl/\ right=n) \/ (left=n/\ right=nl)) /\
(addr=(tab+n2w 56)%w \/addr=YbQ nodes p(n2w 8) \/addr=YbQ nodes p(n2w 16)) /\
memory t=replay_links[(YbQ nodes ni(n2w 0),p);(YbQ nodes nl(n2w 0),ni);
(YbQ nodes n(n2w 0),ni);(YbQ nodes ni(n2w 8),left);
(YbQ nodes ni(n2w 16),right);(addr,ni)](memory s).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))Y0k,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
destruct(YbXg mid t tab nodes ni nl n p _ ltac:(apply Yat;[discriminate|exact T])ltac:(apply YaS)ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact Leaf])ltac:(apply Yat;[discriminate|exact Sub])ltac:(apply Yat;[discriminate|exact Parent])Run)as(path&In&Mem).
unfold YbXc,YbXb,YbXa,YP8 in In;cbn[List.In]in In.
repeat destruct In as[Eq|In];try contradiction;subst path.
all:do 3 eexists;split;[|split;[|exact Mem]];auto.
Qed.
End QaB5.
Module QJC.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QaB5 QaB4 QaB3.
Lemma YbXi nodes(order:word 64)cap i j x y:w2n nodes+(cap+1)*32<=w2n order ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->YbQ nodes i(n2w x)=YbQ nodes j(n2w y) ->i=j/\ x=y.
Proof.
intros Room I J X Y E;pose proof(w2n_lt order)as Lim;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yri nodes i(n2w x)cap),(Yri nodes j(n2w y)cap)in E;try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite<-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Theorem YbXj {F} (s t:state 64 F)tab nodes order cap ni nl n p ret:Yl5 tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->ni<>nl ->ni<>n ->nl<>n ->ni<>p ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->Yft t nodes ni 0 p/\Yft t nodes nl 0 ni/\Yft t nodes n 0 ni/\
((Yft t nodes ni 8 nl/\Yft t nodes ni 16 n) \/
(Yft t nodes ni 8 n/\Yft t nodes ni 16 nl)) /\
(Yj t tab 56=Word ni \/Yft t nodes p 8 ni \/Yft t nodes p 16 ni).
Proof.
intros(Low&Room&Limit)BI BL BN BP D1 D2 D3 D4 T R I L S P Run.
destruct(YbXh _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo&hi&dst&Pair&Target&Mem).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->YbQ nodes i(n2w x)<>YbQ nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(YbXi _ _ _ _ _ _ _ Room Bi Bj Bx By Eq);tauto. }
assert(Away:forall i x,w2n i<=cap ->x<32 ->(i<>p \/ (x<>8/\ x<>16)) ->YbQ nodes i(n2w x)<>dst).
{ intros i x B X D;destruct Target as[->|[->| ->]].
- intro Eq;apply(Yzd tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|reflexivity|symmetry;exact Eq].
- apply NoAlias;try assumption;try reflexivity;tauto.
- apply NoAlias;try assumption;try reflexivity;tauto. }
assert(Hit:memory t dst=Word ni)by(rewrite Mem;cbn[replay_links];unfold YbXV at 1;destruct(decide _);congruence).
assert(Fields:Yft t nodes ni 0 p/\Yft t nodes nl 0 ni/\Yft t nodes n 0 ni/\
Yft t nodes ni 8 lo/\Yft t nodes ni 16 hi).
{ unfold Yft;rewrite Mem;cbn[replay_links];unfold YbXV;repeat split;repeat match goal with|-context[if decide(?a= ?b)then _ else _]=>first[is_var b;let D:=fresh in assert(D:a<>b)by(apply Away;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]
|constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(apply NoAlias;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
destruct Fields as(F1&F2&F3&F4&F5);repeat split;try assumption.
- destruct Pair as[(-> & ->)|(-> & ->)];auto.
- unfold Yft,Yj;destruct Target as[->|[->| ->]];auto.
Qed.
End QJC.
Module Qy5.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaAj Qx0 QaAo QJC Qk0 Qx4.
Definition YVh(nodes idx cell:word 64):=exists off,List.In off[0;8;16;24] /\cell=YbQ nodes idx(n2w off).
Lemma YTM nodes idx bit cell old:
~YVh nodes idx cell ->initialized_word YbVz nodes idx bit cell old=old.
Proof.
intro Outside;assert(D:forall k,List.In k[0;8;16;24] ->cell<>YbQ nodes idx(n2w k))by(intros k In Eq;apply Outside;exists k;auto).
cbn[YbVz initialized_word];destruct(decide(cell=YbQ nodes idx(n2w 24)));[exfalso;eapply D;[right;right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbQ nodes idx(n2w 16)));[exfalso;eapply D;[right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbQ nodes idx(n2w 8)));[exfalso;eapply D;[right;left;reflexivity|eassumption]|].
destruct(decide(cell=YbQ nodes idx(n2w 0)));[exfalso;eapply D;[left;reflexivity|eassumption]|reflexivity].
Qed.
Theorem YbXk {F} (s t:state 64 F)tab nodes order next cap bit ret:Yl5 tab nodes order cap ->w2n next<=cap ->code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEd s tab next(n2w cap) ->Yan s tab 40 nodes ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\Yft t nodes next 24 bit/\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Yfq order j)=memory s(Yfq order j)).
Proof.
intros Layout Next Code T Bit Head Ns Run;pose proof Layout as(Lo&NR&OR).
assert(Small:cap<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by exact Small;exact Next).
destruct(YbWZ _ _ _ _ _ _ _ _ Code T Bit Head Bound Ns Run)as(Id&Mem).
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~YVh nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YTM by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold Yft;rewrite Mem,YbW9 by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+intro Eq;apply(proj1(Yds tab off 64 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+intros(k&In&Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yzd tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+intros i off I Diff O;apply Keep.
*intro Eq;apply(Yzd tab nodes cap i(n2w off)64 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
*intros(k&In&Eq);apply Diff;apply(proj1(YbXi nodes order cap i next off k NR I Next O ltac:(cbn[List.In]in In;lia)Eq)).
+intros j J;apply Keep.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 64:word 64))with 64 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
*intros(k&In&Eq);apply(proj1(YbXF tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End Qy5.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QaAk Qy5.
Lemma YbXl {F} (s t:state 64 F)tab nodes idx bytes pos order ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->memaddrs s(tab+n2w 48)%w ->Yj s tab 48=panSem.Word order ->let tag:=YbQ nodes idx(n2w 24)in let ordinal:=Yfq order pos in(tab+n2w 48)%w<>tag ->tag<>ordinal ->tag<>(tab+n2w 24)%w ->ordinal<>(tab+n2w 24)%w ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->forall a,a<>tag ->a<>ordinal ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite YaYn in E.
destruct(YcO _ _ _ _ _ _ E)as(u&Mark&Tail).
assert(Bits:eval s YaYl=Some(ValWord(bytes*n2w 8)%w))by(cbn[YaYl eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct(YbK _ _ _ _ _ _(YCo s _ _ _(n2w 24)B I)Bits Mark)as(Mapped&Tag&Other).
destruct(Ybl _ _ _ _ Mark)as(Lu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Mark))as Du.
assert(Tab:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Ord:eval u(YeB 48)=Some(ValWord order)).
{ apply(Ydj _ _ _ _ Tab);[rewrite Du;exact Dom|unfold Yj;rewrite Other by exact Sep0;exact Old]. }
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite Lu;exact P).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I).
destruct(YcO _ _ _ _ _ _ Tail)as(v&Index&Tail2).
destruct(YbK _ _ _(Var Local(strlit "n"))_ _(YaYo _ _ _ Ord Pu)Iu Index)as(_&At&NotAt).
destruct(Ybl _ _ _ _ Index)as(Lv&_).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tab).
assert(Pv:Ya v(strlit "pos")pos)by(unfold Ya;rewrite Lv;exact Pu).
destruct(YcO _ _ _ _ _ _ Tail2)as(z&Count&End).
destruct(YbK _ _ _ _ _ _(Ybe v _ _(n2w 24)Tv) (Ybe v _ _(n2w 1)Pv)Count)as(_&New&NotCount).
destruct(Ybl _ _ _ _ Count)as(Lz&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite Lz,Lv,Lu,I in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
intros a Dt Do Dc;change(memory z a=memory s a);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma YbXm {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:Yl5 tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->forall a,~YVh nodes idx a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydj _ _ _ _ T Dn Mn)in Read;injection Read as<-.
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
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydj _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcO _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac7 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k[0;8;16;24] ->a<>YbQ nodes idx(n2w k))by(intros k In Eq;apply Outside;exists k;auto).
destruct(YaZR tab nodes order cap idx pos Layout Ix Bound)as(Sep&Sep1&Sep2&Sep3&_).
assert(O:memory fin a=memory endst a).
{ apply(YbXl endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);try solve[apply D;cbn;auto 6];unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;rewrite(Yabs pre endst _(Var Local(strlit "pos"))_(Word pos) (YCo pre _ _ _(n2w 16)Bp Ip)P S16 a(D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(Yabs u z _(Var Local(strlit "value"))_ value(YCo u _ _ _(n2w 8)Bu Iu)Vu S8 a(D 8 ltac:(cbn;auto))).
exact(Yabs one u _(panLang.Const(n2w 0))_(Word(n2w 0)) (YCo one _ _ _(n2w 0)B I1)eq_refl S0 a(D 0 ltac:(cbn;auto))).
Qed.
End QaB6.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QgZ QaAk QaB6 Qy5.
Theorem YbXn {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzI s tab idx size stride keys nodes order pos cap ->evaluate(Y1G,s)=(Some(panSem.Return ret),t) ->forall a,w2n nodes<=w2n a ->~YVh nodes idx a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydj _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydv _ _ _ _ _(Ymq Y7R eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YbXm u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
End QaB7.
Module Q3w.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QaB7 Qy5.
Lemma YYe {F} (s:state 64 F)tab keys nodes order pos size stride cap idx:YdI s tab keys nodes order pos size stride cap ->w2n idx<=cap ->YzI s tab idx size stride keys nodes order pos cap.
Proof.
intros(Ranges&Low&Room&P&Width&Len&Str&Key&Ns&Count&Ord)I.
pose proof Ranges as(_&NR&OR);change(w2n Yz)with 2952790016 in OR.
assert(Times:w2n idx*stride<=cap*stride)by(apply N.mul_le_mono_r;exact I).
unfold YzI;repeat first[assumption|split|solve[change(dimword 64)with 18446744073709551616;nia]|lia].
Qed.
Theorem YbXo {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,w2n nodes<=w2n a ->~YVh nodes next a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YbXn pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp(YYe pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
End Q3w.
Module Q27.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n.
Theorem YbXp {F} (s t:state 64 F)tab nodes ni nl n p ret:Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w/\ List.In(cell,w)(YP8 tab nodes ni nl n p).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))Y0k,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u)in Run end.
exact(YbWd mid t tab nodes ni nl n p _ ltac:(apply Yat;[discriminate|exact T])ltac:(apply YaS)ltac:(apply Yat;[discriminate|exact I])ltac:(apply Yat;[discriminate|exact Leaf])ltac:(apply Yat;[discriminate|exact Sub])ltac:(apply Yat;[discriminate|exact Parent])Run).
Qed.
End Q27.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf Qa35.
Import asm.
Definition YbXq(x j:exp 64):exp 64:=Cmp NotEqual(Op And[panLang.Shift ast.Lsr x(Op Sub[panLang.Const(n2w 7);j]);panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition YbXr(x j:N):word 64:=let shift:=w2n((n2w 7:word 64)-n2w j)%w in
if bool_decide(word_and(word_lsr(n2w x:word 64)shift)(n2w 1)=n2w 0)then n2w 0 else n2w 1.
Lemma YbXs {F} (s:state 64 F)x j:j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->eval s(YbXq(Var Local(strlit "x"))(Var Local(strlit "j")))=Some(ValWord(YbXr x j)).
Proof.
intros Bound X J;cbn[YbXq eval extra.OPT_MMAP];rewrite X,J.
assert(Cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
unfold YbXr;set(z:=bool_decide(word_and(word_lsr(n2w x:word 64)(w2n((n2w 7:word 64)-n2w j)%w))(n2w 1)=n2w 0)).
transitivity(Some(ValWord(if negb z then(n2w 1:word 64)else n2w 0)));[|destruct z;reflexivity].
unfold z;repeat destruct Cases as[->|Cases];try subst j;reflexivity.
Qed.
Definition Y9u x j:=bool_decide(YbXr x j<>n2w 0).
Definition YbXt:list N:=[0;1;2;3;4;5;6;7].
Example all_nonzero_bytes_hit:forallb(fun k=>existsb(Y9u(N.of_nat k))YbXt)(seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbXu x:0<x<256 ->exists j,j<8/\YbXr x j<>n2w 0.
Proof.
intros Range;pose proof all_nonzero_bytes_hit as All;apply List.forallb_forall with(x:=N.to_nat x)in All.
- rewrite N2Nat.id in All;apply List.existsb_exists in All as(j&In&Hit).
exists j;split;[unfold YbXt in In;cbn[List.In]in In;lia|unfold Y9u in Hit;apply bool_decide_spec in Hit;exact Hit].
- apply List.in_seq;lia.
Qed.
End QaB8.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35.
Lemma YbXv {F} (s t:state 64 F)x j r:j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->evaluate(bit_body,s)=(r,t) ->match r with None=>YbXr x j=n2w 0|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Bound X J Run.
let term:=eval cbv[bit_body first_loop YGe scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
fold(YbXq(Var Local(strlit "x"))(Var Local(strlit "j")))in Run;rewrite(YbXs s x j Bound X J)in Run.
cbn[ValWord]in Run;destruct(bool_decide(YbXr x j=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;cbn[negb]in Run;rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];injection Run as<- <-;auto.
- cbn[negb]in Run;rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(_<=?_)|];injection Run as<- <-;exact Logic.I.
Qed.
Lemma YbXw {F} (s t:state 64 F)x j hit:j<=hit ->hit<8 ->YbXr x hit<>n2w 0 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->evaluate(While Ya5F bit_body,s)<>(None,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->j Before End Hit X J Run.
assert(Go:j<8)by lia.
assert(G:eval s Ya5F=Some(ValWord(n2w 1))).
{ cbn[Ya5F local_arg eval];rewrite J;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8)with false;assert(K:(Z.of_N j<? Z.of_N 8)%Z=true)by(apply Z.ltb_lt;lia);change(Some(ValWord(if(Z.of_N j<? Z.of_N 8)%Z then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 1)));rewrite K;reflexivity. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
pose proof(Yo2(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
pose proof(Ya5B(strlit "x")bit_body eq_refl(dec_clock s)_ X)as Keep.
destruct(evaluate(bit_body,dec_clock s))as[rr u]eqn:B;pose proof(YbXv(dec_clock s)u x j rr Go X J B)as Fall.
destruct rr as[[]|];try discriminate Run;try contradiction.
cbn[YuN]in Keep,Step;rewrite word_add_n2w in Step;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl.
assert(j<>hit)by(intros ->;contradiction).
exact(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)End Hit Keep Step Run).
Qed.
Corollary YbXx {F} (s t:state 64 F)x:0<x<256 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w 0) ->evaluate(While Ya5F bit_body,s)<>(None,t).
Proof. intros Range X J;destruct(YbXu x Range)as(h&End&Hit);exact(YbXw s t x 0 h(N.le_0_l h)End Hit X J). Qed.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO.
Lemma YbXy {F} (s t:state 64 F)x:0<x<256 ->eval s Ya5G=Some(ValWord(n2w x)) ->evaluate(YGe,s)<>(None,t).
Proof.
intros Range Diff Run;rewrite diff_structure in Run;destruct(YdV _ _ _ _ _ _ Run)as(v&fin&V&SeqRun&_).
rewrite Diff in V;injection V as<-;set(mid:=set_var(strlit "x")(ValWord(n2w x))s)in*.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(If branch_guard Ya5H panLang.Skip,mid))as[[rr|]u]eqn:IfRun;[discriminate SeqRun|].
assert(X:Ya mid(strlit "x")(n2w x))by apply YaS.
assert(Nz:(n2w x:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq;[change(x=0)in Eq;lia|change(x<18446744073709551616);lia]).
rewrite evaluate_eqn in IfRun;cbn[evaluate_body branch_guard local_arg eval]in IfRun;rewrite X in IfRun;cbn[ValWord word_cmp]in IfRun.
destruct(bool_decide((n2w x:word 64)=n2w 0))eqn:Test;[apply bool_decide_spec in Test;contradiction|].
change(evaluate(Ya5H,mid)=(None,u))in IfRun.
destruct(YdV _ _ _ _ _ _ IfRun)as(z&last& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>exact(YbXx st last x Range ltac:(apply Yat;[discriminate|exact X]) (YaS _ _ _)Loop)end.
Qed.
Definition YbXz {F} (base:state 64 F)a b index:=forall(u:state 64 F),Yl u=Yl base ->Ya u(strlit "a")a ->Ya u(strlit "b")b ->Ya u(strlit "i")(n2w index) ->exists x,0<x<256/\eval u Ya5G=Some(ValWord(n2w x)).
Lemma YbY0 {F} (base s t:state 64 F)a b i hit size:code s=Yh ->Yl s=Yl base ->YbXz base a b hit ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=hit ->hit<size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len")i size ->evaluate(While Y9K YGe,s)<>(None,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel i;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Code Frame Witness A B Before End Fit(I&L)Run.
assert(G:eval s Y9K=Some(ValWord(n2w 1))).
{ cbn[Y9K local_arg eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;destruct(N.ltb_spec i size);[reflexivity|lia]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(Ya5L(F:=F) (strlit "i") (fun w=>(w+n2w 1)%w)ltac:(discriminate)ltac:(discriminate)eq_refl(Ya5A(strlit "i")Ya5I 1 eq_refl) (dec_clock s)_ I)as Inc.
destruct(evaluate(YGe,dec_clock s))as[[rr|]u]eqn:Body;[destruct rr|];try discriminate Run;try contradiction;try solve[exact(YabL _ _ Body)].
assert(Dist:i<>hit).
{ intros ->;destruct(Witness(dec_clock s)Frame A B I)as(x&Range&Eval);exact(YbXy _ _ _ Range Eval Body). }
pose proof(@YCt F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)YGe eq_refl(dec_clock s)u _ Code Body)as Fu.
pose proof(evaluate_clock _ _ _ _ Body)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Inc.
apply(IH(clock u)ltac:(lia)u eq_refl(i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body)Code) (eq_trans Fu Frame)Witness);try lia;try exact Run;unfold cursor,Ya in*;try split;try exact Inc;first[rewrite(Ybi(strlit "a")YGe eq_refl _ _ _ Body Logic.I);exact A|rewrite(Ybi(strlit "b")YGe eq_refl _ _ _ Body Logic.I);exact B|rewrite(Ybi(strlit "key_len")YGe eq_refl _ _ _ Body Logic.I);exact L].
Qed.
End QaBA.
Module QjY.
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
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA.
Definition Yhv {F} (s:state 64 F)a:=mem_load_byte(memory s)(memaddrs s)(be s)a.
Lemma YbY1(x y:word 8):x<>y ->0<N.lxor(w2n x)(w2n y)<256.
Proof.
intro D;assert(Pos:N.lxor(w2n x)(w2n y)<>0)by(intro Zero;apply(proj1(N.lxor_eq_0_iff _ _))in Zero;apply D;rewrite<-(n2w_w2n x),<-(n2w_w2n y),Zero;reflexivity).
pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y.
pose proof(N.log2_lxor(w2n x)(w2n y))as Bound.
pose proof(N.log2_le_mono(w2n x)255 ltac:(lia))as LX;pose proof(N.log2_le_mono(w2n y)255 ltac:(lia))as LY.
change(N.log2 255)with 7 in LX,LY.
set(v:=N.lxor(w2n x)(w2n y))in*;assert(G:0<v)by lia;pose proof(N.log2_spec v G)as Spec.
pose proof(N.pow_le_mono_r 2(N.succ(N.log2 v))8 ltac:(lia)ltac:(lia));change(2^8)with 256 in H;lia.
Qed.
Lemma YbY2 {F} (s:state 64 F)a b index x y:Yhv s(a+n2w index)%w=Some x ->Yhv s(b+n2w index)%w=Some y ->x<>y ->YbXz s a b index.
Proof.
intros AX BY Dist u Fr A B I;exists(N.lxor(w2n x)(w2n y));split;[apply YbY1,Dist|].
assert(M:memory u=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Endian:be u=be s)by exact(f_equal(@be 64 F)Fr).
assert(Probe:forall key addr w,Ya u key addr ->Yhv s(addr+n2w index)%w=Some w ->eval u(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=Some(ValWord(w2w w))).
{ intros key addr w V R;cbn[eval extra.OPT_MMAP];rewrite V,I.
change(match mem_load_byte(memory u)(memaddrs u)(be u)(addr+(n2w index+n2w 0))%w with|Some z=>Some(ValWord(w2w z:word 64))|None=>None end=Some(ValWord(w2w w))).
rewrite(proj1 WORD_ADD_0),M,Dom,Endian;unfold Yhv in R;rewrite R;reflexivity. }
unfold Ya5G,probe,Ya4w,local_arg;cbn[eval extra.OPT_MMAP]in Probe|- *.
rewrite(Probe _ _ _ A AX),(Probe _ _ _ B BY).
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some(ValWord(n2w(N.lxor(w2n x)(w2n y)))):Prop).
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
End QjY.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaAj Qx0 QaAo QJC Qk0 Qx4.
Import alignment.
Import Qy5 Q1a Q27 QjY.
Definition YbY3 tab nodes cap(cell:word 64):=
(forall off,off<=64 ->cell<>(tab+n2w off)%w) /\
(forall idx off,w2n idx<=cap ->off<32 ->cell<>YbQ nodes idx(n2w off)).
Lemma YbY4 tab nodes order cap a:Yl5 tab nodes order cap ->w2n tab+88<=w2n a ->w2n a<w2n nodes ->YbY3 tab nodes cap(byte_align a).
Proof.
intros(_&Room&_)Lo Hi;assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
split.
- intros off Fit E;apply(f_equal w2n)in E;rewrite(Yq tab off ltac:(pose proof(w2n_lt a);lia))in E;lia.
- intros idx off B O E;apply(f_equal w2n)in E;assert(Small:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yri nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)B ltac:(lia))in E;lia.
Qed.
Lemma YbY5 {F} prog(s t:state 64 F)r a:evaluate(prog,s)=(r,t) ->memory t(byte_align a)=memory s(byte_align a) ->Yhv t a=Yhv s a.
Proof. intros Run Keep;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_);unfold Yhv,mem_load_byte;rewrite Keep,D,E;reflexivity. Qed.
Theorem YbY6 {F} (s t:state 64 F)tab nodes order next cap bit ret:Yl5 tab nodes order cap ->w2n next<=cap ->code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEd s tab next(n2w cap) ->Yan s tab 40 nodes ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall a,YbY3 tab nodes cap(byte_align a) ->Yhv t a=Yhv s a.
Proof.
intros(_&_&OR)Next Code T Bit Head Ns Run a(Header&Nodes).
assert(Small:cap<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;lia).
destruct(YbWZ _ _ _ _ _ _ _ _ Code T Bit Head ltac:(rewrite w2n_n2w,N.mod_small by exact Small;exact Next)Ns Run)as(_&Mem).
apply(YbY5 _ _ _ _ _ Run);rewrite Mem,YTM.
- destruct(decide _)as[Eq|];[exfalso;apply(Header 64 ltac:(lia));exact Eq|reflexivity].
- intros(off&In&Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
Theorem YbY7 {F} (s t:state 64 F)tab nodes cap ni nl n p ret:w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->forall a,YbY3 tab nodes cap(byte_align a) ->Yhv t a=Yhv s a.
Proof.
intros BI BL BN BP T B I L N P Run a(Header&Nodes);apply(YbY5 _ _ _ _ _ Run).
destruct(YbXp _ _ _ _ _ _ _ _ _ T B I L N P Run(byte_align a))as[Same|(w&V&In)];[exact Same|exfalso].
unfold YP8 in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:first[match type of Eq with YbQ _ ?idx(n2w ?off)=_=>apply(Nodes idx off ltac:(assumption)ltac:(lia));symmetry;exact Eq end|apply(Header 56 ltac:(lia));symmetry;exact Eq].
Qed.
End QaBB.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY.
Definition YbY8(x j:N) :=Bool.eqb(Y9u x j) (N.testbit x(7-j)).
Example reflected_byte_bits:forallb(fun x=>forallb(YbY8(N.of_nat x))YbXt)(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbY9 x j:x<256 ->j<8 ->Y9u x j=N.testbit x(7-j).
Proof.
intros X J;pose proof reflected_byte_bits as All.
apply List.forallb_forall with(x:=N.to_nat x)in All;[|apply List.in_seq;lia].
apply List.forallb_forall with(x:=j)in All.
- unfold YbY8 in All;rewrite N2Nat.id in All;apply Bool.eqb_prop;exact All.
- unfold YbXt;cbn[List.In];lia.
Qed.
Theorem YbYA(x y:word 8)j:j<8 -> (YbXr(N.lxor(w2n x)(w2n y))j<>n2w 0<->Y9u(w2n x)j<>Y9u(w2n y)j).
Proof.
intro J;pose proof(w2n_lt x)as X;pose proof(w2n_lt y)as Y;change(dimword 8)with 256 in X,Y.
assert(Small:N.lxor(w2n x)(w2n y)<256).
{ destruct(decide(x=y))as[->|D];[rewrite N.lxor_nilpotent;reflexivity|exact(proj2(YbY1 x y D))]. }
rewrite<-(bool_decide_spec(YbXr(N.lxor(w2n x)(w2n y))j<>n2w 0));fold(Y9u(N.lxor(w2n x)(w2n y))j).
rewrite !YbY9 by assumption;rewrite N.lxor_spec.
destruct(N.testbit(w2n x)(7-j)),(N.testbit(w2n y)(7-j));cbn;intuition congruence.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9.
Lemma YbYB {F} (s t:state 64 F)x j v:j<8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "j")(n2w j) ->evaluate(bit_body,s)=(Some(panSem.Return v),t) ->YbXr x j<>n2w 0.
Proof.
intros Bound X J Run.
let term:=eval cbv[bit_body first_loop YGe scan_body guestFn_htab_first_diff panLang.body]in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
fold(YbXq(Var Local(strlit "x"))(Var Local(strlit "j")))in Run;rewrite(YbXs s x j Bound X J)in Run.
cbn[ValWord]in Run;destruct(bool_decide(YbXr x j=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;cbn[negb]in Run;rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- intro Bad;rewrite Bad in Zero;discriminate Zero.
Qed.
Lemma YbYC {F} (s t:state 64 F)x i j v:j<=8 ->Ya s(strlit "x")(n2w x) ->Ya s(strlit "i") (n2w i) ->Ya s(strlit "j") (n2w j) ->evaluate(While Ya5F bit_body,s)=(Some(panSem.Return v),t) ->exists b,j<=b<8/\ v=ValWord(n2w(i*8+b)) /\ YbXr x b<>n2w 0/\ forall k,j<=k<b ->YbXr x k=n2w 0.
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
pose proof(Yo2(strlit "i")bit_body 0 eq_refl(dec_clock s)_ I)as Keep.
pose proof(Yo2(strlit "j")bit_body 1 eq_refl(dec_clock s)_ J)as Step.
pose proof(Ya5B(strlit "x")bit_body eq_refl(dec_clock s)_ X)as Xnext.
destruct(evaluate(bit_body,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;cbn[YuN]in Keep,Step,Xnext;try contradiction.
- assert(v0=v)by congruence;subst v0;exists j;split;[lia|split;[exact(YabH(dec_clock s)u i j v I J B)|split;[exact(YbYB(dec_clock s)u x j v Go X J B)|intros;lia]]].
- pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite(proj1 WORD_ADD_0)in Keep;rewrite word_add_n2w in Step;destruct(IH(clock u)ltac:(lia)u eq_refl(j+1)ltac:(lia)Xnext Keep Step E)as(b&Bounds&Ret&Hit&Before).
exists b;split;[lia|split;[exact Ret|split;[exact Hit|]]];intros k Range;destruct(N.eq_dec k j)as[->|Dif];[exact(YbXv(dec_clock s)u x j None Go X J B)|apply Before;lia].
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY QaBC QaBD Qbc QaO.
Lemma YbYD {F} (s:state 64 F)a b i val:Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i")(n2w i) ->eval s Ya5G=Some val ->exists x y,Yhv s(a+n2w i)%w=Some x/\Yhv s(b+n2w i)%w=Some y/\
val=ValWord(n2w(N.lxor(w2n x)(w2n y))).
Proof.
intros A B I V.
assert(Read:forall key addr,Ya s key addr ->eval s(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=match Yhv s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
{ intros key addr K;cbn[eval extra.OPT_MMAP];rewrite K,I.
change(match Yhv s(addr+(n2w i+n2w 0))%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end=match Yhv s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold Ya5G,probe,Ya4w,local_arg in V;cbn[eval extra.OPT_MMAP]in Read,V.
rewrite(Read _ _ A),(Read _ _ B)in V.
destruct(Yhv s(a+n2w i)%w)as[x|]eqn:X;destruct(Yhv s(b+n2w i)%w)as[y|]eqn:Y;try discriminate V.
exists x,y;split;[reflexivity|split;[reflexivity|]].
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some val)in V;injection V as<-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma YbYE {F} (s t:state 64 F)a b i v:Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "i") (n2w i) ->evaluate(YGe,s)=(Some(panSem.Return v),t) ->exists x y j,Yhv s(a+n2w i)%w=Some x/\Yhv s(b+n2w i)%w=Some y/\j<8/\
v=ValWord(n2w(i*8+j)) /\Y9u(w2n x)j<>Y9u(w2n y)j/\
forall k,k<j ->Y9u(w2n x)k=Y9u(w2n y)k.
Proof.
intros A Base I E;rewrite diff_structure in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&final&Read&Run&_).
destruct(YbYD _ _ _ _ _ A Base I Read)as(x&y&X&Y& ->).
set(pre:=set_var(strlit "x") (ValWord(n2w(N.lxor(w2n x)(w2n y))))s)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If branch_guard Ya5H panLang.Skip,pre))as[[r|]u]eqn:B;
[injection Run as ->_|unfold Ya5I in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;try discriminate Run;destruct(is_valid_value _ _ _ _)in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval pre branch_guard)as[[[w]| | ]|]in B;try discriminate B.
destruct(negb _)in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct(returned_decl _ _ _ _ _ _ _ B)as(zero&z& [= <-] &Loop&_).
lazymatch type of Loop with evaluate(_,?st)=_=>destruct(YbYC st z(N.lxor(w2n x)(w2n y))i 0 v ltac:(lia)ltac:(apply Yat;[discriminate|apply YaS])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|exact I]])
(YaS _ _ _)Loop)as(j&Bounds&Ret&Hit&Earlier)end.
exists x,y,j;repeat split;try assumption;try lia.
- apply(proj1(YbYA x y j ltac:(lia)));exact Hit.
- intros k Small;destruct(decide(Y9u(w2n x)k=Y9u(w2n y)k))as[Same|Diff];[exact Same|].
exfalso;apply(proj2(YbYA x y k ltac:(lia))Diff);apply Earlier;lia.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Theorem YbYF {F} (s t:state 64 F)a b hit size ret:code s=Yh ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->hit<size ->YbXz s a b hit ->Ya s(strlit "key_len") (n2w size) ->size*8<dimword 64 ->evaluate(Yi guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord d/\ w2n d<size*8.
Proof.
intros Code A B Hit Witness L Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&u& [= <-] &Body&_).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
assert(Cur:cursor entry(strlit "i") (strlit "key_len")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq(While Y9K YGe) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(While Y9K YGe,entry))as[[o|]v]eqn:Loop.
- injection Body as ->_;destruct(YabN entry v size 0 _ ltac:(lia)ltac:(lia)Cur Loop)as(index&Small& ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- exfalso;eapply(YbY0 s entry v a b 0 hit size Code eq_refl Witness);[apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
Corollary YbYG {F} (s t:state 64 F)a b hit size x y ret:code s=Yh ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s(strlit "key_len")(n2w size) ->hit<size ->size*8<dimword 64 ->Yhv s(a+n2w hit)%w=Some x ->Yhv s(b+n2w hit)%w=Some y ->x<>y ->evaluate(Yi guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord d/\w2n d<size*8.
Proof. intros C A B L Hit Fit X Y Diff Run;exact(YbYF _ _ _ _ _ _ _ C A B Hit(YbY2 _ _ _ _ _ _ X Y Diff)L Fit Run). Qed.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 QjY QaBC QaBD Qbc QaO QaBE Qac QaBA QaBF.
Import byte alignment.
Lemma YbYH(a b:word 64):a<>b ->byte_align a=byte_align b ->w2n a mod 8<>w2n b mod 8.
Proof.
intros Diff Eq Off;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite !w2n_align in Eq.
change(w2n a/8*8=w2n b/8*8)in Eq;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));pose proof(N.div_mod(w2n b)8 ltac:(discriminate));lia.
Qed.
Theorem YbYI {F} (s t:state 64 F)dst src a b:eval s dst=Some(ValWord a) ->eval s src=Some(ValWord b) ->evaluate(StoreByte dst(LoadByte src),s)=(None,t) ->exists w,Yhv s b=Some w/\Yhv t a=Some w/\
forall other,other<>a ->Yhv t other=Yhv s other.
Proof.
intros D S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite D,S in Run;cbn[ValWord]in Run;fold(Yhv s b)in Run;destruct(Yhv s b)as[w|]eqn:Read;[|discriminate Run].
unfold mem_store_byte in Run;destruct(memory s(byte_align a))as[old]eqn:Old.
destruct(classical_dec(pred_set.IN(byte_align a)(memaddrs s)))as[Dom|];[|discriminate Run].
injection Run as<-;exists w;split;[reflexivity|].
assert(W:(w2w(w2w w:word 64):word 8)=w).
{ unfold w2w;rewrite w2n_n2w,N.mod_small;[apply n2w_w2n|pose proof(w2n_lt w)as W;change(dimword 8)with 256 in W;change(dimword 64)with 18446744073709551616;lia]. }
unfold Yhv,mem_load_byte;cbn[memory set_memory be memaddrs];rewrite W.
split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[|Bad];[|contradiction];destruct(classical_dec _)as[|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Same|];[|reflexivity];rewrite<-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply YbYH;congruence]]|reflexivity].
Qed.
End QaBG.
Module Q4Y.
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
Import QaBG.
Definition byte_offset(base:word 64)(j:N):=(base+n2w j)%w.
Definition copy_prefix {F} (initial now:state 64 F)dst src count:=
(forall j,j<count ->Yhv now(byte_offset dst j)=Yhv initial(byte_offset src j)) /\
(forall addr,(forall j,j<count ->addr<>byte_offset dst j) ->Yhv now addr=Yhv initial addr).
Lemma YbYJ {F} (s:state 64 F)dst src:copy_prefix s s dst src 0.
Proof. split;intros;[lia|reflexivity]. Qed.
Lemma YzB base j:w2n base+j<dimword 64 ->w2n(byte_offset base j)=w2n base+j.
Proof.
intro Fit;unfold byte_offset,word_add;rewrite !w2n_n2w;rewrite(N.mod_small j)by lia;apply N.mod_small;lia.
Qed.
Theorem YbYK {F} (initial s t:state 64 F)dst src size i de se:w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i<size ->copy_prefix initial s dst src i ->eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->evaluate(StoreByte de(LoadByte se),s)=(None,t) ->copy_prefix initial t dst src(i+1).
Proof.
intros D S Sep Small(Copied&Other)DE SE Run.
destruct(YbYI s t de se _ _ DE SE Run)as(w&Read&Write&Kept).
assert(Original:Yhv s(byte_offset src i)=Yhv initial(byte_offset src i)).
{ apply Other;intros j J E;apply(f_equal w2n)in E;rewrite !YzB in E by lia;lia. }
split.
- intros j J;destruct(N.eq_dec j i)as[->|Diff];[congruence|].
rewrite Kept;[apply Copied;lia|intro E;apply(f_equal w2n)in E;rewrite !YzB in E by lia;lia].
- intros addr Away;rewrite Kept;[apply Other;intros j J;apply Away;lia|apply Away;lia].
Qed.
End Q4Y.
Module QOB.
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
Import Qec QgZ Qos QAQ Qeo Qbc Q4I QIp Qa1 Ql2 QbM Qgu Qa34 QcJ.
Lemma YbYL {F} (s t:state 64 F)key:key<>strlit "b" ->evaluate(YIP,s)=(Some panSem.Break,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Diff E.
let p:=eval cbv[YIP Ysg Ya6D site Yi guestFn_htab_set panLang.body]in YIP in change YIP with p in E.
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
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(Yiq q eq_refl _ _ _ R)end.
Qed.
Definition YbYM {F} (s:state 64 F) (live:word 64->Prop) :=exists i p,Ya s(strlit "n")i/\ live i/\ Ya s(strlit "p")p/\ (p=n2w 0 \/live p).
Theorem YbYN {F} (s t:state 64 F)nodes bits live tag d:Yq8 s nodes bits live tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->YbYM s live ->evaluate(Ysg,s)=(None,t) ->YbYM t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->O B D Cut(i&p&I&Live&P&Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YBM(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as<-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YIP,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Yk8 res=true ->YbYM u live/\ Yq8 u nodes bits live tag/\ Ya u(strlit "nodes")nodes/\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag&Width&Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YabA(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt&_);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l&h&L&H&VL&VH&_).
destruct(YabA(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_& [->| ->]).
all:split;[lazymatch goal with|-YbYM(set_var _(ValWord ?child)_)_=>exists child,i end;split;[apply YaS|split;[assumption|split;[apply Yat;[discriminate|apply YaS]|auto]]]|].
all:split;[exact O|split];repeat(apply Yat;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions&Ou&Bu&Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as<-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(YbYL _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(YbYL _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
Import QZv QwP QaY Qay Qac.
End QOB.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb QlC Qy3.
Lemma YbYO {F} k e q(s t:state 64 F)p bytes ret:code s=Yh ->Yo s p ->w2n p<=w2n Yz ->eval s e=Some(ValWord bytes) ->evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)next,locals entry=locals s|+ (k,ValWord p) /\ memory entry=memory s/\
code entry=Yh/\ Yo entry next/\ w2n p+w2n bytes<=w2n next/\ w2n next<=w2n Yz/\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t/\ globals final=globals t.
Proof.
intros C Hp Fit V E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&final&A&L&Alloc&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C ltac:(reflexivity)Alloc)as(base&Start&Room&Lim& -> &Mem&G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yab p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Lemma YbYP {F} key off width q cap stride d(s t:state 64 F)tab heap ret:key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->off<88 -> (forall s:state 64 F,Yxe s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->YKf s tab heap cap stride ->evaluate(YaaN key off width q,s)=(Some(panSem.Return ret),t) ->exists next(w fin:state 64 F),YKf w tab next cap stride/\ w2n heap+(2*cap+1)*d<=w2n next/\
Yj w tab off=panSem.Word heap/\ (forall field,field+8<=88 ->field<>off ->Yj w tab field=Yj s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t/\ globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small(Code&T&Loc&N&Hp&Below&Limit)E.
destruct(YbYO key _ _ s t heap _ ret Code Hp Limit(Yabn _ _ _ _ _ N(Width _ Loc))E)as(u&fin&next&Lu&Mu&Cu&Hu&Space&Lim&Run&Result).
assert(U:Ya u(strlit "t")tab/\ Yxe u cap stride/\ Ya u(strlit "ncap") (n2w(2*cap)) /\ Ya u key heap).
{ destruct Loc as(Old&Str);unfold Yxe,Ya in*;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with|-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu&Locu&Nu&Dest).
destruct(Ydv _ _ _ _ _(Ymq(copy_call _ _ _)eq_refl)Run)as(v&Copy&Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key) (YeB off)_ heap((cap+1)*d)Cu Dest(YaaU _ _ _ _(proj1 Locu) (Width _ Locu))Small Room Copy)as(Lv&Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YAP(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Put&End).
destruct(YbK _ _ _(Var Local key)_ _(Ybe v _ _(n2w off)Tv)Dv Put)as(_&Slot&Other).
destruct(Ybl _ _ _ _ Put)as(Lw&Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:Yxe w cap stride)by(unfold Yxe,Ya in*;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold YKf;repeat first[assumption|solve[lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold Yj;rewrite Other,Outside,Mu;[reflexivity|left;rewrite Yq by(pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply Yds in Eq;[lia|change(field<18446744073709551616);lia|change(off<18446744073709551616);lia].
Qed.
Lemma YbYQ {F} (s t:state 64 F)tab heap cap stride ret:YKf s tab heap cap stride ->YjA cap stride ->YjK cap stride ->evaluate(YPK,s)=(Some(panSem.Return ret),t) ->
(YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Entry Fit Large E;unfold YPK in E.
pose proof Entry as(_&_&_&_&_&Low&_).
destruct(YbYP(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride s t tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto))Entry E)as(nodes&w&fin&Ew&KeyRoom&Key&KeepK&Run&Result&G1).
destruct(YbYP(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w fin tab nodes ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto))Ew Run)as(order&x&z&Ex&NodeRoom&Node&KeepN&Run2&Result2&G2).
destruct(YbYP(strlit "order")48(Const(n2w 8))_ cap stride 8 x z tab order ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto))Ex Run2)as(stop&y&last& (Cy&Ty&Loy&Ny&Hp&Ly&Limit) &OrderRoom&Ord&KeepO&Run3&Result3&G3).
assert(Last:forall f,f=24 \/f=32 \/f=40 \/f=48 ->Yj t tab f=Yj y tab f).
{ intros f Cases;pose proof(Yabq cap stride f ltac:(lia)ltac:(lia)y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3)as H.
unfold Yabl,Yj in*;rewrite<-Result,<-Result2,<-Result3,H;destruct(N.eqb_spec f 80);[lia|reflexivity]. }
assert(Heap:exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz).
{ exists stop;split;[|auto]. unfold Yo in*;rewrite<-G1,<-G2,<-G3.
rewrite(globals_check_sound _ YAP YaaO eq_refl y last _ Cy Run3);exact Hp. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold Yl5;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite(Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite(Last 40 ltac:(auto)),KeepO by lia;rewrite(Last 48 ltac:(auto));auto.
- rewrite(Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem YbYR {F} (s t:state 64 F)tab heap cap stride ret:code s=Yh ->Ya s(strlit "t")tab ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->YjA cap stride ->YjK cap stride ->evaluate(Yi guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old&z&R&Body& ->).
rewrite(Ydj _ _ _ _ T D C)in R;injection R as<-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&u&V&Tail& ->).
cbn[YaaP eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&R&End& ->).
rewrite(Ydj pre tab 8 _ Tp Ds S)in R;injection R as<-.
lazymatch type of End with evaluate(_,?st)=_=>apply(YbYQ st last tab heap cap stride ret);[|exact Fits|exact Large|exact End]end.
unfold YKf;repeat first[assumption|exact Code|exact Hp|split];unfold Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaBH.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QaBH.
Lemma YbYS {F} (s t:state 64 F)tab heap cap stride:code s=Yh ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->YjA cap stride ->YjK cap stride ->evaluate(Yuy,s)=(None,t) -> (YacG t tab heap cap stride/\ Yj t tab 24=Yj s tab 24) /\
exists stop,Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros C T(Hp&D&Cap&Ds&S)Low Lim Fit Large E;unfold Yuy in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite T in E;cbn[option.OPTION_BIND Basics.compose]in E.
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(Yi guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;try discriminate E.
destruct(clock s=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Yi guestFn_htab_grow,entry))as[[r|]u]eqn:R;[destruct r|];try discriminate E.
destruct(negb _)in E;try discriminate E;injection E as<-.
exact(YbYR entry u tab heap cap stride _ C ltac:(reflexivity)Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma YbYT {F} (s t:state 64 F)tab heap size stride pos cap:code s=Yh ->Ya s(strlit "t")tab ->Y1v s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->YjA cap stride ->YjK cap stride ->YacJ s tab size pos ->w2n pos<=2*cap ->size<=stride ->evaluate(Yuy,s)=(None,t) ->exists nodes order stop,YdI t tab heap nodes order pos size stride(2*cap) /\
Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Code T Head Low Lim Fit Large((Dl&Len) & (Dp&Pos) &Dom)P Width Run.
destruct(YbYS s t tab heap cap stride Code T Head Low Lim Fit Large Run)as(((nodes&order&Ranges&Start&Room&K&N&O) &Count) &stop&Hstop).
pose proof(Yabx _ _ _ _ _ _ Code T Head Low Lim Fit Large Run)as L.
pose proof(Yabw _ _ _ _ _ _ 8 ltac:(auto)Code T Head Low Lim Fit Large Run)as Str.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
destruct Head as(_&_&_&Ds&S);change(Yj t tab 8=Yj s tab 8)in Str.
exists nodes,order,stop;split;[|exact Hstop].
unfold YdI,Yan;repeat first[assumption|solve[rewrite Dt;apply Dom;auto]|solve[rewrite Dt;assumption]|solve[congruence]|split].
Qed.
Theorem YbYU {F} (s t:state 64 F)tab heap idx size stride pos cap ret:code s=Yh ->Ya s(strlit "t")tab ->Ydh s tab(n2w 0)idx cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->cap<dimword 64 ->YjA cap stride ->YjK cap stride ->YacJ s tab size pos ->cap<w2n idx<=2*cap ->w2n pos<=2*cap ->size<=stride ->size+32<dimword 64 ->evaluate(Yi guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists nodes order stop,YdI t tab heap nodes order pos size stride(2*cap) /\
Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots(Grow&Ix)P Width Size Run.
destruct(Head _ _(or_introl eq_refl))as(Df&F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn&Nv).
rewrite YabY in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f&last&Read&Body& ->).
rewrite(Ydj _ _ _ _ T Df F0)in Read;injection Read as<-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(G:eval one YH9=Some(ValWord(n2w 0)))by(unfold one;cbn[YH9 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YaZ5 _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n&finish&Read&Tail& ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydj _ _ _ _ T1 Dn Nv)in Read;injection Read as<-.
set(two:=set_var(strlit "next") (ValWord idx)one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
destruct(Ydv _ _ _ _ _(fun a b r R=>QcJ.Yiq(If Yz5 Yuy panLang.Skip)eq_refl a b _ R)Tail)as(u&Guard&End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc&C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds&S).
assert(H:Y1v two tab heap cap stride)by(unfold Y1v;auto).
assert(Test:eval two Yz5=Some(ValWord(n2w 1))).
{ unfold Yz5;cbn[eval];rewrite(Ydj two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")idx)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard;change(evaluate(Yuy,two)=(None,u))in Guard.
destruct(YbYT two u tab heap size stride pos cap Code T2 H Low Lim Fit Large Slots P Width Guard)as(nodes&order&stop&Layout&Hstop&Lstop&Limit).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Guard));exact T2).
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard) (Code:code two=Yh)).
assert(Gl:globals finish=globals u)by exact(globals_check_sound _ YAP YabW eq_refl u finish _ Cu End).
exists nodes,order,stop;split;[|split;[change(Yo finish stop);unfold Yo;rewrite Gl;exact Hstop|auto]].
pose proof Layout as(Ranges&Start&Room&Bound&W&Len&Str&K&N&Pos&O).
assert(Keep:forall f w,f<64 ->Yan u tab f w ->Yan finish tab f w).
{ intros f w B[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Dom|rewrite(Yabt u finish tab ret f B Tu End);exact Old]. }
change(YdI finish tab heap nodes order pos size stride(2*cap)).
unfold YdI;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split].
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QaBI.
Theorem YbYV {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->2<=cap ->cap<w2n next<=cap+1 ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->exists ns ord stop,ret=ValWord next/\ Yo t stop/\ w2n tab+88<=w2n stop/\ w2n stop<=w2n Yz/\
Ydh t tab(n2w 0) (next+n2w 1)%w(2*cap)stride/\
YdI t tab heap ns ord(pos+n2w 1)%w size stride(2*cap).
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:YjA cap stride/\ YjK cap stride).
{ unfold YjA,YjK;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacJ entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbYU entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(Yac2 entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold Yac0 in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YbWY pre fin tab next(n2w 0) (next+n2w 1)%w size stride heap ns ord pos(2*cap)value ret
Cp Tp(YaS _ _ _)Vp Header Lz ltac:(lia)ltac:(lia)Tail)as(Id&Gl&Hf&Lf).
exists ns,ord,stop;split;[exact Id|split;[change(Yo fin stop);unfold Yo;rewrite Gl;exact Hz|auto]].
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Definition Y7j {F} (s:state 64 F) (a b:word 64)size:=exists i x y,i<size/\ Yhv s(a+n2w i)%w=Some x/\Yhv s(b+n2w i)%w=Some y/\x<>y.
Lemma YbYW {F} (s:state 64 F)p w j:aligned 3 p ->memaddrs s p ->memory s p=Word w ->j<8 ->Yhv s(p+n2w j)%w=Some(get_byte(n2w j)w(be s)).
Proof.
intros Align Dom Cell J.
assert(A:byte_align(p+n2w j)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact J|change(j<18446744073709551616);lia]]. }
apply aligned_iff in Align;change(w2n p mod 8=0)in Align.
assert(L:w2n(p+n2w j)%w mod 8=j).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(w2n_lt p)as Fit;change(w2n p<18446744073709551616)in Fit.
rewrite(N.mod_small j)by lia;rewrite(N.mod_small(w2n p+j))by lia;rewrite N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
unfold Yhv,mem_load_byte;rewrite A,Cell;destruct(classical_dec _);[|contradiction].
f_equal;rewrite<-(get_byte_cycle(p+n2w j)%w _ _ ltac:(change(8<=64);lia));change(dimindex 64/8)with 8;rewrite L;reflexivity.
Qed.
Theorem YbYX {F} (s:state 64 F)a b off size x y:let p:=(a+n2w off)%w in let q:=(b+n2w off)%w in
off+8<=size ->aligned 3 p ->aligned 3 q ->memaddrs s p ->memaddrs s q ->memory s p=Word x ->memory s q=Word y ->x<>y ->Y7j s a b size.
Proof.
intros p q Room AP AQ DP DQ X Y Diff.
assert(W:exists j,j<8/\get_byte(n2w j)x(be s)<>get_byte(n2w j)y(be s)).
{ apply NNPP;intro None;apply Diff;apply(word_eq_of_get_byte _ _(be s));[split;[change(8<=64);lia|exists 8;reflexivity]|].
intros j B;apply NNPP;intros Neq;apply None;exists j;auto. }
destruct W as(j&Small&Ne);exists(off+j),(get_byte(n2w j)x(be s)),(get_byte(n2w j)y(be s));rewrite<-word_add_n2w,!WORD_ADD_ASSOC;fold p q.
split;[lia|split;[exact(YbYW _ _ _ _ AP DP X Small)|split;[exact(YbYW _ _ _ _ AQ DQ Y Small)|exact Ne]]].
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Lemma YbYY w:ordinaryDomain w ->aligned 3 w.
Proof.
unfold ordinaryDomain;intros D;apply pan_globalsProof.in_addresses in D as(i&E&Bound).
change(i<3888119741)in Bound;change(w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change(((2701131776+i*8)mod 18446744073709551616)mod 8=0).
rewrite(N.mod_small(2701131776+i*8))by lia;lia.
Qed.
Definition YbYZ(single:bool)(a:exp 64):=if single then LoadByte a else panLang.Load One a.
Lemma YbYa {F} (s:state 64 F)a b size off(single:bool)lhs rhs x y:memaddrs s=ordinaryDomain ->off+(if single then 1 else 8)<=size ->eval s lhs=Some(ValWord(a+n2w off)%w) ->eval s rhs=Some(ValWord(b+n2w off)%w) ->eval s(YbYZ single lhs)=Some(ValWord x) ->eval s(YbYZ single rhs)=Some(ValWord y) ->x<>y ->Y7j s a b size.
Proof.
intros Dom Room A B X Y Neq;destruct single;cbn[YbYZ eval]in X,Y;rewrite A in X;rewrite B in Y.
- cbn[ValWord]in X,Y;fold(Yhv s(a+n2w off)%w)in X;fold(Yhv s(b+n2w off)%w)in Y.
destruct(Yhv s(a+n2w off)%w)as[u|]eqn:U;[|discriminate X].
destruct(Yhv s(b+n2w off)%w)as[v|]eqn:V;[|discriminate Y].
exists off,u,v;split;[lia|split;[exact U|split;[exact V|]]];intros ->;apply Neq;injection X as<-;injection Y as<-;reflexivity.
- cbn[ValWord mem_load mem_load_f is_wf_shape]in X,Y.
destruct(classical_dec _)as[DA|]in X;[|discriminate X];destruct(classical_dec _)as[DB|]in Y;[|discriminate Y].
assert(C:memory s(a+n2w off)%w=Word x)by(destruct(memory s(a+n2w off)%w);injection X as<-;reflexivity);assert(D:memory s(b+n2w off)%w=Word y)by(destruct(memory s(b+n2w off)%w);injection Y as<-;reflexivity).
exact(YbYX _ _ _ _ _ _ _ Room(YbYY _(eq_ind _(fun f=>f(a+n2w off)%w)DA _ Dom))
(YbYY _(eq_ind _(fun f=>f(b+n2w off)%w)DB _ Dom))DA DB C D Neq).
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Import QaBL.
Definition YbYb(x y:exp 64):prog 64:=If(Cmp NotEqual x y)(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Lemma YbYc {F} x y q(s t:state 64 F):evaluate(Seq(YbYb x y)q,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
(exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\a<>b) \/evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(YbYb _ _))in Run;cbn[YbYb evaluate_body eval]in Run.
destruct(eval s x)as[[[a]| | ]|]eqn:X, (eval s y)as[[[b]| | ]|]eqn:Y;try discriminate Run.
cbn[ValWord word_cmp]in Run;destruct(bool_decide(a=b))eqn:Eq.
- right;change(evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run;exact Run.
- left;exists a,b;repeat split;intro Same;apply(proj2(bool_decide_spec _))in Same;congruence.
Qed.
Definition YbYd k off:=if off=?0 then Var Local k else QU.increment k(n2w off).
Lemma YbYe {F} (s:state 64 F)k a off:Ya s k a ->eval s(YbYd k off)=Some(ValWord(a+n2w off)%w).
Proof.
intros A;unfold YbYd;destruct(N.eqb_spec off 0)as[->|D];[rewrite(proj1 WORD_ADD_0);exact A|apply Ybe,A].
Qed.
Fixpoint fixed_comparisons(rows:list(bool*N)):prog 64:=match rows with[]=>panLang.Return(panLang.Const(n2w 1))|(single,off)::tl=>Seq(YbYb(YbYZ single(YbYd(strlit "a")off))
(YbYZ single(YbYd(strlit "b")off)))(fixed_comparisons tl)end.
Definition YbYf size rows:=forall(single:bool)off,List.In(single,off)rows ->off+(if single then 1 else 8)<=size.
Theorem YbYg {F} rows(s t:state 64 F)a b size:YbYf size rows ->memaddrs s=ordinaryDomain ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->evaluate(fixed_comparisons rows,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y7j s a b size.
Proof.
induction rows as[|[single off]tl IH];intros Fit Dom A B Run.
- cbn[fixed_comparisons]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- destruct(YbYc _ _ _ _ _ Run)as[(x&y&X&Y&Ne)|Next].
+exact(YbYa _ _ _ _ _ _ _ _ _ _ Dom(Fit _ _(or_introl eq_refl))
(YbYe s _ a off A)(YbYe s _ b off B)X Y Ne).
+apply IH;try assumption;intros k idx In;exact(Fit k idx(or_intror In)).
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Import QaBL QaBM Qa2w.
Definition YbYh:list(bool*N):=[(false,0);(false,8);(true,16);(true,17);(true,18);(true,19)].
Definition YbYi:list(bool*N):=[(false,0);(false,8);(false,16);(false,24);(false,32);(false,40);(true,48);(true,49);(true,50);(true,51)].
Definition size_guard size:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w size)):exp 64.
Example account_comparison_shape:cmp20=If(size_guard 20)(fixed_comparisons YbYh)panLang.Skip.
Proof. reflexivity. Qed.
Example storage_comparison_shape:cmp52=If(size_guard 52)(fixed_comparisons YbYi)panLang.Skip.
Proof. reflexivity. Qed.
Lemma YbYj {F} rows(s t:state 64 F):evaluate(fixed_comparisons rows,s)<>(None,t).
Proof.
induction rows as[|[single off]tl IH];cbn[fixed_comparisons];intro Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(YbYb _ _))in Run;cbn[evaluate_body YbYb]in Run.
destruct(eval s _)as[[[w]| | ]|];try discriminate Run;destruct(negb _).
+rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
+exact(IH Run).
Qed.
Lemma YbYk {F} p q(s:state 64 F):
(forall t,evaluate(p,s)<>(None,t)) ->evaluate(Seq p q,s)=evaluate(p,s).
Proof.
intros Done;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[reflexivity|contradiction(Done u eq_refl)].
Qed.
Lemma if_one {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite E;reflexivity. Qed.
Lemma YVd {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite E;reflexivity. Qed.
Lemma YbYl {F} p q(s:state 64 F)v:evaluate(p,s)=v ->(forall t,v<>(None,t)) ->evaluate(Seq p q,s)=v.
Proof. intros E Exit;rewrite YbYk;[exact E|rewrite E;exact Exit]. Qed.
Lemma YbYm {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->evaluate(Seq p q,s)=evaluate(q,s).
Proof. intros E;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,E;reflexivity. Qed.
Lemma YbYn {F} (s:state 64 F)w k:Ya s(strlit "n")w ->eval s(size_guard k)=Some(ValWord(if bool_decide(w=n2w k)then n2w 1 else n2w 0)).
Proof. intros N;cbn[size_guard eval];rewrite N;reflexivity. Qed.
Definition YbYo:=Seq cmp20(Seq cmp32(Seq cmp52(Seq(chunk ci cn 32(wide_block YQB))(chunk ci cn 8(word_block YQB))))).
Lemma YbYp {F} (s:state 64 F):Ya s(strlit "n")(n2w 20) ->evaluate(YbYo,s)=evaluate(fixed_comparisons YbYh,s).
Proof.
intro N;unfold YbYo;rewrite account_comparison_shape;apply YbYl;[apply if_one;rewrite(YbYn _ _ _ N);reflexivity|apply YbYj].
Qed.
Lemma YbYq {F} (s:state 64 F):Ya s(strlit "n")(n2w 52) ->evaluate(YbYo,s)=evaluate(fixed_comparisons YbYi,s).
Proof.
intro N;unfold YbYo;rewrite account_comparison_shape;rewrite YbYm by(rewrite YVd;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(YbYn _ _ _ N);reflexivity]).
change cmp32 with(If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
rewrite YbYm by(rewrite YVd;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(YbYn _ _ _ N);reflexivity]).
rewrite storage_comparison_shape;apply YbYl;[apply if_one;rewrite(YbYn _ _ _ N);reflexivity|apply YbYj].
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Import QaBL QaBM Qa2w QaBN.
Definition YbYr k off:exp 64:=Op Add(if off=?0 then[Var Local k;Var Local ci]else[Var Local k;Var Local ci;panLang.Const(n2w off)]).
Lemma YbYs {F} (s:state 64 F)k a i off:Ya s k a ->Ya s ci(n2w i) ->eval s(YbYr k off)=Some(ValWord(a+n2w(i+off))%w).
Proof.
intros A I;unfold YbYr;destruct(N.eqb_spec off 0)as[->|NZ];cbn[eval extra.OPT_MMAP];rewrite A,I.
- change(Some(ValWord(a+(n2w i+n2w 0))%w)=Some(ValWord(a+n2w(i+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(a+(n2w i+(n2w off+n2w 0)))%w)=Some(ValWord(a+n2w(i+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint streaming_checks(offs:list N) (d:N):prog 64:=match offs with[]=>Assign Local ci(QU.increment ci(n2w d))
|off::tl=>Seq(YbYb(LoadByte(YbYr(strlit "a")off))
(LoadByte(YbYr(strlit "b")off)))(streaming_checks tl d)end.
Definition YbYt:list N:=[0;1;2;3;4;5;6;7].
Lemma YbYu {F} offs(s t:state 64 F)a b d i size:
(forall off,List.In off offs ->off<d) ->i+d<=size ->memaddrs s=ordinaryDomain ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s ci(n2w i) ->evaluate(streaming_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y7j s a b size.
Proof.
induction offs as[|off tl IH];intros Fit Room Dom A B I Run.
- cbn[streaming_checks]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval _ _)in Run;[destruct(is_valid_value _ _ _ _)in Run|];discriminate Run.
- destruct(YbYc _ _ _ _ _ Run)as[(x&y&X&Y&Ne)|Next].
+assert(O:off<d)by(apply Fit;left;reflexivity).
exact(YbYa s a b size(i+off)true _ _ x y Dom ltac:(change(i+off+1<=size);lia)
(YbYs _ _ _ _ _ A I)(YbYs _ _ _ _ _ B I)X Y Ne).
+apply IH;try assumption;intros j V;apply Fit;right;exact V.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Import QaBL QaBM Qa2w QaBN QaBO Qac QaO.
Lemma YbYv {F} (s t:state 64 F)a b size:Yl t=Yl s ->Y7j t a b size ->Y7j s a b size.
Proof.
intros Fr;unfold Y7j,Yhv;rewrite(f_equal(@memory 64 F)Fr:memory t=memory s),
(f_equal(@memaddrs 64 F)Fr:memaddrs t=memaddrs s),(f_equal(@be 64 F)Fr:be t=be s);auto.
Qed.
Lemma YbYw {F} (body:prog 64)offs d full(s t:state 64 F)a b i size:body=streaming_checks offs d ->(forall off,List.In off offs ->off<d) ->counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->framed(strlit "a")body=true ->framed(strlit "b")body=true ->YlJ(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=size ->cursor s ci cn i size ->evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y7j s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s)as fuel;revert s Heqfuel i.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YY9 _ _ _ _ _ _ _ Cur Le Fit Unit)in Run.
destruct(N.leb_spec(i+d)size)as[Room|];[|discriminate Run].
cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run;destruct(clock s=?0)eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as(I&Len);pose proof(Yo2 _ _ _ Inc(dec_clock s)_ I)as Next.
pose proof(Yo2 _ _ _ Keep(dec_clock s)_ Len)as Same.
destruct(evaluate(body,dec_clock s))as[[rr|]u]eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(YbYu _(dec_clock s)_ _ _ _ _ _ Fits Room(proj2 Map)A B I Step).
- pose proof(@YCt F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)body RO(dec_clock s)u _(proj1 Map)Step)as Frame.
apply(YbYv s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock dec_clock set_clock]in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0)in Same.
eapply(IH(clock u)ltac:(lia)u eq_refl(i+d) (YQ _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+unfold Ya;rewrite(Ybi _ _ FA _ _ _ Step Logic.I);exact A.
+unfold Ya;rewrite(Ybi _ _ FB _ _ _ Step Logic.I);exact B.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Import QaBL QaBM Qa2w QaBN QaBO Qac QaO QaBP.
Theorem YbYx {F} (s t:state 64 F)a b i size:mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->i<=size ->size+8<dimword 64 ->cursor s ci cn i size ->evaluate(scan_suffix ci cn YQB,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y7j s a b size.
Proof.
intros M A B Bound Fit Cur Run;destruct YaZj as(_&_&Group&Last).
set(g:=chunk ci cn 8(byte_block YQB)).
pose proof(YaZh i size 8 true _ Bound ltac:(lia)Fit ltac:(discriminate)Group s Cur)as Post.
change(evaluate(Seq g(Seq(While(chunk_guard ci cn 1 false)(last_byte YQB)) (panLang.Return(panLang.Const(n2w 1)))),s)=(Some(panSem.Return(ValWord(n2w 0))),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;fold g in Post.
destruct(evaluate(g,s))as[[r|]u]eqn:Loop.
- injection Run as R End;subst r u.
exact(YbYw(byte_block YQB)YbYt 8 true s t a b i size eq_refl
ltac:(intros off In;cbn[YbYt List.In]in In;lia)eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(discriminate)Fit M A B Bound Cur Loop).
- unfold g,chunk in Loop;rewrite Loop in Post;specialize(proj2 Post eq_refl)as Next.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While(chunk_guard ci cn 1 false)(last_byte YQB),u))as[[r|]z]eqn:Tail.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run. }
injection Run as R End;subst r z.
pose proof(@YCt F _(fun y=>y) (fun _=>false)ltac:(intros f Bad;discriminate Bad)g eq_refl s u _(proj1 M)Loop)as Frame.
apply(YbYv s u _ _ _ Frame).
refine(YbYw(last_byte YQB) [0]1 false u t a b(YAO i size 8)size eq_refl
ltac:(intros off[Eq|Bad];[subst;reflexivity|contradiction])eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(auto)ltac:(lia)
(YQ _ _ _ _ Loop M)_ _(Ya0X _ _ _ Bound)Next Tail).
+unfold Ya;rewrite(Ybi(strlit "a")g eq_refl _ _ _ Loop Logic.I);exact A.
+unfold Ya;rewrite(Ybi(strlit "b")g eq_refl _ _ _ Loop Logic.I);exact B.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qec QJk Qsw Qa1 QaY Qdf QaB8 Qa35 QaB9 Qac Qbc QaO QaBA QjY.
Import alignment byte.
Import QaBK.
Import SourceSemantics Parameters.
Import QaBL QaBM Qa2w QaBN QaBO Qac QaO QaBP QaBQ QaBF.
Theorem YbYy {F} (s t:state 64 F)a b size:mapped s ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->Ya s cn(n2w size) ->
(size=20 \/size=52) ->evaluate(Yi guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->Y7j s a b size.
Proof.
intros M A B Len Width Run;rewrite<-YaZf in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(zero&fin& [= <-] &Body&_).
set(st:=set_var ci(ValWord(n2w 0))s)in*.
assert(AS:Ya st(strlit "a")a)by(apply Yat;[discriminate|exact A]).
assert(BS:Ya st(strlit "b")b)by(apply Yat;[discriminate|exact B]).
assert(LS:Ya st cn(n2w size))by(apply Yat;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test YQB)YbYo panLang.Skip)(scan_suffix ci cn YQB),st)=(Some(panSem.Return(ValWord(n2w 0))),fin))in Body.
apply(YbYv s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body.
destruct(eval st(alignment_test YQB))as[[[flag]| | ]|];try discriminate Body;destruct(negb _).
- destruct Width as[->| ->].
+rewrite(YbYp st LS)in Body;destruct(evaluate(fixed_comparisons YbYh,st))as[[rr|]u]eqn:E;
[injection Body as ->_|contradiction(YbYj _ _ _ E)].
apply(YbYg YbYh st u a b 20);[intros single off In;cbn[YbYh List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;vm_compute;discriminate||reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
+rewrite(YbYq st LS)in Body;destruct(evaluate(fixed_comparisons YbYi,st))as[[rr|]u]eqn:E;
[injection Body as ->_|contradiction(YbYj _ _ _ E)].
apply(YbYg YbYi st u a b 52);[intros single off In;cbn[YbYi List.In]in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;vm_compute;discriminate||reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body;apply(YbYx st fin a b 0 size M AS BS(N.le_0_l _)ltac:(destruct Width as[->| ->];reflexivity) (conj(YaS _ _ _)LS)Body).
Qed.
End QaBR.
Module Qlu.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 QOB QZv QgZ.
Import QaBJ Qa37 Qa35 QJk QwP Qa0B Qou Q26 Qac QaO QaBR QaBK QaBF QaBP QaB8 QaBA QjY.
Definition YcU {F} (s:state 64 F)addr(d:word 64):=option_map(fun byte=>Y9u(w2n byte)(w2n d mod 8))(Yhv s(addr+n2w(w2n d/8))%w).
End Qlu.
Module Q3d.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QaB7 Qy5.
Import alignment.
Import Qk0 Q3w QaBB Q4Y QjY Qlu.
Definition YbYz(order:word 64)cap key:=w2n order+(cap+1)*8<=w2n(key:word 64).
End Q3d.
Module QfF.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QaB7 Qy5.
Import alignment.
Import Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm Qph QLC.
Lemma YbZ0 {F} (s t:state 64 F)tab keys(nodes:word 64)idx stride size:code s=Yh ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 32)%w ->Yj s tab 32=panSem.Word keys ->Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->w2n tab+88<=w2n keys ->w2n keys+idx*stride+size<=w2n nodes ->w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->evaluate(Y7R,s)=(None,t) ->locals t=locals s/\ (forall off,off+8<=88 ->Yj t tab off=Yj s tab off) /\
(forall a,w2n nodes<=w2n a \/w2n a+8<=w2n tab ->memory t a=memory s a) /\
QcT.YbM s Y7R(49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert(D:eval s YZN=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YZN;cbn[eval extra.OPT_MMAP];rewrite(Ydj _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YZN(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;pose proof(w2n_lt nodes);lia)Run)as(Loc&O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,Yq by(pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof(YaZA s YZN(Var Local(strlit "key")) (Var Local(strlit "klen"))size C Len Fit)as Price.
replace(49+96*(size/8+size mod 8))with(11+(38+96*(size/8+size mod 8)))by lia;exact Price.
Qed.
Lemma YbZ1 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzI s tab idx size stride keys nodes order pos cap ->evaluate(Y1G,s)=(Some(panSem.Return ret),t) ->forall a,w2n nodes<=w2n a \/w2n a+8<=w2n tab ->~YVh nodes idx a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydj _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydj _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydv _ _ _ _ _(Ymq Y7R eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbZ0 two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&Upper&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact(YbXm u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores a Out Dist CountDist).
Qed.
Lemma YbZ2 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall a,w2n nodes<=w2n a \/w2n a+8<=w2n tab ->~YVh nodes next a ->a<>Yfq order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YbZ1 pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp(YYe pre tab keys nodes order pos size stride cap next LayoutP Ix)Tail a Above Out Entry CountDist).
Qed.
Definition YzT(tab order:word 64)cap(key:word 64)size:=YbYz order cap key \/w2n key+size+7<=w2n tab.
Lemma YbZ3 tab nodes order cap key size:Yl5 tab nodes order cap ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->forall j,j<size ->let a:=byte_align(byte_offset key j)in(w2n nodes<=w2n a \/w2n a+8<=w2n tab) /\YbY3 tab nodes cap a/\
forall pos,w2n pos<=cap ->a<>Yfq order pos.
Proof.
intros(Header&Room&Lim)Above Fit j J a;unfold YzT,YbYz in Above.
assert(Cell:w2n a=(w2n key+j)/8*8)by(unfold a,byte_align;rewrite w2n_align,YzB by lia;reflexivity).
split;[lia|split;[split|]].
- intros off O Eq;apply(f_equal w2n)in Eq;rewrite(Yq tab off ltac:(pose proof(w2n_lt nodes);lia))in Eq;lia.
- intros idx off B O Eq;apply(f_equal w2n)in Eq;assert(Small:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(Yri nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia)B ltac:(lia))in Eq;lia.
- intros pos Pos Eq;apply(f_equal w2n)in Eq;rewrite(YMW _ _ _ Lim Pos)in Eq;lia.
Qed.
Theorem YbZ4 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->YzT tab order cap key size ->w2n key+size<=dimword 64 ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall d,w2n d<size*8 ->YcU t key d=YcU s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YbZ3 _ _ _ _ _ _(proj1 Layout)Above Fit j J)as(Lo& (Header&Nodes) &Ord).
pose proof(YbZ2 _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run)as Frame.
unfold YcU;fold j;f_equal;apply(YbY5 _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off&In&Eq);apply(Nodes next off Next ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End QfF.
Module Q4t.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27.
Lemma YbZ5 {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j off:Yl5 tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->off<32 ->off<>0 ->(off<>8/\off<>16 \/j<>ni/\j<>p) ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes j(n2w off))=memory s(YbQ nodes j(n2w off)).
Proof.
intros(Low&Room&Limit)BI BL BN BP BJ Small NZ Kind T Read I L N P Run.
destruct(YbXp _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbQ nodes j(n2w off)))as[Same|(w&Val&In)];[exact Same|exfalso].
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>YbQ nodes j(n2w off))by(apply(Yzd tab nodes cap j(n2w off)56 Sep BJ);[rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]|reflexivity]).
unfold YP8 in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbQ _ ?i(n2w ?k)=_=>pose proof(YbXi nodes order cap i j k off Room ltac:(assumption)BJ ltac:(reflexivity)Small Eq)as[EI EO];intuition congruence end.
Qed.
End Q4t.
Module QK3.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl.
Lemma link_value {F} (s:state 64 F)nodes i off w:Yft s nodes i off w ->Ykl s nodes i off=w.
Proof. unfold Yft,Ykl;intros E;rewrite E;reflexivity. Qed.
End QK3.
Module Q4f.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n Qhm QaO.
Definition YbZ6 {F} (s:state 64 F)tab ni:=Ya s(strlit "t")tab/\Ya s(strlit "ni")ni/\Ya s(strlit "p")(n2w 0).
Definition YbZ7 {F} p tab ni:=forall(s t:state 64 F)ret,YbZ6 s tab ni ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 56=Word ni.
Lemma YbZ8 {F} head tail tab ni:all_returns(fun _=>false)head=true ->framed(strlit "t")head=true ->framed(strlit "ni")head=true ->framed(strlit "p")head=true ->
@YbZ7 F tail tab ni ->@YbZ7 F(Seq head tail)tab ni.
Proof.
intros No FT FI FP Post s t ret(T&I&P)Run.
destruct(Ydv head tail s t ret(YMo(fun _=>false) (fun _=>False)ltac:(intros;discriminate)head No)Run)as(u&H&E);apply(Post u t ret);[|exact E].
unfold YbZ6,Ya in*;rewrite(Ybi _ _ FT s u None H Logic.I),
(Ybi _ _ FI s u None H Logic.I),(Ybi _ _ FP s u None H Logic.I);auto.
Qed.
Definition YbZ9:=site[right_seq;right_seq;right_seq;right_seq]Y0k.
Lemma YbZA {F} tab ni:@YbZ7 F YbZ9 tab ni.
Proof.
intros s t ret(T&I&P)Run.
change(evaluate(Seq(site[left_seq]YbZ9) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ydv _ _ _ _ _(YMo(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (site[left_seq]YbZ9)eq_refl)Run)as(u&Write&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
change(evaluate(If(Cmp Equal(Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site[left_seq]YbZ9 with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u))in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body eval]in Write;rewrite P in Write.
change(evaluate(Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")),s)=(None,u))in Write.
exact(proj1(proj2(YbK s u _(Var Local(strlit "ni"))_ _(Ybe _ _ _(n2w 56)T)I Write))).
Qed.
Lemma YbZB {F} tab ni:@YbZ7 F Y0k tab ni.
Proof.
let p:=eval cbv[Y0k YuB Yox YjH site Yi guestFn_htab_set panLang.body]in Y0k in change(@YbZ7 F p tab ni).
do 4(apply YbZ8;[reflexivity|reflexivity|reflexivity|reflexivity|]).
apply YbZA.
Qed.
Theorem YbZC {F} (s t:state 64 F)tab nodes ni ret:YbZ6 s tab ni ->eval s(YeB 40)=Some(ValWord nodes) ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->Yj t tab 56=Word ni.
Proof.
intros(T&I&P)Read Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(YeB 40))Y0k,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
eapply YbZB;[|exact Run];unfold YbZ6;repeat split;apply Yat;[discriminate|exact T|discriminate|exact I|discriminate|exact P].
Qed.
End Q4f.
Module Q56.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC QjQ QgZ Qjl Q4t QK3 Q4f Qk0 Q27.
Lemma YbZD {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j:Yl5 tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->memory t(Yfq order j)=memory s(Yfq order j).
Proof.
intros Layout BI BL BN BP BJ T Read I L N P Run.
destruct(YbXp _ _ _ _ _ _ _ _ _ T Read I L N P Run(Yfq order j))as[Same|(w&Val&In)];[exact Same|exfalso].
pose proof Layout as(Low&Room&Limit).
assert(Hdr:(tab+n2w 56)%w<>Yfq order j).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(YMW _ _ _ Limit BJ)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64))with 56 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia. }
unfold YP8 in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:first[contradiction|match type of Eq with YbQ _ ?i(n2w ?k)=_=>exact(proj1(YbXF tab nodes order cap i i j k Layout ltac:(assumption)ltac:(assumption)BJ ltac:(reflexivity))Eq)end].
Qed.
End Q56.
Module Q57.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaAj Qx0.
Lemma YbZE {F} fields(s t:state 64 F)nodes idx bit ret:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "bit")bit ->evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->forall k,List.In k(map fst fields) ->memaddrs s(YbQ nodes idx(n2w k)).
Proof.
revert s;induction fields as[|[off use_bit]tl IH];intros s Ns I Bit Run k In;[contradiction|].
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Body).
pose proof(proj1(Ybl _ _ _ _ Put))as Lu.
destruct In as[<-|In].
- assert(V:eval s(if use_bit then Var Local(strlit "bit")else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0)))by(destruct use_bit;[exact Bit|reflexivity]).
exact(proj1(YbK _ _ _ _ _ _(YCo s _ _ _(n2w off)Ns I)V Put)).
- rewrite<-(proj1(evaluate_invariants _ _ _ _ Put)).
apply(IH u ltac:(unfold Ya;rewrite Lu;exact Ns)ltac:(unfold Ya;rewrite Lu;exact I)ltac:(unfold Ya;rewrite Lu;exact Bit)Body k In).
Qed.
Theorem YbZF {F} (s t:state 64 F)tab nodes next cap bit ret:code s=Yh ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->YEd s tab next cap ->w2n next<=w2n cap ->Yan s tab 40 nodes ->evaluate(Yi guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->forall k,List.In k[0;8;16;24] ->memaddrs s(YbQ nodes next(n2w k)).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y3p,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaZ9 entry z tab next cap id eq_refl Head Bound Call)as(-> &Count&Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydj _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w)by(intro Eq;pose proof(proj1(Yds tab 40 64 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->);change(eval pre(YeB 40)=Some v)in Get;rewrite Read in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
intros k In;change(memaddrs entry(YbQ nodes next(n2w k)));rewrite<-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(YbQ nodes next(n2w k))).
apply(YbZE YbVz stores last nodes next bit ret ltac:(apply YaS)ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init k In).
Qed.
End Q57.
Module Q7N.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi QaB7 Qy5 Q3w QJC Qk0 Qx4.
Theorem YbZG {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbQ nodes i(n2w off))=memory s(YbQ nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(Yfq order j)=memory s(Yfq order j)).
Proof.
intros M T V H B P Lay Run;pose proof(YbXo _ _ _ _ _ _ _ _ _ _ _ _ _ M T V H B P Lay Run)as Keep.
pose proof(proj1 Lay)as R;pose proof R as(Lo&NR&OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(YbQ nodes i(n2w off)))by(rewrite(Yri nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YbXF tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k&In&Eq);apply D;exact(proj1(YbXi nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Yfq order j)=w2n order+w2n j*8)by exact(YMW _ _ _ OR J).
assert(A:w2n nodes<=w2n(Yfq order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+intros(k&In&Eq);apply(proj1(YbXF tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YMW _ pos _ OR ltac:(lia))in Eq;lia.
Qed.
End Q7N.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qdi QLC QOa QaZ Qec QaAi Qx0 Q3w.
Theorem YbZH {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydh s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdI s tab keys nodes order pos size stride cap ->evaluate(Yi guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall off w,off+8<=88 ->off<>24 ->off<>64 ->Yan s tab off w ->Yan t tab off w.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3t in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new_node")=Some([(strlit "t",One)],(Yi guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YEd entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWX entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yh)by(change(code z=Yh);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Yds in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydh pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdI pre tab keys nodes order pos size stride cap).
{ unfold YdI;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros off w Limit CountOff NextOff Slot.
pose proof(YYe pre tab keys nodes order pos size stride cap next LayoutP Ix)as Lp.
destruct(YacC pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Lp Tail)as(_&Frame).
destruct(Post off w Limit NextOff Slot)as(Domain&Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Domain|change(Yj fin tab off=Word w);rewrite Frame by assumption;exact Cell].
Qed.
End QaBS.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f.
Lemma YbZI {F} (s t:state 64 F)tab nodes order cap ni nl n p ret i off child:Yl5 tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n i<=cap ->i<>ni ->(off=8 \/off=16) ->YkP s nodes i off child ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->YkP t nodes i off child \/(i=p/\YkP t nodes i off ni).
Proof.
intros(Hdr&Room&Lim)BI BL BN BP Index Fresh O(V&D)T Read I L N P Run.
assert(D':memaddrs t(YbQ nodes i(n2w off)))by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
destruct(YbXp _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbQ nodes i(n2w off)))as[Same|(w&Hit&In)].
{ left;split;[unfold Yft;rewrite Same;exact V|exact D']. }
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
unfold YP8 in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as W;apply(f_equal fst)in Eq;cbn[snd]in W;cbn[fst]in Eq;subst w.
all:try match type of Eq with YbQ _ ?idx(n2w ?k)=_=>destruct(YbXi nodes order cap idx i k off Room ltac:(assumption)Index ltac:(reflexivity)ltac:(lia)Eq)as(Same&Offset);first[solve[exfalso;intuition congruence]|right;split;[symmetry;exact Same|split;assumption]]end.
exfalso;apply(Yzd tab nodes cap i(n2w off)56 Sep Index);[destruct O as[->| ->];reflexivity|reflexivity|exact Eq].
Qed.
End QaBT.
Module QLU.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f QaBT.
Definition Ykb(live:word 64->Prop)ni nl i:=live i \/i=ni \/i=nl.
Definition Ylo(tag:word 64->word 64)ni nl d bits i:=if decide(i=ni)then d else if decide(i=nl)then bits else tag i.
Theorem YbZJ {F} (s t:state 64 F)tab nodes order cap ni nl n p d bits live tag ret:Yl5 tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->ni<>nl ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->Yq8 s nodes bits live tag ->YkP s nodes ni 24 d ->YkP s nodes nl 24 bits ->memaddrs s(YbQ nodes ni(n2w 8)) ->memaddrs s(YbQ nodes ni(n2w 16)) ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->Yq8 t nodes bits(Ykb live ni nl)(Ylo tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP Fresh Free Sub Bound Parent Strict Tree NT LT D8 D16 T Read I L N P Run.
pose proof(Bound n Sub)as BN;pose proof(proj1(proj2(Tree n Sub)))as End.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Tags:forall i v,w2n i<=cap ->YkP s nodes i 24 v ->YkP t nodes i 24 v).
{ intros i v B(Val&M);split;[unfold Yft;rewrite(YbZ5 s t tab nodes order cap ni nl n p ret i 24 Range BI BL BN BP B eq_refl ltac:(discriminate)ltac:(left;split;discriminate)T Read I L N P Run);exact Val|rewrite Dom;exact M]. }
set(live':=Ykb live ni nl);set(tag':=Ylo tag ni nl d bits).
assert(Old:forall i,live i ->tag' i=tag i)by(intros i V;unfold tag',Ylo;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d)by(unfold tag',Ylo;destruct(decide _);congruence).
assert(Leaf:tag' nl=bits)by(unfold tag',Ylo;repeat destruct(decide _);congruence).
assert(VI:live' ni)by(unfold live',Ykb;auto).
assert(VL:live' nl)by(unfold live',Ykb;auto).
assert(VN:live' n)by(unfold live',Ykb;auto).
intros i[Live|[->| ->]].
- rewrite Old by exact Live;destruct(Tree i Live)as(Tag&Upper&Children).
split;[apply Tags;[apply Bound;exact Live|exact Tag]|split;[exact Upper|]].
intro Branch;destruct(Children Branch)as(l&h&EL&EH&LL&LH&LtL&LtH).
assert(Child:forall off c,off=8 \/off=16 ->YkP s nodes i off c ->live c ->w2n(tag i)<w2n(tag c) ->exists child,YkP t nodes i off child/\ live' child/\w2n(tag i)<w2n(tag' child)).
{ intros off c Port Field LC Lt;destruct(YbZI s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP(Bound i Live)ltac:(intro Eq;apply Fresh;rewrite<-Eq;exact Live)Port Field T Read I L N P Run)as[Same|(-> &Replacement)].
- exists c;rewrite Old by exact LC;unfold live',Ykb;auto.
- exists ni;rewrite New;auto. }
destruct(Child 8 l(or_introl eq_refl)EL LL LtL)as(l' &Left&LLive&Lrank).
destruct(Child 16 h(or_intror eq_refl)EH LH LtH)as(h' &Right&HLive&Hrank).
exists l',h';auto 8.
- rewrite New;split;[exact(Tags _ _ BI NT)|split;[lia|intros _]].
destruct(YbXj s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist
ltac:(intro Eq;apply Fresh;rewrite Eq;exact Sub)ltac:(intro Eq;apply Free;rewrite Eq;exact Sub)NP T Read I L N P Run)as(_&_&_&Branches&_).
destruct Branches as[(A&B)|(A&B)];[exists nl,n|exists n,nl];rewrite Leaf,(Old n Sub);unfold YkP;rewrite Dom;intuition lia.
- rewrite Leaf;split;[exact(Tags _ _ BL LT)|split;[reflexivity|contradiction]].
Qed.
End QLU.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 QjQ Q3n QJC Q27.
Lemma YbZK {F} (s t:state 64 F)tab nodes order cap ni nl n p ret j:Yl5 tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->j<>ni ->j<>nl ->j<>n ->Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YuB,s)=(Some(panSem.Return ret),t) ->memory t(YbQ nodes j(n2w 0))=memory s(YbQ nodes j(n2w 0)).
Proof.
intros(Low&Room&Limit)BI BL BN BP BJ DI DL DN T Read I L N P Run.
destruct(YbXp _ _ _ _ _ _ _ _ _ T Read I L N P Run(YbQ nodes j(n2w 0)))as[Same|(w&Val&In)];[exact Same|exfalso].
assert(Sep:Yvj tab nodes cap)by(unfold Yvj;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>YbQ nodes j(n2w 0))by(apply(Yzd tab nodes cap j(n2w 0)56 Sep BJ);reflexivity).
unfold YP8 in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbQ _ ?i(n2w ?k)=_=>pose proof(YbXi nodes order cap i j k 0 Room ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];intuition congruence end.
Qed.
End QaBU.
