From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0007 ProofBatch0047 ProofBatch0054 ProofBatch0030 ProofBatch0009 ProofBatch0004 ProofBatch0019 ProofBatch0016 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0013 ProofBatch0015 ProofBatch0037 ProofBatch0042 ProofBatch0036 ProofBatch0024 ProofBatch0023 ProofBatch0056 ProofBatch0027 ProofBatch0003 ProofBatch0006 ProofBatch0011 ProofBatch0012 ProofBatch0026 ProofBatch0020 ProofBatch0001 ProofBatch0031 ProofBatch0028 ProofBatch0046 ProofBatch0045 ProofBatch0035 ProofBatch0043 ProofBatch0025 ProofBatch0008 ProofBatch0029 ProofBatch0038 ProofBatch0053 ProofBatch0049 ProofBatch0034 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0051 ProofBatch0044 ProofBatch0041 ProofBatch0033 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qer.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL QbWO Qam Qbp.
Fixpoint effect_function(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP Yi f with Some(_,(body,_))=>Yd9(effect_function boundary n)body|None=>false end end.
Definition YvU boundary fuel op:=match YfR op dispatcher with
| Some(_,Some p)=>Yd9(effect_function boundary fuel)p|_=>false end.
Local Opaque Yi guestAst dispatcher arithmetic_reader arithmetic_read_only YeM evaluate.
Section opcode_effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis M:mapped start.
Lemma Yoq fuel:forall site f args,effect_function boundary fuel f=true ->YJ site f args ->YcC root start P site f args.
Proof using Type*.
induction fuel as[|n IH];intros site f args Check Here;cbn[effect_function]in Check;destruct(boundary f)eqn:Action.
1,3:exact(writers site f args Action Here).
1:discriminate Check.
intros x p ls rt r t At Px Enter Run Flow;destruct(FLOOKUP Yi f)as[[params[b sh]]|]eqn:Fn in Check;[|discriminate Check].
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Inside:reached root start b(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
apply(YtX root start P transfer _ IH M b Check _ r t Inside(transfer x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Px)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Theorem Ybo4 fuel op s t r:
YvU boundary fuel op=true ->Ya s(strlit "op")op ->reached root start dispatcher s ->P s ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof using Type*.
intros Check Arg At Prior Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[j[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
pose proof(YdVY root start s op Arg dispatcher j p R At)as Site.
destruct(YkK _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
apply(YtX root start P transfer _(Yoq fuel)M p Check s r t Site Prior Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End opcode_effects.
End Qer.

Module Qd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Definition YcE f:=Ydv Y5Y f || bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "stack_push").
Definition YbBo {F}(s:state 64 F)ev:=exists base sp cap fp top,
Yj s ev 8=panSem.Word base /\Yj s ev 16=panSem.Word sp /\Yj s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\
scratchStart<=w2n base /\w2n base+32*w2n cap<dimword 64 /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top.
Lemma YB4 {F}(s:state 64 F)args b ls rt:
code s=Yi ->QJ.entry_call s(strlit "stack_push")args b ls rt ->
b=Yh guestFn_stack_push /\forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
intros C(vs & _ & L & _).
assert(D:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",YgM)],(Yh guestFn_stack_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool eqn:Accept in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|]. apply andb_true_iff in Accept as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|? v ? tl Shape Tail];subst;inversion Tail;subst.
destruct(YH2 v(eq_sym Shape))as(a & b & c & d & ->).
intros val V;injection V as <-;reflexivity.
Qed.
End Qd6.

Module Qjg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Definition YaOk:=List.map strlit["ev";"cur_cont";"evm_empty"].




Local Opaque dispatcher evaluate Yi.
End Qjg.

Module QGr.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import Parameters.
Import QaE QgR QOh QN4 Qpu.
Definition Yc8n {F}(s t:state 64 F):=forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Lemma YiYa {F}(s t:state 64 F)ev ns sp cap:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=dimword 64 ->evaluate(YdxN,s)=(None,t) ->Yc8n s t /\YD t ev /\Yj t ev 8=panSem.Word ns /\locals t=locals s /\Yj t ev 232=panSem.Word cap /\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya3 _ _ _ _ Run)as(u & Copy & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Base & Size).
destruct(QfZ.copy_call_range s u(Var Local(strlit "ns")) (Ya7(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YcDN _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia)Fit Copy)as(Loc & Around).
pose proof(globals_check_sound _ YzT YdxL eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YD u ev)by(unfold YD;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_ & New & B).
destruct(Ybi _ _ _ _ Base)as(Lv & Gv).
assert(Ev':YD v ev)by(unfold YD;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_ & NewCap & Z).
destruct(Ybi _ _ _ _ Size)as(Lt & Gt).
split;[intros a Small;rewrite Z,B by(apply Ypy;[exact Fr|lia|lia]);apply Around;left;lia|].
split;[unfold YD;now rewrite Gt,Gv,Gu|split;[unfold Yj;rewrite Z;[exact New|intro E;apply Ydg in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YiX1 {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(Ybfi,s)=(None,t) ->Yc8n s t /\YD t ev /\locals t=locals s /\exists base,Yj t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*w2n capacity<=w2n top /\Yj t ev 232=panSem.Word capacity /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YaFG _ _ _ _ _ s t E)as(vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(YcDN _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(Yya bytes entry u val(proj1 M)eq_refl B)as(p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=Ypx bytes top)in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YP _ _ _ _ B M).
assert(Ex:YD x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp /\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YiYa x z ev ns sp capacity Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy & Active & Ptr & Loc & NewCap & Gl).
split;[|split;[exact Active|split;[unfold YcP;cbn[locals set_locals];rewrite Loc;apply YbjV|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcP s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Small;change(memory z a=memory s a);rewrite(Copy a Small);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QGr.

Module QAC.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import Parameters.
Import QaE QgR QOh QN4 Qpu.
Import QUN QGr QHe Qjt QcE QdO Qah QbU.
Lemma YiX6 {F} (s t:state 64 F)ev sp cap fp top:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(Yari,s)=(None,t) ->Yc8n s t /\YD t ev /\locals t=locals s /\exists base,Yj t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*Yyn cap<=w2n top /\Yj t ev 232=panSem.Word(n2w(Yyn cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[Yari evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq Ybpa Ybfi,x)with(o,u)=>(o,YcP s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq Ybpa Ybfi,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya3 _ _ _ _ B)as(y & Clamp & Alloc).
pose proof(YehW x y size eq_refl Fit Clamp)as Y.
set(n:=Yyn cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yyn;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yx y=Yx s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yyn;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq & My & Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp /\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YD y ev)by(unfold YD;now rewrite G).
destruct(YiX1 y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,Yyn;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep & Eu & Lu & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
split;[intros a Small;change(memory u a=memory s a);rewrite(Keep a Small);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcP;cbn[set_locals locals];rewrite Lu,Loc;apply YbjV|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem Yf4p {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->YG ev ->YD s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->Yc8n s t /\(w2n top<=w2n ev ->exists base,Yj t ev 8=panSem.Word base /\Yj t ev 16=panSem.Word(sp+n2w 1)%w /\Yj t ev 232=panSem.Word(n2w(Yyn cap)) /\scratchStart<=w2n base /\w2n base+32*Yyn cap<=w2n top /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u cap _(YeC x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp /\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YayF Ybng,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YayF,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbZ4 y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yih Yari eq_refl y v _ R). }
rename Body into After.
destruct(YiX6 y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbZ4 y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep & Em & Loc & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(Ycgt mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YP _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Ya7(strlit "ev")8)=Some(ValWord ns))by(apply(YeC mid ev 8 ns Em);[apply(Yca mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a Small;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(Ye10 mid v ev ns sp ret Em Read Sm ltac:(unfold Yyn in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a Small)|left;lia|exact(Ypy ev 16 a Fr ltac:(lia)ltac:(lia))].
- intro Top;assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]).
destruct(YcwO mid v ev ns sp(n2w(Yyn cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold Yyn;lia)Wid Tail)as(Gl & Ptr & CapV & Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in *;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
Theorem Yczw {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->YG ev ->YD s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->Yc8n s t.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
exact(proj1(Yf4p s t ev sp cap fp top ret M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E)).
Qed.
End QAC.

Module QdX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Definition Yge {F}(s:state 64 F)ev:=exists base sp cap fp top,
Yj s ev 8=panSem.Word base /\Yj s ev 16=panSem.Word sp /\Yj s ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n ev.
Lemma Ykab {F}(s:state 64 F)ev:Yge s ev ->YbBo s ev.
Proof.
intros(b & h & cap & fp & top & B & H & C & Size & Limit & Floor & Gap & T & Fp & Low & Order & _).
exists b,h,cap,fp,top;repeat first[assumption|split|pose proof(w2n_lt ev);lia].
Qed.
Lemma YaJm {F}(s t:state 64 F)ev:Yx t=Yx s ->Yge s ev ->Yge t ev.
Proof.
intros E(b & h & cap & fp & top & Facts);exists b,h,cap,fp,top;unfold Yj in *;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);exact Facts.
Qed.
Lemma YgYl {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->YG ev ->YD s ev ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->Yge t ev.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u cap _(YeC x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp /\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YayF Ybng,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(Ye2M y sp cap(proj1 K)(proj2 K)Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(YcwO y v ev base sp cap rv M Fr Ev Base Cap(proj1 K)Gap Room Wid(Ycgt y v sp _(proj1 K)ltac:(lia)Body))as(Gl & New & Capacity & Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
exists base,(sp+n2w 1)%w,cap,fp,top;unfold Yj in *;rewrite Mem,Globals,Gl.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
repeat first[assumption|split|lia].
Qed.
End QdX.

Module QQl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import asm.
Import panLang.
Import Qak QaJ Qoc Qyd Qbj Qdu QqQ QZ QaF QiR Qay QaH Qcy Qca Qdi.
Import lemmas.
Import Qbd Qrq QaP QbN QaC QdG.
Definition YcYS(r:option(result 64)):=match r with None|Some(panSem.Return _)=>False|_=>True end.
Definition YaJ4(p:prog 64):=forall F(s:state 64 F),
code s=Yi ->eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->
let '(r,t):=evaluate(p,s)in YcYS r /\Yl t=Yl s.
Local Opaque Yi evaluate.
Lemma Yeqz:YaJ4(Yh guestFn_stack_pop).
Proof.
intros F s C Empty;rewrite evaluate_eqn;cbn[Yh guestFn_stack_pop body evaluate_body].
lazymatch goal with |-context[eval s ?e]=>change(eval s e)with(eval s(Ya7(strlit "ev")16))end;rewrite Empty.
destruct(bool_decide _);[|split;exact I || reflexivity].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval ?st ?g]=>assert(On:eval st g=Some(ValWord(n2w 1)))by reflexivity;rewrite On end.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbn iota;rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body eval].
destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];split;exact I || reflexivity.
Qed.
Definition YaRZ(p:prog 64):=match p with DecCall _ _ f[]_=>bool_decide(f=strlit "stack_pop")|_=>false end.
Lemma YdY4 p:YaRZ p=true ->YaJ4 p.
Proof.
unfold YaRZ;destruct p;try(intro Bad;discriminate Bad).
lazymatch goal with |-context[DecCall _ _ _ ?args _]=>destruct args as[|x xs]end;[|intro Bad;discriminate Bad].
intro Name;apply bool_decide_spec in Name;subst.
intros F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body extra.OPT_MMAP];rewrite C.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(Yh guestFn_stack_pop,?en0)]=>set(en:=en0)end;pose proof(Yeqz F en C Empty)as Out.
destruct(evaluate(Yh guestFn_stack_pop,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition pop_leaf(p:prog 64):=match p with Seq(Call(Some(None,None))f _)_=>
match FLOOKUP Yi f with Some(_,(b,_))=>YaRZ b|_=>false end|_=>false end.
Lemma Ykbp p:pop_leaf p=true ->YaJ4 p.
Proof.
unfold pop_leaf;destruct p;try(intro Bad;discriminate Bad);destruct p1;try(intro Bad;discriminate Bad).
match goal with k:option(option _ * option _) |- _=>destruct k as[[[d|][h|]]|]end.
all:try solve[intro B;change(false=true)in B;discriminate B].
intro Check;cbn iota in Check.
lazymatch type of Check with context[FLOOKUP Yi ?fn]=>destruct(FLOOKUP Yi fn)as[[params[b rt]]|]eqn:Fn in Check end;[|discriminate Check].
intros F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(YdY4 b Check F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.
Definition Yc1Z op:=match YfR op dispatcher with Some(_,Some leaf)=>pop_leaf leaf|_=>false end.
Local Opaque dispatcher.
Theorem Yeqx {F}(s t:state 64 F)op r:
Yc1Z op=true ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
YcYS r /\Yl t=Yl s.
Proof.
intros Check Arg C Empty Run;unfold Yc1Z in Check;destruct(YfR op dispatcher)as[[depth[p|]]|]eqn:R in Check;[|discriminate Check|discriminate Check].
destruct(YkK _ _ _ R s Arg)as(_ & Route & _);rewrite Route in Run.
pose proof(Ykbp p Check F s C Empty)as Out;rewrite Run in Out;exact Out.
Qed.
End QQl.

Module Qh9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Definition Y01:=Y5Y++List.map strlit["stack_pop";"stack_push"].
Example effect_handler_keys:forallb(fun k=>forallb(preserves_key k 7)Y01)YaOk=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YAd f:YcE f=true ->List.In f Y01.
Proof.
unfold YcE,Y01;repeat rewrite orb_true_iff;intros[[Slot|Pop]|Push];apply in_or_app.
- left;exact(Ymf _ _ Slot).
- right;apply bool_decide_spec in Pop;subst;now left.
- right;apply bool_decide_spec in Push;subst;right;now left.
Qed.
End Qh9.

Module Qi6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import Qag Qgb QUN QGC QGr QAC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import lemmas.
Import QdX Qa7 QQl QbV QjF Qah Qh9 QeL.
Lemma Ya0r {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Yge t ev.
Proof.
intros M Fr Ev Live Width Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ exact(YgYl s t ev base sp cap fp top rv M Fr Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(proj2(Yf4p s t ev sp cap fp top rv M Fr Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)Top)as(ns & Ptr & Height & Cap & Low' & Span & Lo' & Hi' & Order').
exists ns,(sp+n2w 1)%w,(n2w(Yyn cap)),fp,ns.
split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(unfold Yyn;change(dimword 64)with 18446744073709551616;lia).
unfold Yyn in *;repeat first[assumption|split|lia].
* destruct(Yaap s t ev sp cap _ M Fr Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Live as(base & sp & cap & fp & top & _ & S & C & Size & Limit & _).
destruct(YNP s t ev sp cap ex M Fr Ev S C Size(proj2 Limit)Run)as(_ & _ & Eq).
exact(YaJm s t ev Eq Live).
Qed.
Lemma YatR {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->Yge t ev.
Proof.
intros M Fr Ev Live Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct Live as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top).
assert(Read:eval s(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC s ev 16 sp Ev);[apply(Yca s ev 16 M Fr);[lia|reflexivity]|exact S]).
assert(Nonzero:sp<>n2w 0)by(intro E;rewrite E in Read;pose proof(Yeqz F s(proj1 M)Read)as Bad;rewrite Run in Bad;exact(proj1 Bad)).
assert(Pos:0<w2n sp)by(destruct(N.eq_dec(w2n sp)0);[exfalso;apply Nonzero;rewrite <-(n2w_w2n sp)at 1;now f_equal|lia]).
destruct(YDF s t ev sp rv Ev Read Run)as(Gl & Height & Rest).
exists base,(sp-n2w 1)%w,cap,fp,top.
assert(H:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
split;[unfold Yj;rewrite Rest;[exact B|intro E;apply Ydg in E;[discriminate|reflexivity|reflexivity]]|split;[exact Height|split;[unfold Yj;rewrite Rest;[exact C|intro E;apply Ydg in E;[discriminate|reflexivity|reflexivity]]|]]].
rewrite Gl,H;repeat first[assumption|split|lia].
- exact(YaJm s t ev(YNo s t tag ex(proj1 M)Run)Live).
Qed.
End Qi6.

Module QjP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qh9 QdX Qa7.
Example placed_slot_keys:forallb(fun k=>forallb(preserves_key k 5)Y5Y)(List.map strlit["scratch_ptr";"frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaK4 {F}(s t:state 64 F)f args p ls rt ev r:
Ydv Y5Y f=true ->mapped s ->YD s ev ->Yge s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yge t ev.
Proof.
intros Name M Ev(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)Enter Run.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(YvH _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y3P ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydg in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YAI p en ev _ _ _(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(Ybw k 5 f((proj1(forallb_forall _ _))Q f(Ymf _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
exists base,sp,cap,fp,top;rewrite !Keep by(cbn;auto);rewrite !Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QjP.

Module Qwn.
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
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Example prelude_active_pointers:keeps_key(strlit "ev")Yme YfX=true /\keeps_key(strlit "cur_cont")Yme YfX=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QJ Quv.
Lemma Y8V {F} fn args p(s t:state 64 F)out vs pc ls sh value u :
evaluate(Seq(Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->
extra.OPT_MMAP(eval s)args=Some vs -> lookup_code(code s)fn vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),u) ->
evaluate(Call(Some(None,None))fn args,s)=(None,set_locals(locals s)u).
Proof.
intros Run A L Body;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Call _ _ _))in Run |- *;cbn[evaluate_body]in Run |- *;rewrite A,L in Run |- *.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Body in Run |- *.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
End Qwn.

Module Ql5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qyg Qaa QZ QY Qap Qs6 QkV Qdc.
Open Scope N_scope.
 
Definition YcAm(e:exp 64):bool:=match e with
| panLang.Const _|panLang.Op _ _|panLang.Panop _ _|panLang.Cmp _ _ _|panLang.Shift _ _ _|panLang.Load One _|panLang.Load32 _|panLang.LoadByte _|panLang.BaseAddr|panLang.TopAddr|panLang.BytesInWord=>true
| _=>false end.
Lemma YcAl {F}(s:state 64 F)e v:YcAm e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
destruct e;cbn[YcAm];intros S E;try discriminate S;cbn[eval]in E.
- injection E as <-;eexists;reflexivity.
- destruct s0;try discriminate S.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval s e)as[[[p]| |]|];try discriminate E.
cbn[ValWord mem_load mem_load_f]in E;destruct(classical_dec _);[|discriminate E].
destruct(memory s p)as[w];injection E as <-;exists w;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_32 _ _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- destruct(eval s e)as[[[p]| |]|];try discriminate E;destruct(mem_load_byte _ _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(wordLang.word_op _ _);[|discriminate E];
injection E as <-;eexists;reflexivity.
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(EVERY _ _);[|discriminate E];destruct(pan_op _ _);[|discriminate E];
injection E as <-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;injection E as <-;eexists;reflexivity.
- destruct(eval s e1)as[[[p]| |]|];try discriminate E;destruct(eval s e2)as[[[q]| |]|];try discriminate E;
destruct(wordLang.word_sh _ _ _);[|discriminate E];injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
- injection E as <-;eexists;reflexivity.
Qed.
Definition Yi5(e:exp 64):option(word 64):=match e with
| Op asm.Add[Var Global g;panLang.Const k]=>if bool_decide(g=strlit "ev")then Some k else None
| _=>None end.


Lemma YafR {F}(s:state 64 F)e k ev dst:Yi5 e=Some k ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s e=Some(ValWord dst) ->dst=(ev+n2w(w2n k))%w.
Proof.
intros O G E;destruct e;try discriminate O;destruct b;try discriminate O.
destruct l as[|e1[|e2[|]]];try discriminate O;destruct e1;try discriminate O;destruct v;try discriminate O;destruct e2;try discriminate O.
cbn[Yi5]in O;destruct(bool_decide _)eqn:B;[|discriminate O];apply bool_decide_spec in B;subst m;injection O as <-.
rewrite(YcRX s _ _ w G)in E;injection E as <-;rewrite n2w_w2n;reflexivity.
Qed.
 


Section Sites.
Context {F:Type}.
 


 


End Sites.
End Ql5.

Module QaHp.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbw.
Open Scope N_scope.
 
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Lemma Yjjc sh:is_one sh=true ->sh=One.
Proof. destruct sh;[reflexivity|discriminate..]. Qed.
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
| Dec v sh _ b=>(v,sh)::body_decls b
| DecCall v sh _ _ b=>(v,sh)::body_decls b
| Seq a b|If _ a b=>body_decls a++body_decls b
| While _ b=>body_decls b
| Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
| _=>[]end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Definition YhFM:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(is_one(snd d)))all_decls).
Definition Ycd6(x:varname):bool:=negb(existsb(fun n=>bool_decide(n=x))YhFM).
Definition YcNv(v:varname)(sh:shape):bool:=negb(Ycd6 v) || is_one sh.
Fixpoint decls_ok(p:prog 64):bool:=match p with
| Dec v sh _ b=>YcNv v sh && decls_ok b
| DecCall v sh _ _ b=>YcNv v sh && decls_ok b
| Seq a b|If _ a b=>decls_ok a && decls_ok b
| While _ b=>decls_ok b
| Call(Some(_,Some(_,(_,h))))_ _=>decls_ok h
| _=>true end.
Definition function_ok(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_ok(fst(snd(snd d))) && forallb(fun ps=>YcNv(fst ps)(snd ps))(fst(snd d)).
Example guest_functions_ok:forallb function_ok(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcNw v sh:YcNv v sh=true ->Ycd6 v=true ->sh=One.
Proof. unfold YcNv;intros D W;rewrite W in D;cbn in D;exact(Yjjc _ D). Qed.
Lemma guest_table_in f d:FLOOKUP Yi f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold Yi at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma YiZa f d:FLOOKUP Yi f=Some d ->function_ok(f,d)=true.
Proof.
intros L;pose proof guest_functions_ok as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
 
Definition wl_map(m:fmap varname(v 64)):=forall x v,Ycd6 x=true ->FLOOKUP m x=Some v ->shape_of v=One.
Definition word_locals {F}(s:state 64 F):=wl_map(locals s).
Lemma YaSM:wl_map FEMPTY.
Proof. intros x v _ L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma Ycd3 m x v:wl_map m ->(Ycd6 x=true ->shape_of v=One) ->wl_map(m |+ (x,v)).
Proof.
intros W S y w N L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as <-;exact(S N)|exact(W y w N L)].
Qed.
Lemma Ydfg m x v w:wl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->wl_map(m |+ (x,v)).
Proof. intros W L S;apply(Ycd3 m x v W);intros N;rewrite S;exact(W x w N L). Qed.
Lemma Yhrh m x o:wl_map m ->(forall v,o=Some v ->Ycd6 x=true ->shape_of v=One) ->wl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn[res_var].
- exact(Ycd3 m x v W(O v eq_refl)).
- intros y w N L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w N L)].
Qed.
Lemma valid_local {F}(s:state 64 F)x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w /\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64))x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn[MAP ZIP]in I;destruct I as[E|I];[injection E as <- <-;left;cbn in *;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Lemma YcPr {F}(s:state 64 F)f vs b ls rt:code s=Yi ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->wl_map ls /\decls_ok b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
pose proof(YiZa f _ T)as Ok;unfold function_ok in Ok;cbn[fst snd]in Ok.
apply Bool.andb_true_iff in Ok as(Body & Params);split;[|exact Body].
intros x v N Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(YcNw _ _(Params _ In_)N).
Qed.
Local Opaque evaluate Yi.
Lemma YfCZ {F} p(s:state 64 F)q u:child_run p s q u ->code s=Yi ->decls_ok p=true ->decls_ok q=true.
Proof.
intros Step C Q;destruct Step;cbn[decls_ok]in Q;repeat match type of Q with(_ && _)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);exact(proj2(YcPr _ _ vs _ _ _ C L))end.
Qed.
Ltac wl_close W:=first[exact W|exact YaSM|
(unfold word_locals;cbn[set_ffi set_kvar set_var set_locals locals set_memory set_globals set_global dec_clock set_clock empty_locals];
apply Ycd3;[exact W|intros;reflexivity])].
Lemma YgZR {F}(x:prog 64*state 64 F):code(snd x)=Yi ->decls_ok(fst x)=true ->word_locals(snd x) ->
forall r t,evaluate x=(r,t) ->word_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->word_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->word_locals v).
{ intros q u Step Wu;exact(IH(q,u)(YLd _ _ _ _ Step)
(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(YfCZ _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact W.
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(D & _).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Wd:word_locals(set_var x val st)).
{ apply(Ycd3(locals st)x val W);intros N;rewrite <-S;exact(YcNw _ _ D N). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(Yhrh(locals u)x _ Du);intros w L N;exact(W x w N L).
-   destruct(eval st e)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(Ydfg _ _ _ _ W L Sh).
-   destruct(OPT_MMAP _ _);[|injection E as <- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(Ydfg _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
-   destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as <- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact YaSM|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as <- <-;exact W.
- injection E as <- <-;exact W.
-   destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact YaSM|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(YcPr st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;first[exact D|exact YaSM]].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[exact D|exact YaSM|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & Lw & Sh);exact(Ydfg _ _ _ _ W Lw Sh).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;exact YaSM].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact YaSM].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w & Lw & Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(Ydfg _ _ _ _ W Lw Shw)_ _ E).
-   cbn[decls_ok]in Q;apply Bool.andb_true_iff in Q as(Dk & _).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact YaSM|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(YcPr st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;first[exact D|exact YaSM]].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
assert(Wk:word_locals(set_var x val(set_locals(locals st)u))).
{ apply(Ycd3(locals st)x val W);intros N;rewrite S;exact(YcNw _ _ Dk N). }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(Yhrh(locals z)x _ Dz);intros w Lw N;exact(W x w N Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
-   destruct vk;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;wl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;wl_close W.
- injection E as <- <-;exact W.
Qed.
 
Theorem YdPd {F} root(start:state 64 F)p s:code start=Yi ->decls_ok root=true ->word_locals start ->
reached root start p s ->word_locals s /\decls_ok p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws & Qp);pose proof(YN _ _ C _ _ Path)as Cs;split;[|exact(YfCZ _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(Ycd3(locals s)x val Ws);intros N;rewrite <-H0;exact(YcNw _ _ D N).
- exact Ws.
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(Q1 & _);exact(YgZR(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs & _ & L & _);exact(proj1(YcPr s _ vs body ls rt Cs L)).
- destruct H as(vs & _ & L & _);exact(proj1(YcPr s _ vs body ls rt Cs L)).
- exact Ws.
- exact(YgZR(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w & Lw & Sh);exact(Ydfg _ _ _ _ Ws Lw Sh).
- cbn[decls_ok]in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(Ycd3(locals s)key val Ws);intros N;rewrite H1;exact(YcNw _ _ D N).
Qed.
 
Lemma YlQX {F}(s:state 64 F)x v:word_locals s ->Ycd6 x=true ->eval s(Var Local x)=Some v ->exists w,v=Val w.
Proof.
intros W N E;cbn[eval]in E;pose proof(W x v N E)as S.
destruct v as[w| |];[exists w;reflexivity|discriminate S..].
Qed.
End QaHp.

Module QaTH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QaHp.
Open Scope N_scope.
Open Scope N_scope.
 
Definition word_value(e:exp 64):bool:=YcAm e || match e with Var Local x=>Ycd6 x | _=>false end.


Lemma Ydfk {F}(u:state 64 F)e v:word_locals u ->word_value e=true ->eval u e=Some v ->length(flatten v)=1%nat.
Proof.
intros W Wv E;unfold word_value in Wv;apply Bool.orb_true_iff in Wv as[S|L].
- destruct(YcAl u e v S E)as(w & ->);reflexivity.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate L.
destruct(YlQX u x v W L E)as(w & ->);reflexivity.
Qed.


Section Sites.
Context {F:Type}.






End Sites.
End QaTH.

Module Qnx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QaHp QnV QaTH.
Open Scope N_scope.
 
Definition Ygry(sh:shape):bool:=is_wf_shape([]:list(stcname*struct_info))sh.
Definition YjOg:list varname:=Eval vm_compute in
map fst(List.filter(fun d=>negb(Ygry(snd d)))QnV.all_decls).
Fixpoint add_bound(x:varname)(n:N)(t:list(varname*N)):list(varname*N):=match t with
| []=>[(x,n)] | (y,m)::r=>if bool_decide(y=x)then(y,N.max m n)::r else(y,m)::add_bound x n r end.
Definition YhN9:list(varname*N):=Eval vm_compute in
List.fold_left(fun t d=>add_bound(fst d)(size_of_shape(snd d))t)QnV.all_decls[].
Definition YcYx(x:varname):option N:=
if existsb(fun n=>bool_decide(n=x))YjOg then None else
match List.find(fun p=>bool_decide(fst p=x))YhN9 with Some(_,n)=>Some n | None=>None end.
Definition Yn9(x:varname)(sh:shape):bool:=match YcYx x with
| None=>true | Some b=>Ygry sh && (size_of_shape sh<=?b)end.
Example guest_sizes_good:forallb(YbZJ Yn9)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma LENGTH_length {A}(l:list A):LENGTH l=N.of_nat(length l).
Proof. induction l as[|x l IH];[reflexivity|cbn[LENGTH length];rewrite IH;lia]. Qed.
Lemma YfwS {F}(s:state 64 F)x b v:Yuq Yn9 s ->YcYx x=Some b ->
eval s(Var Local x)=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;pose proof(W x v E)as G;unfold Yn9 in G;rewrite B in G.
apply Bool.andb_true_iff in G as(Wf & Le);apply N.leb_le in Le.
rewrite <-LENGTH_length,(length_flatten_eq_size_of_shape v Wf);exact Le.
Qed.
Definition value_bound(e:exp 64):option N:=if YcAm e then Some 1 else
match e with Var Local x=>YcYx x | _=>None end.


Lemma Yhmx {F}(u:state 64 F)e n v:Yuq Yn9 u ->value_bound e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold value_bound;intros W B E;destruct(YcAm e)eqn:S.
- injection B as <-;destruct(YcAl u e v S E)as(w & ->);cbn;lia.
- destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(YfwS u x n v W B E).
Qed.


Section Sites.
Context {F:Type}.


 




End Sites.
End Qnx.

Module Qpy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QaHp QnV QaTH Qnx QbF.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Lemma Ya7L {F} root(start:state 64 F)p s n v0:reached root start p s ->FLOOKUP(globals start)n=Some v0 ->
exists v,FLOOKUP(globals s)n=Some v /\shape_of v=shape_of v0.
Proof.
intros Path G;induction Path as[|p s q u Path IH Step];[exists v0;split;[exact G|reflexivity]|].
destruct IH as(v & Gs & Sv);destruct Step;
try solve[exists v;split;[exact Gs|exact Sv]].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H2 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
- destruct(evaluate_global_shape_invariant _ _ _ _ _ _(conj H0 Gs))as(w0 & Gw & Sw);exists w0;split;[exact Gw|congruence].
Qed.
Lemma YjPx(vs:list(v 64))k d:(k<length vs)%nat ->
(length(flatten(nth k vs d))<=length(List.concat(List.map flatten vs)))%nat.
Proof.
revert k;induction vs as[|x vs IH];intros k K;cbn in K;[lia|].
cbn[List.map List.concat];rewrite List.length_app;destruct k as[|k];cbn[nth];[lia|].
specialize(IH k ltac:(lia));lia.
Qed.
Lemma YiJJ {F}(s:state 64 F)x i b v:Yuq Yn9 s ->YcYx x=Some b ->
eval s(RField i(Var Local x))=Some v ->N.of_nat(length(flatten v))<=b.
Proof.
intros W B E;cbn[eval]in E;destruct(FLOOKUP(locals s)x)as[[w|vs|nm fl]|]eqn:L;try discriminate E.
destruct(i<?LENGTH vs)eqn:I;[|discriminate E];injection E as <-;apply N.ltb_lt in I.
assert(Whole:N.of_nat(length(flatten(RStruct vs)))<=b)by(apply(YfwS s x b _ W B);cbn[eval];exact L).
rewrite LENGTH_length in I;rewrite(EL_nth i vs ltac:(rewrite LENGTH_length;exact I)).
cbn[flatten]in Whole;pose proof(YjPx vs(N.to_nat i)ARB ltac:(lia))as Le;lia.
Qed.
Definition YcnJ(e:exp 64):option N:=match value_bound e with Some n=>Some n | None=>
match e with RField _(Var Local x)=>YcYx x
| Var Global g=>if bool_decide(g=strlit "evm_empty")then Some 1 else None | _=>None end end.
Definition YaHu(dst value:exp 64):bool:=match Yi5 dst,YcnJ value with
| Some k,Some n=>w2n k+8*n<=?280 | _,_=>false end.
Definition YJK {F}(u:state 64 F):=exists v,FLOOKUP(globals u)(strlit "evm_empty")=Some v /\shape_of v=One.
Lemma YiTa {F}(u:state 64 F)e n v:Yuq Yn9 u ->YJK u ->YcnJ e=Some n ->eval u e=Some v ->
N.of_nat(length(flatten v))<=n.
Proof.
unfold YcnJ;intros W Em B E;destruct(value_bound e)eqn:Vb.
- injection B as <-;exact(Yhmx u e _ v W Vb E).
- destruct e as[| []x| | i e| | | | | | | | | | | | ];try discriminate B.
+ destruct(bool_decide _)eqn:G;[apply bool_decide_spec in G;subst x|discriminate B];injection B as <-.
destruct Em as(w & Gw & Sw);cbn[eval]in E;rewrite Gw in E;injection E as ->.
destruct v as[l| |];try discriminate Sw;cbn;lia.
+ destruct e as[| []x| | | | | | | | | | | | | | ];try discriminate B;exact(YiJJ u x i n v W B E).
Qed.


Section Sites.
Context {F:Type}.


 




End Sites.
End Qpy.

Module Qwt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QaHp QnV QaTH Qnx QbF Qpy Qao.
Open Scope N_scope.
 
Definition residual_stores {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->YaHu dst_e val_e=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,YaLb rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YaLb rec ev a ->a<>byte_align dst).
 


 
Lemma YQa {F} root(start st:state 64 F)p f args pc ls sh:reached root start p st ->YJ p f args ->
QJ.entry_call st f args pc ls sh ->forall q w,reached pc(set_locals ls(dec_clock st))q w ->reached root start q w.
Proof.
intros At Here Entry q w Path.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ At Step)Path).
Qed.
End Qwt.

Module QB5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QaHp QnV QaTH Qnx QbF Qpy Qao Qwt.
Open Scope N_scope.
 
Definition YVU(p:prog 64):bool:=keeps_key(strlit "ev")neutral p && keeps_key(strlit "cur_cont")neutral p.
End QB5.

Module Q77.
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
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Import Qaw Qae.
Import Parameters.
Import QVC.
Local Opaque evaluate Yi.
 
Theorem YiPz {F}(s t:state 64 F)fp sp val:code s=Yi ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n q<=w2n sp /\globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Sp E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in P;rewrite Fp in P;injection P as <-.
apply Y0H in First;[|exact C];destruct First as(Test & Next).
destruct(YMW _ _ _ Test)as(avail & n & Diff & Narg & Enough).
destruct(YaR8 _ _ _ _ Diff)as(lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as <-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv & v & Calc & Second & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Narg in Calc.
assert(Q:qv=ValWord(Yaa fp n))by(unfold Yaa;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply Y0H in Second;[|exact C];destruct Second as(Test2 & Done).
destruct(YMW _ _ _ Test2)as(z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z))in High2;rewrite Sp in High2;injection High2 as <-.
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(YcfN _ _ _ fp(Yaa fp n)_)in Done;
try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_ & _ & G);exists(Yaa fp n);split;[exact Cap|].
cbn[globals set_locals];exact G.
Qed.
End Q77.

Module QlF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qao Qaf Qcu QjC QqC QaeG Qjb QdH QqB ProtectedGlobal Qn3 Qdd QU QhP Qav QbL Qj5 Qwu QmT Qax.
Import Qbw Qaa QaN QU4 QiB Qiq Qdc Q77.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YB3(p:prog 64):bool:=match p with
|Call _ f args|DecCall _ _ f args _ =>YeLM f args ||bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_release")
|_=>false end.
Example neutral_sp_safe:forallb(YaE YB3 neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YchB(p:prog 64):bool:=match p with
|DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "scratch_mark") |_=>false end.
Example cap_observer_excluded:forallb(YaE YchB YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Cap.
Context {F:Type}(root:prog 64)(en:state 64 F).
Hypothesis Code:code en=Yi.
Hypothesis RootExcl:excludes_site YB3 neutral root=true.
Hypothesis RootLive:check_live false root=true.
Hypothesis RootSafe:YpF root.
Lemma YhUQ(s:state 64 F)p args:reached root en p s ->YJ p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros At Here;pose proof(YaT YB3 neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YB3]in Good;
apply Bool.orb_false_iff in Good as(G & _);unfold YeLM in G;
rewrite(proj2(bool_decide_spec(strlit "scratch_release"=strlit "scratch_release"))eq_refl)in G;cbn in G;
apply Bool.negb_false_iff in G;
destruct args as[|x[|y tail]];try discriminate G;destruct x;try discriminate G;
match goal with k:varkind|-_=>destruct k end;try discriminate G;
unfold YcxO in G;destruct(bool_decide _)eqn:Eq in G;try discriminate G;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
Lemma YhUM(s:state 64 F)p args:reached root en p s ->YJ p(strlit "frame_mem_release")args ->False.
Proof.
intros At Here;pose proof(YaT YB3 neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YB3]in Good;
apply Bool.orb_false_iff in Good as(_ & G);rewrite(proj2(bool_decide_spec(strlit "frame_mem_release"=strlit "mem_init" \/ strlit "frame_mem_release"=strlit "frame_mem_release"))(or_intror eq_refl))in G;discriminate G.
Qed.
Lemma YhUN(s:state 64 F)p args:reached root en p s ->YJ p(strlit "mem_init")args ->False.
Proof.
intros At Here;pose proof(YaT YB3 neutral neutral_sp_safe root en p s Code RootExcl At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[YB3]in Good;
apply Bool.orb_false_iff in Good as(_ & G);rewrite(proj2(bool_decide_spec(strlit "mem_init"=strlit "mem_init" \/ strlit "mem_init"=strlit "frame_mem_release"))(or_introl eq_refl))in G;discriminate G.
Qed.
Variable cap lower:N.
Definition Yfuw:=forall st shape tail,
reached root en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->YdS cap(globals st).
Hypothesis Prior:Yfuw.
Lemma YfzW p s q u:reached root en p s ->YbYt p s q u ->YVZ(YdS cap)lower q u.
Proof.
intros Site(f & args & ls & sh & In & Here & Enter & ->)r t Run Ok Low Ord.
pose proof(YN _ _ Code _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold Ycfq in Ex;rewrite D in Ex;pose proof(YbSV _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(YbPs cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold YbGq in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YHv)by(right;exact K).
exact(YbUq 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- exfalso;exact(YhUN s p args Site Here).
- apply(YbPs cap(globals s));try exact Ord;
intros k[<-|[<-|[]]];refine(Yvk _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- apply(YbPs cap(globals s));try exact Ord;
intros k[<-|[<-|[]]];refine(Yvk _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(YdY _ _ _ _ _ _ _ _ YyY Look)as(n & _ & N & ->).
destruct(Yya n(set_locals ls(dec_clock s))t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(Ypx n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(YdY _ _ _ _ _ _ _ _ Qav.release_lookup Look)as(w & -> & W & ->).
pose proof(YhUQ s p args Site Here)as ->.
destruct(YeZy root en s p _ ls sh w Code RootLive Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(Yas6 _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)YVV=Some(ValWord fp));rewrite Frame;exact Fg|auto].
- assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Dl Look)as(n & _ & Arg & ->).
destruct Ord as(fp & sp & Fg & Sg & O).
destruct(YiPz(set_locals ls(dec_clock s))t fp sp v Cs Fg Sg Run)as(q & Qle & G).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn;split;[reflexivity|split;[exact Sg|lia]].
- exfalso;exact(YhUM s p args Site Here).
Qed.

Lemma YfzR x:reached root en(fst x)(snd x) ->YpF(fst x) ->YVZ(YdS cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbZW YHv(YdS cap)_ lower p s(YN _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply YbPs;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|Writer].
+ exact(IH(q,u)(YLd _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+ exact(YfzW _ _ _ _ Site Writer).
Qed.
Lemma YdlU p s q u:reached root en p s ->YpF p ->child_run p s q u ->YVZ(YdS cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YaiG p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|W].
- exact(YfzR(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(YfzW _ _ _ _ Site W).
Qed.
Lemma YfzQ p s q u:reached root en p s ->YpF p ->
YdS cap(globals s) ->child_run p s q u ->lower<=clock u ->YdS cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(YdlU _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YdlU _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YdlU _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YdlU _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YfzV(observe:prog 64->bool):
forallb(YaE observe YlE)(functions guestAst)=true ->YdS cap(globals en) ->forall p s,reached root en p s ->
observe p=true ->lower<=clock s ->YdS cap(globals s).
Proof.
intros Closed Init p s Path Mark Low.
assert(Track:(YpF p /\(lower<=clock s ->YdS cap(globals s))) \/excludes_site observe YlE p=true).
{ clear Mark Low;induction Path.
- left;split;[exact RootSafe|auto].
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Quiet].
+ destruct(YaiG _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(YfzQ _ _ _ _ Path Safe(Range ltac:(pose proof(YA8 _ _ _ _ H);lia))H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(Yeh observe YlE Closed _ _ _ _ _ _ C Enter(YbnA f In)).
+ right;exact(YDk observe YlE Closed _ _ _ _ C H Quiet). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(YaT _ _ Closed p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
Theorem YhUR:YdS cap(globals en) ->forall p s,reached root en p s ->
YchB p=true ->lower<=clock s ->YdS cap(globals s).
Proof. exact(YfzV YchB cap_observer_excluded). Qed.
End Cap.
Theorem Yega {F} root(en s:state 64 F)cap p:code en=Yi ->
excludes_site YB3 neutral root=true ->check_live false root=true ->YpF root ->
YdS cap(globals en) ->reached root en p s ->YchB p=true ->YdS cap(globals s).
Proof.
intros C Ex Lv Sf Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YhUR root en C Ex Lv Sf cap(clock s)_ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(YaH _ _ _ _ Visit);lia.
Qed.
Theorem YdlV {F} root(en s:state 64 F)cap p(observe:prog 64->bool):
forallb(YaE observe YlE)(functions guestAst)=true ->code en=Yi ->
excludes_site YB3 neutral root=true ->check_live false root=true ->YpF root ->
YdS cap(globals en) ->reached root en p s ->observe p=true ->YdS cap(globals s).
Proof.
intros Closed C Ex Lv Sf Init Path Mark.
refine(YfzV root en C Ex Lv Sf cap(clock s)_ observe Closed Init p s Path Mark(N.le_refl _)).
intros st sh tail Visit Earlier.
exact(Yega root en st cap _ C Ex Lv Sf Init Visit eq_refl).
Qed.
 
Theorem YXc {F} root(en t:state 64 F)cap r:code en=Yi ->
excludes_site YB3 neutral root=true ->check_live false root=true ->YpF root ->
YdS cap(globals en) ->evaluate(root,en)=(r,t) ->Y5D r ->YdS cap(globals t).
Proof.
intros C Ex Lv Sf Init Run Ok.
refine(YfzR root en C Ex Lv cap 0 _(root,en)(reached_root _ _)Sf r t Run Ok(N.le_0_l _)Init).
intros st sh tail Visit _;exact(Yega root en st cap _ C Ex Lv Sf Init Visit
ltac:(cbn[YchB];apply bool_decide_spec;reflexivity)).
Qed.
End QlF.

Module QyU.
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
Import QT QN QU QQ QZ QY QyN Qap QcW QbF Qs6 QbU QkV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Inductive marked_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| marked_base ev:w2n base+104<=w2n ev ->YG ev ->Yj s base 16=panSem.Word(n2w 0) ->marked_chain s base base ev
| marked_link rec ev parent prev kind m48 m56:w2n rec+104<=w2n ev ->YG ev ->
Yj s rec 0=panSem.Word parent ->Yj s rec 8=panSem.Word prev ->Yj s rec 16=panSem.Word kind ->
kind<>n2w 0 ->Yj s rec 48=panSem.Word m48 ->Yj s rec 56=panSem.Word m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n prev ->scratchStart<=w2n m56 ->
w2n ev+280<=w2n prev ->marked_chain s base prev parent ->marked_chain s base rec ev.
Definition Yvz {F}(s:state 64 F)base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
marked_chain s base rec ev /\Yj s base 0=panSem.Word oev /\Yj s base 8=panSem.Word ocont.
Definition YJj(rec ev a:word 64):=YaLb rec ev a \/(w2n rec+48<=w2n a<w2n rec+64).
Lemma YaCn {F}(s:state 64 F)base rec ev:marked_chain s base rec ev ->framed_chain s base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH].
- exact(framed_base s base ev B R K).
- exact(framed_link s base rec ev parent prev kind B R P V K Nz Gap IH).
Qed.
Lemma YjDf {F}(s:state 64 F)base oev ocont rec ev:Yvz s base oev ocont rec ev ->Ye95 s base oev ocont rec ev.
Proof. intros(Ev & Cc & Ch & O0 & O8);exact(conj Ev(conj Cc(conj(YaCn s base rec ev Ch)(conj O0 O8)))). Qed.
Lemma YcXE {F}(s t:state 64 F)base rec ev:marked_chain s base rec ev ->
(forall a,YJj rec ev a ->memory t a=memory s a) ->marked_chain t base rec ev.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind m48 m56 B R P V K Nz M48 M56 L1 L2 L3 Gap Tail IH];intros Keep.
- apply(marked_base t base ev B R);unfold Yj in *;rewrite Keep;[exact K|].
left;left;rewrite(cell_offset base ev 16 R B ltac:(lia));lia.
- assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->Yj t rec k=Yj s rec k).
{ intros k Kk;unfold Yj;apply Keep;unfold YJj,YaLb;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(marked_link t base rec ev parent prev kind m48 m56 B R);try(rewrite Cell by lia;assumption);try assumption.
apply IH;intros a[[In|Far]|In];apply Keep;left;right;destruct(YaN6 s base prev parent(YaCn s base prev parent Tail))as(Bp & _);lia.
Qed.
Lemma Ycsk {F}(s t:state 64 F)base oev ocont rec ev:Yvz s base oev ocont rec ev ->
(forall a,YJj rec ev a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->Yvz t base oev ocont rec ev.
Proof.
intros(Ev & Cc & Chain & O0 & O8)Keep Et Ct.
pose proof(YaCn s base rec ev Chain)as Fc.
destruct(YaN6 s base rec ev Fc)as(B & R).
assert(Base:forall k,k<=16 ->Yj t base k=Yj s base k).
{ intros k Kk;unfold Yj;apply Keep;left;destruct(Ydww s base rec ev Fc)as[<-|Far].
- left;rewrite(cell_offset rec ev k R B ltac:(lia));lia.
- right;rewrite(Ydi3 s base rec ev k Fc ltac:(lia));lia. }
split;[rewrite Et;exact Ev|split;[rewrite Ct;exact Cc|split;[exact(YcXE s t base rec ev Chain Keep)|]]].
rewrite !Base by lia;exact(conj O0 O8).
Qed.
Lemma YIF {F}(s t:state 64 F)base oev ocont rec ev:memory t=memory s ->globals t=globals s ->
Yvz s base oev ocont rec ev ->Yvz t base oev ocont rec ev.
Proof.
intros M G P;apply(Ycsk s t base oev ocont rec ev P);[intros a _;rewrite M;reflexivity|rewrite G;reflexivity|rewrite G;reflexivity].
Qed.
 
Lemma YeIz(rec ev a:word 64):w2n rec+104<=w2n ev ->YJj rec ev a ->w2n a<w2n ev \/w2n ev+280<=w2n a.
Proof. intros B[[In|Far]|In];lia. Qed.
End QyU.

Module QCO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qax Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QnV Qnx Qpy Qwt QB5 QyU QU QyN.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition mark_store(p:prog 64):bool:=match p with
| panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) || bool_decide(k=n2w 56))
| _=>false end.
Example neutral_no_mark_store:forallb(YaE mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y4h {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->YaHu dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,YJj rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YJj rec ev a ->a<>byte_align dst).
Lemma Ycsj {F}(u:state 64 F)dst_e val_e(rec ev dst:word 64)v(a:word 64):
Yuq Yn9 u ->YJK u ->YaHu dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold YaHu;destruct(Yi5 dst_e)as[k|]eqn:O;[|discriminate];destruct(YcnJ val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(YafR u dst_e k ev dst O Ev D).
pose proof(YiTa u val_e n v W Em Nb V)as Len.
apply(Ybe1 ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem YagG {F} root(start s t:state 64 F)p r base oev ocont rec ev:
code start=Yi ->YoO root=true ->reached root start p s ->
YVU p=true ->decls_good Yn9 p=true ->excludes_site mark_store neutral p=true ->
Yuq Yn9 s ->YJK s ->
Yvz s base oev ocont rec ev ->Y4h root start ->
evaluate(p,s)=(r,t) ->Yvz t base oev ocont rec ev /\(forall a,YJj rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & Kcc).
pose proof(YN _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & Cc & Chain & _);destruct(YaN6 s base rec ev(YaCn s base rec ev Chain))as(B & R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(Yam(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|
rewrite(proj2(Yam(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,YJj rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(YcLy p s a 0 Cs _(p,s)(reached_root _ _)(Y0a _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+ intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu & Cu).
destruct(YaHu e value)eqn:G.
* destruct Em as(w & Gw & Sw).
assert(Es:YJK u).
{ destruct(Ya7L p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(Ycsj u e value rec ev dst v a(proj1(YasM Yn9 guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(YeIz rec ev a B Cell)).
* pose proof(YaT mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(Yn _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+ intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu & Cu).
exact(Resb e value u dst rec ev(Yn _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(Ycsk s t base oev ocont rec ev Placed Keep).
- exact(Yao(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(Yao(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
 
Theorem YdFM {F}(u u1 u2:state 64 F)base oev ocont rec ev parent k:
Yvz u base oev ocont rec ev ->Ya u(strlit "rec")rec ->Ya u(strlit "parent")parent ->
Yj u rec 0=panSem.Word parent ->Yj u rec 16=panSem.Word k ->k<>n2w 0 ->
evaluate(Y07,u)=(None,u1) ->evaluate(YUy,u1)=(None,u2) ->
exists prev m48 m56,Yvz u2 base oev ocont prev parent /\w2n ev+280<=w2n prev /\
Yj u rec 48=panSem.Word m48 /\Yj u rec 56=panSem.Word m56 /\w2n m56<=w2n m48 /\w2n m48<=w2n prev /\scratchStart<=w2n m56 /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as <-;contradiction. }
rewrite Saved in P0;injection P0 as <-.
destruct(YajQ _ _ _ _ E1)as(v1 & V1 & ->);cbn[eval]in V1;unfold Ya in P;rewrite P in V1;injection V1 as <-.
destruct(YajQ _ _ _ _ E2)as(v2 & V2 & ->).
assert(Ru:Ya(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(YWb _ _ _ _(Ybc _ _ _(n2w 8)Ru)V2)as(w & -> & Mw).
change(Yj u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as <-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(YcXE u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));
cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QCO.

Module QbWP.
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
Import QJ QbME.
Lemma Ye1L {F} fn args p(s t:state 64 F)out:
evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End QbWP.

Module Qmh.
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

Import Qgg Qag QbF.
Import QbME QQ.
Import QJ QbWP.
Definition YHY(rec:word 64)(a:word 64):=exists off,off<104 /\a=(rec+n2w off)%w.
 
Definition Yaoz {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u ->
(forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma YdOZ {F} root(start:state 64 F)ok:Yaoz(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:Yaoz R fs_ok)fields(s t:state 64 F)rec ret :
R(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104 /\ exists w,Ya s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,
R(Yh guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
YdbE fields s entry rec /\(forall a,~YHY rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & u & [= <-] & L & Call & End).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(Ye1L _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _ <- _;apply bool_decide_spec;reflexivity));exists[];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound & w & W).
destruct(YcM _ _ _ _ _ _ E)as(u & Put & Tail).
destruct(YbE s u _(Var Local key)_ w(Ydy _ _ _ _ Rec)W Put)as(_ & Cell & Other).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
destruct(IH u(Cl _ _ _ _ Path(seq_right_run _ _ _ _ Put)ltac:(intros;discriminate)ltac:(intros;discriminate)) (YP _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))
as(entry & last & out & At & Code & Cur & Fields & Upper & Start & End).
+ intros i k H;destruct(Keys i k(or_intror H))as(Rb & x & X);split;[exact Rb|exists x;unfold Ya;rewrite Lu;exact X].
+ exact Tail.
+ exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
* intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
* destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as <-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Ydg rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem YfXO {F} root(start:state 64 F)fields(s t:state 64 F)rec ret :
reached root start(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104 /\ exists w,Ya s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,
reached root start(Yh guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
YdbE fields s entry rec /\(forall a,~YHY rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yx t=Yx final.
Proof. exact(fill_resume_record_frame_R(reached root start)(YdOZ root start fs_ok)fields s t rec ret). Qed.
Theorem Yc6c {F} root(start s t:state 64 F)rec ret:
reached root start Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall off,Ya s(strlit "out_start")off ->Yj entry rec 72=panSem.Word off) /\
(forall size,Ya s(strlit "out_size")size ->Yj entry rec 80=panSem.Word size) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold Ymh in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YbjY in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_ && _)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _ <=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) && bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YHX,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YHX ->off<104 /\ exists x,Ya u key x).
{
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YHX)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity. }
destruct(YfXO root start YHX u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qmh.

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

Import Qgg Qag QbF.
Import QbME QQ.
Import QJ QbWP.
Import Qmh.
 
Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:Yaoz R fs_ok)(s t:state 64 F)rec ret:
R Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold Ymh in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YbjY in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_ && _)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _ <=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) && bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YHX,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YHX ->off<104 /\ exists x,Ya u key x).
{
intros off key In;cbn[YHX List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,Ya _ ?k _ =>destruct(Keys k ltac:(cbn[Yfw List.map List.In];intuition))as(x & X);exists x end;
unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YHX)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+ exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YHX u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem YgU4 {F} root(start s t:state 64 F)rec ret:
reached root start Ymh s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YiE s(strlit "csnap"::Yfw) ->
evaluate(Ymh,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "child_mem_mark")m ->Yj entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YHY rec a ->memory entry a=memory s a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof. exact(resume_record_marks_R(reached root start)(YdOZ root start fs_ok)s t rec ret). Qed.
End QB6.

Module QCZ.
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
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax.
Import alignment.
Import Parameters.
 
Definition open_ready {F}(u:state 64 F)msg:=exists fp sp len gas bank,
FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64 /\
Yj u msg 120=panSem.Word len /\w2n len+63<dimword 64 /\Yj u msg 40=panSem.Word gas /\Yj u msg 48=panSem.Word bank.
Example start_child_fragments:
YVU YfX=true /\decls_good Yn9 YfX=true /\excludes_site YB3 neutral YfX=true /\
check_live false YfX=true /\
YVU Ymh=true /\decls_good Yn9 Ymh=true /\excludes_site YB3 neutral Ymh=true /\
check_live false Ymh=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybix:YpF YfX.
Proof. intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma YfoM:YpF Ymh.
Proof. intros k In;cbn[YHv List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.


Definition Ydtk(f:funname):bool:=neutral f && negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qah.entry_ok(strlit "evm_empty")Ydtk)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")Ydtk YfX=true.
Proof. vm_compute;reflexivity. Qed.
End QCZ.

Module QQG.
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

Import QcW.
Import Qow.
Import QJ Qav Qjq Qce Qah Qoj QnT Qa2 Qag Qgg QQ.
Definition Yljp:=(match Yh guestFn_start_child with Dec _ _ _(Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip)end).


Definition start_setup(p:prog 64):=no_body_return p && keeps_key(strlit "ev")Yme p &&keeps_key(strlit "cur_cont")Yme p &&Yf3(strlit "cm")p &&Yf3(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=Yljp in start_setup a=true /\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YVe {F} (s:state 64 F)parent prev msg kind:=
code s=Yi /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\Ya s(strlit "cm")msg /\Ya s(strlit "kind")kind.
Lemma Yfoc {F} p q(s t:state 64 F)ret parent prev msg kind:start_setup p=true ->
YVe s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\YVe u parent prev msg kind /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros((((Flow & E) & R) & M) & K) (Cs & Ev & Rec & Msg & Kind)Run.
destruct(Ydl p q s t ret(Ybhx _ Flow)Run)as(u & Pre & Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold YVe,Ya;rewrite(evaluate_code_invariant _ _ _ _ Pre),
(Yao _ _(proj1 active_writer_table)(p,s)Cs E _ _ Pre),(Yao _ _(proj2 active_writer_table)(p,s)Cs R _ _ Pre),
(Ylc _ _ M _ _ _ Pre I),(Ylc _ _ K _ _ _ Pre I);auto.
Qed.
End QQG.

Module QGE.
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

Import QWu QqB.
Import QGM Qgx QQG.
Definition YdOw {F} f:=forall vs p ls rt,lookup_code(a:=64)Yi f vs=Some(p,(ls,rt)) ->@Ydub F p.
Local Opaque Yi.
Lemma YcYB {F} allow f d: @YdOt F allow ->
FLOOKUP Yi f=Some(YiOt d,(Yh d,One)) ->check_quiet allow(Yh d)=true ->@YdOw F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(YfBR _ Env _ Check).
Qed.
Local Transparent Yi.
Definition quiet_names names(f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma YeU9 {F} names:(forall f,List.In f names ->@YdOw F f) ->@YdOt F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k & In & Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition YhG4:=map strlit["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma Yfth {F}:@YdOt F(quiet_names YhG4).
Proof.
apply YeU9;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(YcYB(fun _=>false)_ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YcYB(fun _=>false)_ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(YcYB(fun _=>false)_ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma YiPK {F}:@YdOw F(strlit "frame_exception").
Proof. apply(YcYB _ _ guestFn_frame_exception Yfth);vm_compute;reflexivity. Qed.
Lemma YiQr {F}:@YdOw F(strlit "frame_start").
Proof.
apply(YcYB(quiet_names[strlit "frame_exception"])_ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply YeU9;intros f[<-|[]];exact YiPK.
Qed.
Lemma YcHc {F}:@Ydub F Ymh.
Proof.
apply(YfBR(quiet_names[strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply YeU9;intros f[<-|[<-|[]]];[exact YiQr|].
intros vs p ls rt L;exact(Yfth(strlit "state_snapshot")_ _ _ _ eq_refl L).
Qed.
End QGE.

Module LowCells.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import QN QJ QbU Qaf Qbw Qah Qax Qyg Qaa QZ QY Qap Qs6 QkV Qdc Ql5 QnV Qnx Qpy Qwt QB5 QyU QCO QU QyN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition YaRb {F} root(start:state 64 F):=
(forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->YaHu dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem YaVx {F} root(start s t:state 64 F)p r base oev ocont rec ev:
code start=Yi ->YoO root=true ->reached root start p s ->
YVU p=true ->decls_good Yn9 p=true ->excludes_site mark_store neutral p=true ->
Yuq Yn9 s ->YJK s ->Yvz s base oev ocont rec ev ->YaRb root start ->
evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run a La.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & _).
pose proof(YN _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & _ & Chain & _);destruct(YaN6 s base rec ev(YaCn s base rec ev Chain))as(B & R).
destruct(YsU ev R)as(_ & Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in *;lia).
refine(YcLy p s a 0 Cs _(p,s)(reached_root _ _)(Y0a _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))
by(rewrite(proj2(Yam(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(YaHu e value)eqn:G.
+ destruct Em as(w & Gw & Sw).
assert(Es:YJK u).
{ destruct(Ya7L p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(Ycsj u e value rec ev dst v a(proj1(YasM Yn9 guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(or_introl Below)).
+ pose proof(YaT mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(Yn _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(Yn _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.

Module QapV.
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
Import Qbta QaP.
Import Qzm QdB.
Theorem Yk7t {F} d p:zero_block d p ->forall(s:state 64 F)dst x size addr,
Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YKq addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply YYE;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YbcY s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y4m.
+ apply YYE;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[YfkX YcaZ].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YDQ _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybi _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.

Lemma YdWm {F} dst size addr full d p:
zero_block d p ->YaAi(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->
@YbDa F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t(x & Bound & Cur & D)E.
pose proof(YcLm(strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur)as End.
rewrite E in End;exists(YzR x size d);split;[apply YaM0,Bound|split;[exact(proj2 End eq_refl)|]].
unfold Ya;rewrite(YbA9 _ _ _(YhsW d p Shape Ordinary)s t None E Logic.I);exact D. }
intros s(x & Bound & Cur & D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(YXf s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(Yk7t d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Yapp p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Yuo]in NI;rewrite word_add_n2w in NI.
pose proof(Yor _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Yuo]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yor _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Yuo]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.

Theorem Ya6l {F}(s:state 64 F)dst size addr:
Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->YeI(Yh guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply Y9C;intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y2b(strlit "i")(strlit "n")zero_parts)in Edge end.
unfold Y2b in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(C:Y2Y en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y2Y st dst size ->YKq addr cmd st)by exact(Safe en C q t More)end.
apply(YcgU dst size addr).
2:{ apply YcgU;[|apply YcgU;[|intros st _;apply YYE;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdWm dst size addr true 8)|apply(YdWm dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y1U guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply YfwQ,YfwW.
all:first[apply(YdWm dst size addr true 32)|apply(YdWm dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte zero_parts Y1U guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End QapV.

Module QpI.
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
Import Qrm.
Import QnN QaP.
Import Qoe Qa2 Qks Qgg QQ Qb1 Qmn QcW Qeq Qah Qce Qag.
Import QJ Qaf QbU Qyg Quv Qwn.
Import Qaa Qbw Qap Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 QlF Qdd Qmc QbF QjC QqC Qcu QqB Qj5 Qax QyU QCO QB6 QCZ QgB QeV QGE QGM Qao.
Import Parameters.
Import alignment.
Import LowCells QbU QapV Qagq Qax.
Import list.
Import alist.
Open Scope N_scope.
 
Section Family.
Context {F:Type}(W:funname->bool).
 
Definition YiB8(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h |_=>True end.
Definition YaG0(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,
W f=true /\YJ p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s) /\YiB8 p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|av_root:reached_av root start root start
|av_child p s q u:reached_av root start p s ->child_run p s q u ->~YaG0 p s q u ->reached_av root start q u.
Definition YfXo root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,
reached_av root start p s /\W f=true /\YJ p f args /\entry_call s f args q ls rt /\e=set_locals ls(dec_clock s).
Lemma Y2I root(start:state 64 F)p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
 
Lemma YhFB root(start:state 64 F)p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~YJ p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f & a & _ & _ & _ & H & _);exact(N f a H). Qed.
Lemma YbCw root(start:state 64 F)p s q u f a:reached_av root start p s ->child_run p s q u ->YJ p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & Wg & H & _).
destruct p;cbn[YJ]in Here,H;try contradiction;destruct Here as[-> _];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma YhFA root(start:state 64 F)k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Theorem YcP5 root(start:state 64 F)q u:reached root start q u ->
reached_av root start q u \/exists body e,YfXo root start body e /\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body & e & Call & In)].
+ destruct(classic(YaG0 p s q u))as[(f & args & ls & rt & Wf & Here & Entry & -> & _)|Not].
* right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
* left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+ right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
 
Definition YbjQ(low:word 64->Prop)root(start:state 64 F):=
(forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->YaHu dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem YiIW low root(start:state 64 F):YbjQ low root start ->
(forall body e,YfXo root start body e ->forall a,low a ->YeI body e a) ->
YaRb low root start.
Proof.
intros(Av & Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(YcP5 _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(YcP5 _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
 
Definition YaoP root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->YaHu dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,YJj rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,YJj rec ev a ->a<>byte_align dst).
Theorem YfXp root(start:state 64 F):code start=Yi ->(forall f,W f=true ->neutral f=true) ->
YaoP root start ->
(forall p s f args q ls rt,reached_av root start p s ->W f=true ->YJ p f args ->entry_call s f args q ls rt ->
forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->YJj rec ev a ->YeI q(set_locals ls(dec_clock s))a) ->
Y4h root start.
Proof.
intros C0 Nw(Av & Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(YcP5 _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(YN _ _ C0 _ _(Y2I _ _ _ _ Ap))as Cs.
destruct(Yb4c s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(YcP5 _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(YN _ _ C0 _ _(Y2I _ _ _ _ Ap))as Cs.
destruct(Yb4c s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.

 
Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma YbT7 root(start:state 64 F)p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.


 




Lemma YgUh root(start:state 64 F)p s:YaoP W root start ->reached_av W root start p s ->YaoP W p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(YbT7 _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(YbT7 _ _ _ _ _ _ Rp R)).
Qed.
Lemma YkK4 low root(start:state 64 F)p s:YbjQ W low root start ->reached_av W root start p s ->YbjQ W low p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(YbT7 _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(YbT7 _ _ _ _ _ _ Rp R)).
Qed.


End Transfer.
End QpI.

Module Qmw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qag Qcv Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QbWO Qam Qbp.
Import Qer QeL Qd1 Qdf Qf2 Qbe QpI.
 
Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader Yi guestAst evaluate.
Section Yep9.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u.
Lemma YXV(x y:state 64 F):Yx y=Yx x ->Lift x ->Lift y.
Proof. intros E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma YcV7(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma Ygig:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma Ygic n site f args:YDL(effect_function boundary n)f=true ->YJ site f args ->
YcC root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(YXV x t);[exact(YbP 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply YcV7;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(Yoq root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma Ygie n p:Yd9(effect_function boundary n)p=true ->YdX root start Lift p.
Proof using Type*.
intro Check;refine(YxF root start Lift YXV _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(YXV x t);[exact(Ydf _(YbP 5)q Pass x t r(YN _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(Ygic n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=Yd9(effect_function boundary n)q=true \/RO q=true.
Lemma YcYU kind f args(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->
(match kind with Some(_,Some _)=>False |_=>True end) ->YaG0(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma YcYT key sh f args q(s:state 64 F)body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->
YaG0(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma YgXQ p(s:state 64 F)q u:RO p=true ->child_run p s q u ->~YaG0(eff_B boundary)p s q u ->code s=Yi ->
Lift s ->RO q=true /\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in *;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(YXV _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(YXV s u);[exact(Ydf _(YbP 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[]k]|][h|]]|];cbn[arithmetic_read_only]in Ro;
(lazymatch type of Ro with false=true=>discriminate Ro |_=>idtac end);
(apply(YcYU _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(YXV _ _ eq_refl L)]|].
exfalso;apply NE;apply(YcYT key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(YXV _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(YXV s u);[|exact L].
exact(Ydf _(YbP 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[]k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs & A & Look & _);rewrite C in Look.
apply(YXV s _);[|exact L].
exact(YbP 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma Yh12 n p(s:state 64 F)q u:Yd9(effect_function boundary n)p=true ->RO p=false ->child_run p s q u ->
~YaG0(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold Yd9 in Ck;unfold RO in Ro;destruct Edge;cbn[YeM]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(YXV _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(Ygie n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold YDL in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YcYU(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YcYU(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YXV _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(YXV _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold YDL in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YcYT key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YcYT key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YXV _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(YXV _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfQ p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(Ygie n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(YXV _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(YXV u _ eq_refl(Ygic n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem Yep9 q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x /\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(Ygig Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(Y2I _ _ _ _ _ R)as At;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(YgXQ p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(Yh12 n p s q u Ck Ro Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y2I _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply YcV7;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(Yep9 q x Ck0 Ps R))].
Qed.
End Yep9.
End Qmw.

Module PlacedSites.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Import Qbe Qmw QpI.
Local Opaque Yi guestAst evaluate dispatcher arithmetic_reader.
 
Definition placed_at {F}(ev:word 64)(x:state 64 F):=YD x ev /\Yge x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YG ev.






End PlacedSites.
End PlacedSites.

Module QoL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY Qjt QjE QY.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QyW QVD QcW QdS Qaw Qkw QZ.
Import QdX.
Lemma YSh {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:
mapped s ->Ybd s ->YD s parent ->YpE s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->
w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y7 t ->
exists child rec,ret=ValWord child /\YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\Yge t child /\Yj t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run(hp & fp & top & (Hp & Fp & Top) & _ & _ & Floor & Order & _).
destruct(YajI s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)
as(child & rec & base & -> & Ev & Cur & Arena & Below & Bank & _ & Ptr & Height & Cap).
destruct Arena as(f' & sp' & Fp' & Sp' & Left & Right).
rewrite Fp in Fp';injection Fp' as <-;rewrite Top in Sp';injection Sp' as <-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32 /\0<32<=1024 /\scratchStart<=w2n base /\w2n base+32*32<=w2n child /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End QoL.

Module QzF.
Import QVs.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn Qa6 QKy Q9N.
Import Qkj.
Import QaQ.
Import QagH QjD QaoW QY3 Qcl QjN Q9k QeG Q2l QaI.
Import Qbq QfF Qap Qm3 Qel Qb1 QbF Qdu Qbo Qah QaE.
Import QdX Qa7.
Lemma YUx {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybd s ->YD s ev ->YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->Yge s ev ->Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Ybd t /\Yge t ev.
Proof.
intros M Empty Ev Fr Cur Gap(base & sp & cap & fp & top & B & S & C & Size & Limit & Floor & Fit & Hi & Lo & Low & Ordered & Top)Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(Yao k helpers _(Ymd,s)(proj1 M)_ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->Y9F t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(YaPj s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Ydg in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8(or_introl eq_refl))as(Et & Ct & Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w & Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold Yj;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End QzF.

Module Qcf.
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
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QdX QhH QzF QaE.
Definition Ya0 {F}(s:state 64 F)ev rec:=YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybd s /\Yge s ev.
Lemma YhF {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Ya0 s ev rec ->Ya0 t ev rec.
Proof.
intros E(V & C & B & P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold YD in *;now rewrite G|split;[now rewrite G|split;[unfold Ybd in *;now rewrite G|exact(YaJm s t ev E P)]]].
Qed.
Theorem Yb7v {F}(s t:state 64 F)ev rec ret:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->YjC s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ya0 t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & _).
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:Ya0 before ev rec).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- exact(YhF s before ev rec(eq_trans Eq(YadW s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))Live).
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(YadW s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
destruct(YhF s st ev rec(eq_trans(f_equal(@Yx F)Hst)Same)Live)as(V & R & B & P).
exact(YhF u before ev rec(f_equal(@Yx F)Res) (YUx st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(YhF last t ev rec End);destruct Pre as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(YIT _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->Yj last ev i=Yj before ev i).
{ intros i Small;unfold Yj;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YD in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qcf.

Module QbW.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QQ7 Qbv4 QbtF QabX.
Import Qaq QbCt QbCu.
Definition YMC {F}(s:state 64 F)tab off:word 64:=theWord(Yj s tab off).
Definition YAQ {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(YMC s tab 0))(w2n(YMC s tab 8)/8)
(Build_table_arrays(YMC s tab 32)(YMC s tab 40)(YMC s tab 48)(w2n(YMC s tab 80)/2)).
Lemma Yqh {F}(s:state 64 F)hp r:
Ybb s hp r ->YAQ s(Yv r)=r.
Proof.
destruct r as[tab size lanes[ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
change(YdP s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
change(Ydj s tab(Yri slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold YAQ,YMC;cbn[Yv];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n Yy)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma Ya6 {F}(s:state 64 F)hp stop a b:
Ybb s hp a ->Ybb s stop b ->Yv a=Yv b ->a=b.
Proof. intros A B Same;rewrite <-(Yqh s hp a A),<-(Yqh s stop b B);now rewrite Same. Qed.
End QbW.

Module QacW.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Definition YawA {F}(s:state 64 F)hp msg(other:list table_instance):=
exists account storage,List.Forall2(YaP s msg)message_access_rows[account;storage] /\
YCd s account /\YCd s storage /\
exists owns,YcS s hp owns(other++[account;storage]) /\
List.NoDup(map Yv(other++[account;storage])).
Lemma Yjtc {F}(s:state 64 F)hp msg child other:
YawA s hp msg other ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->
Y8(memory s)child 176=Y8(memory s)msg 160 ->
exists account storage,Yv account=Y8(memory s)child 168 /\Yv storage=Y8(memory s)child 176 /\
Yas account=20 /\Yas storage=52 /\YaM s hp account /\YaM s hp storage /\
Yat(YV storage)account.
Proof.
intros(a & b & Rows & A & B & owns & (Items & Apart) & Unique)Ca Cb.
inversion Rows as[|? ? ? ? RA Rest];subst;inversion Rest as[|? ? ? ? RB End];subst.
destruct RA as((Da & Sa) & Wa & _),RB as((Db & Sb) & Wb & _).
change(Yj s msg 152=Word(Yv a))in Sa.
change(Yj s msg 160=Word(Yv b))in Sb.
assert(Ia:List.In a(other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ib:List.In b(other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ne:Yv a<>Yv b).
{ rewrite map_app in Unique;change(List.NoDup(map Yv other++[Yv a;Yv b]))in Unique.
apply(List.NoDup_remove_2(map Yv other)[Yv b](Yv a))in Unique.
intro E;apply Unique;apply in_or_app;right;cbn;auto. }
exists a,b;rewrite Ca,Cb;unfold Y8,Yj in *;rewrite Sa,Sb.
repeat first[reflexivity|exact Wa|exact Wb|exact A|exact B|apply(proj1(Items a Ia))|apply(proj1(Items b Ib))|exact(Apart a b Ia Ib Ne)|split].
Qed.
End QacW.

Module QgW.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Definition YehO(child:word 64)(b:word 64)(n:N):=b=child /\n=280.
Definition YeH {F}(s:state 64 F)hp child account storage:=
Yv account=Y8(memory s)child 168 /\Yv storage=Y8(memory s)child 176 /\
Yas account=20 /\Yas storage=52 /\YaM s hp account /\YaM s hp storage /\
Yat(YV storage)account /\Yat(YehO child)account /\Yat(YehO child)storage.
Lemma Y55 {F}(s:state 64 F)floor r child:
Ybb s floor r ->w2n floor<=w2n child ->Yat(YehO child)r.
Proof.
intros(Base & Width & Wide & Contents)Low b len c n[-> ->]Seg;right.
destruct(Ycu s floor _ _ _ _ Contents Base Wide c n Seg)as(_ & _ & End);lia.
Qed.


Lemma Ykr2 {F}(start:state 64 F):
(forall s child,reached QG.entry_call start(Yh guestFn_rollback_child_access)s ->
Ya s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64 /\YeH s hp child a b) ->
YbPG start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp & a & b & Room & Pa & Pb & Wa & Wb & Ra & Rb & Sep & ChildA & ChildB).
exists hp,a,b;exact(conj(proj1(Yh1e a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End QgW.

Module Qmy.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QYV Qbf QR4.
Import Qafc.
Import Qaft QaeI.
Theorem YjU {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let cap:=YcT a in
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Ynz base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(YbF6 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcT;lia).
assert(Rdy:YxL s tab(array_keys a)(array_nodes a)(array_order a)size(Qar.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(YatJ s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))LowBase Len Top Apart Run cell Own).
+ refine(YeT0 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qmy.

Module QaEY.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QbNp QbCv Qoi Qbf QR4.
Import QzM.
Import QbNq QV0 QbA.

Import Qmy QxQ QgW QeE Qjc.
Theorem YjOf {F}(s t:state 64 F)hp child account storage target key value ret:
YeH s hp child account storage ->YG child ->
Ybb s hp target ->Yat(YV account)target ->Yat(YV storage)target ->
Yo s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yv target) ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YeH t hp child account storage.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)Fr Ready Aa Ab Ptr Limit M T K V Run.
pose proof(YjU s t hp target key value ret Ready Ptr Limit M T K V Run)as W.
pose proof(YJ9 s t hp target key value ret Ready Ptr Limit M T K V Run)as High.
assert(P:forall r,YaM s hp r ->Yat(YV r)target ->YaM t hp r).
{ intros r R Sep;apply(Yed s t hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base & Width & Wide & Contents) & _).
intros b n x Seg Own;destruct(Ycu s hp _ _ _ _ Contents Base Wide b n Seg)as(Low & Len & Top).
exact(W b n x Low Len Top(proj1(YeZ _ _)Sep b n Seg)Own). }
assert(Keep:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply High;destruct Fr as(Low & End & _);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeH;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
End QaEY.

Module QtZ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Lemma YDx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
exists hp,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\YeH s hp child a b.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya6 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya6 s floor hp b storage(proj1 Rb)Bready Pb)).
exists hp;split;[exact H|split;[exact Al|split;[exact Limit|]]].
unfold YeH;rewrite Ac,St;unfold Y8;rewrite Sa,Sb;split;[exact Pa|split;[exact Pb|]].
rewrite <-Aeq in Aready;rewrite <-Beq in Bready;exact(conj Wa(conj Wb(conj(conj Aready(proj2 Ra))(conj(conj Bready(proj2 Rb))(conj Apart(conj Ca Cb)))))).
Qed.
End QtZ.

Module QmC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybd s /\Yge s ev /\YcR s bs pl rows n bo arr tx log builder msg fence first.
End QmC.

Module QGF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Theorem YfRX {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,Yl y=Yl x ->Live x ->Live y) ->
(forall x y:state 64 F,Yl y=Yl x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,reached driver s YU x ->evaluate(YU,x)=(None,y) ->
source_work YI YU x=Some j ->lower<=clock y ->Live x ->
Result y /\(Yal Yap y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(YaQ YI driver s)as(k & W).
destruct(YaDW s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->reached driver s Ycc u ->Result u ->(Yal Yap u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros At Before More;[exact Before|].
destruct(YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(YBe _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step(dec_clock x)y j' Inside Iter Cost ltac:(lia) (Lf x(dec_clock x)eq_refl(More On)))as(R & L).
apply IH;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter(or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace(YasN s));[exact(Rf s(YcY s)eq_refl R0)|intros _;exact(Lf s(YcY s)eq_refl L0)].
Qed.
End QGF.

Module QHg.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcB2 QcpO QcpC Qbe.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Lemma YaOD {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->
evaluate(YOc,s)=(Some(panSem.Return ret),t) ->
exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")n /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YM5).
pose proof(Ybg9 s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(Yar1 _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu & Cu & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdK entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YP _ _ _ _ Alloc(YP _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YaOF {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
exists(x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\YdA s x(w2n dst)(w2n n) /\
evaluate(YPi,x)=(Some(panSem.Return ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y1e with Seq ?p ?q=>destruct(Ydl p q s t ret(fun a b w R=>YlT p eq_refl a b w R)Run)as(u & Read & Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(Ycg1 s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu & Gu & W)end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbP 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydl p q entry z ret(fun a b w R=>YlT p eq_refl a b w R)Rest)as(x & Release & Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(Yabp entry x mark Ce Me Release)as(_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YP _ _ _ _ Release(YP _ _ _ _ Decode(YP _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YaOC {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->
evaluate(YOc,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")n /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(YbwA _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YM5).
pose proof(Ybg9 s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(Yar1 _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu & Cu & ->).
destruct(YbwA _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdK entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YP _ _ _ _ Alloc(YP _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.

Lemma YaOE {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y1e,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\YdA s x(w2n dst)(w2n n) /\
evaluate(YPi,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y1e with Seq ?p ?q=>destruct(YcwM(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u & Read & Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(Ycg1 s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu & Gu & W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbwA _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbP 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YcwM(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x & Release & Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(Yabp entry x mark Ce Me Release)as(_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YP _ _ _ _ Release(YP _ _ _ _ Decode(YP _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QHg.

Module QIS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.




Example immediate_tail_checked:Yd9(effect_function YcE 2)YPi=true.
Proof. vm_compute;reflexivity. Qed.
End QIS.

Module Qafd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Definition Ya0F key:exp 64:=Op Add[Var Local(strlit "stk");Panop Mul[Op Sub[Op Sub[Var Local(strlit "sp");panLang.Const(n2w 1)];Var Local key];panLang.Const(n2w 32)]].
Definition YaeD(base sp index:word 64):=(base+n2w(32*(w2n sp-1-w2n index)))%w.
Lemma YblG {F}(s:state 64 F)key base sp index:
Ya s(strlit "stk")base ->Ya s(strlit "sp")sp ->Ya s key index ->w2n index<w2n sp ->
eval s(Ya0F key)=Some(ValWord(YaeD base sp index)).
Proof.
intros B H I Range;cbn[Ya0F eval extra.OPT_MMAP];rewrite B,H,I;cbn.
assert(U:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
assert(V:w2n(sp-n2w 1-index)%w=w2n sp-1-w2n index)by(rewrite word_sub_w2n;[now rewrite U|rewrite word_ls_w2n;apply N.leb_le;lia]).
rewrite(proj1 WORD_ADD_0).
change(Some(ValWord(base+(sp-n2w 1-index)*n2w 32)%w)=Some(ValWord(YaeD base sp index))).
unfold YaeD;
replace(32*(w2n sp-1-w2n index))with(w2n(sp-n2w 1-index)%w*32)by lia.
rewrite <-word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Lemma YbRg(base sp index cap ev:word 64):
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n index<w2n sp ->
w2n base<=w2n(YaeD base sp index) /\w2n(YaeD base sp index)+32<=w2n ev.
Proof.
intros Fit Size I;unfold YaeD;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qafd.

Module QE6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YaBG n)].
Lemma push_charge_checked n:Yd9(effect_function YcE 1)(push_charge n)=true.
Proof. reflexivity. Qed.
End QE6.

Module Qaf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ya7(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
End Qaf1.

Module QPC.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcpM.
Import QXb.
Definition Yfcl(b:N):exp 64 :=
Op Sub[Var Local(strlit "op");Const(n2w 143)].
Definition YcC4 b:prog 64 :=
Seq(panLang.Call(Some(None,None))(strlit "op_swap")[Yfcl b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=
match YfR(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YcC3:=List.map N.of_nat(List.seq 144 16).
Example reflected_swap_routes:
List.map routed_leaf YcC3=List.map(fun b=>Some(YcC4 b))YcC3.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycck b:144<=b<=159 ->routed_leaf b=Some(YcC4 b).
Proof.
intros Range;apply(YcXs _ _ _ _ reflected_swap_routes).
unfold YcC3;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YheG {F} (s:state 64 F)b:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->eval s(Yfcl b)=Some(ValWord(n2w(b-143))).
Proof.
intros Range O;unfold Yfcl;cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 143)%w)=Some(ValWord(n2w(b-143)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 143:word 64)%w)YcC3=List.map(fun i:N=>w2n(n2w(i-143):word 64))YcC3)by(vm_compute;reflexivity).
assert(In:List.In b YcC3)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YcXs _ _ _ _ Table In).
Qed.
Definition YayQ(n:word 64):=FEMPTY |+ (strlit "item",ValWord n).
Lemma YheM n:
lookup_code Yi(strlit "op_swap")[ValWord n]=Some(Yh guestFn_op_swap,(YayQ n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_swap")=Some([(strlit "item",One)],(Yh guestFn_op_swap,One)))by(vm_compute;reflexivity).
rewrite L;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma Yccm {F} b(s t:state 64 F)rv:
144<=b<=159 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->
evaluate(YcC4 b,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(Yh guestFn_op_swap,set_locals(YayQ(n2w(b-143)))(dec_clock s))=(Some(panSem.Return v),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold YcC4 in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YheG s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YheM in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _ <-|discriminate Run].
repeat eexists.
Qed.
Lemma YcC5 {F} b(s t:state 64 F)rv:
144<=b<=159 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->
evaluate(YcC4 b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
exists u,evaluate(Yh guestFn_op_swap,set_locals(YayQ(n2w(b-143)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold YcC4 in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YheG s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YheM in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_swap,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
End QPC.

Module Qx9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QE6 QmC.
Definition YaJl(b:N):= ((95<=?b) && (b<=?127)) || YvU YcE 3(n2w b).
End Qx9.

Module Qaqm.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn Qa6 QKy Q9N.
Import Qkj.
Import QaQ.
Import QjN.
Import QagH QjD QhL Qcl QY3 Qap QaE Qci.
Lemma Yg8I {F}(post u:state 64 F)rec:
code post=Yi ->globals u=globals post ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=dimword 64 ->
caller_path(Ylj "frame_start")Ycq u prepared post ->
forall a,w2n a<scratchStart ->memory u a=memory post a.
Proof.
intros C G Cur Low Fit Path a Small;rewrite G in Cur.
destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
destruct(YSD post last rec C Cur Snap)as(_ & Keep);injection Same as Mt _.
rewrite <-Mt;apply Keep;intro E;subst a;rewrite Yq in Small by lia;lia.
Qed.
End Qaqm.

Module Qcj.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QgW Qap QbA.
Definition Ybf {F}(s:state 64 F)child msg:=
Y8(memory s)child 168=Y8(memory s)msg 152 /\Y8(memory s)child 176=Y8(memory s)msg 160.
Lemma Ym7 {F}(s t:state 64 F)child msg:
memory t=memory s ->Ybf s child msg ->Ybf t child msg.
Proof. unfold Ybf;now intros ->. Qed.
Lemma YeJI {F}(s t:state 64 F)bs tx msg fence first owns child:
YaR s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YG child ->
(forall addr,YGr owns addr ->memory t addr=memory s addr) ->
Ybf s child msg ->Ybf t child msg.
Proof.
intros G Region Fr Keep(Ac & St).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & MsgEnd & First & _).
destruct Fr as(Scratch & End & _);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Keep;right;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Keep;assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)). }
unfold Ybf;rewrite !C,!M by lia;auto.
Qed.
End Qcj.

Module QaR.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA Qe0 QaG QcP.
Definition YZ {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YcS s hp owns((old++fresh)++warm) /\List.NoDup(map Yv((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma YAW {F}(s:state 64 F)bs tx msg fence first owns:
YaR s bs tx msg fence first owns ->
YZ s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Group & Unique & Bounds).
exists h,os,fs,ws;exact(conj H(conj A(conj Max(conj Bs(conj Tx(conj Fence(conj Msg(conj Top(conj B(conj T(conj O(conj R(conj W(conj(Y2c s h owns _ Group)(conj Unique Bounds))))))))))))))).
Qed.
Lemma Ypw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet stop:
let base:=YR bs pl rows n bo arr tx log builder fence first in
YZ s bs tx msg fence first(Yag base packet stop) ->
Yak s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros base(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & (Members & Apart) & Unique & Bounds).
exists h,os,fs,ws;split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact Top|]]]]]]]].
split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact W|]]]]].
split;[split;[|exact Apart]|split;[exact Unique|intros b len Own;apply Bounds;now left]].
intros r In;destruct(Members r In)as(Ready & Places);split;[exact Ready|].
intros b len d size Own Reg;exact(Places b len d size(or_introl Own)Reg).
Qed.
End QaR.

Module QaYB.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Import QaR.
Theorem YgxQ {F}(s t:state 64 F)bs tx msg fence first owns child hp a b o row tab key value ret:
YZ s bs tx msg fence first owns ->Yo s hp ->YeH s hp child a b ->YG child ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
o<>warm_fields ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeH t hp child a b.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Ptr C Fr Ac St Other Member Slot M T K V Run.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Sel:exists r,List.In r(old++fresh) /\YaP s(owner_record o bs tx msg)row r).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |contradiction].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & r & post & -> & Bind);exists r;split;[apply in_or_app;left;apply in_elt|exact Bind].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & r & post & -> & Bind);exists r;split;[apply in_or_app;right;apply in_elt|exact Bind]. }
destruct Sel as(r & Ir & ((_ & Tab) & _));rewrite Slot in Tab;injection Tab as ->.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Aeq:a=account)by(exact(Ya6 s hp hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya6 s hp hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q[account;storage] ->Yv r<>Yv q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2(map Yv(old++fresh))[Yv storage](Yv account)Unique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir.
- change(List.NoDup(map Yv(old++fresh)++[Yv account;Yv storage]))in Unique.
pose proof(List.NoDup_remove_1(map Yv(old++fresh))[Yv storage](Yv account)Unique)as TailUnique.
apply(List.NoDup_remove_2(map Yv(old++fresh))[](Yv storage)TailUnique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir. }
refine(YjOf s t hp child a b r key value ret C Fr(proj1(proj1 Group r R))_ _ Ptr Limit M T K V Run).
- rewrite Aeq;exact(proj2 Group r account R Ia(Dis account ltac:(cbn;auto))).
- rewrite Beq;exact(proj2 Group r storage R Ib(Dis storage ltac:(cbn;auto))).
Qed.
End QaYB.

Module Qavs.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Import QaYB.
Theorem YgZ4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b o row tab key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YeH s hp child a b ->YG child ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
o<>warm_fields ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeH t hp child a b.
Proof.
exact(YgxQ s t bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)child hp a b o row tab key value ret).
Qed.
End Qavs.

Module QcVp.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA Qad QZ Q9h.
Import QcD QQ QaG QacW QR4 QOY QBo QeE Qaq Qjo Qbf.
Lemma Yjtb {F}(s t:state 64 F)hp msg other:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
YawA s hp msg other ->YawA t hp msg other.
Proof.
intros Mem Dom Byte(a & b & Rows & A & B & owns & G & ND).
assert(Items:forall q,List.In q(other++[a;b]) ->YCd s q ->YCd t q).
{ intros q I Q;exact(proj2(Yhs s t hp q Mem Dom Byte(conj(proj1(proj1 G q I))Q))). }
exists a,b;split.
- inversion Rows as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rb End];subst.
constructor;[|constructor;[|constructor]];unfold YaP,Yaj,Yj in *;rewrite Mem,Dom;assumption.
- split;[apply Items;[apply in_or_app;right;cbn;auto|exact A]|split;[apply Items;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[apply(Yki s t hp hp owns _ G(N.le_refl _)Dom Byte);intros;now rewrite Mem|exact ND].
Qed.
Lemma Yjtd {F}(s t:state 64 F)hp msg other:
Yl t=Yl s ->YawA s hp msg other ->YawA t hp msg other.
Proof. intro Fr;exact(Yjtb s t hp msg other(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)). Qed.
End QcVp.

Module QE7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QU9 QaO Qco QpO QkX QaB Qhz QcZ.
Definition warm_mark_args:list(exp 64):=[Yf3 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcP Qgr QaA Qdk Qa4 QaT QbT Qaq.
Import QcVp QacW QcD.
End QE7.

Module Qamm.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QbNp QbCv Qoi QeE Qbf QR4.
Import QzM.
Import QbNq QV0 QbA.
Import Qjc QgW.
Lemma YaSm {F}(s:state 64 F)hp r:
YaM s hp r ->YaM s Yy r.
Proof.
intros((Base & Width & Wide & Min & Ak & An & Ao & End & Rest) & Link).
pose proof Rest as(pos & next & live & slots & Layout & _);pose proof Layout as((_ & _ & Hi) & _).
exact(conj(conj Base(conj Width(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj Hi Rest))))))))Link).
Qed.
End Qamm.

Module QrC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qzl Q0N.
Definition YaJ5 tab ord cap(key hp:word 64)size:=
w2n key+size+7<=w2n(tab:word 64) \/ (YanC ord cap key /\ aligned 3 key /\ w2n key+size<=w2n hp).
Lemma YaQ1 {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:
YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->
YaJ5 tab ord cap key hp size ->YHk tab ord cap key size /\Yoi tab hp ks ns ord cap stride key size.
Proof.
intros Lay Room Ah[Below|(After & Align & End)];pose proof Lay as((H & N & O) & K & KN & _).
- split;[right;lia|split;[apply YbMT;lia|split;[lia|apply(YbMS s tab ks ns ord pos size stride cap key Lay);[apply YbMT;lia|lia]]]].
- split;[left;exact After|];unfold YanC in After.
apply aligned_iff in Align,Ah;change(w2n key mod 8=0)in Align;change(w2n hp mod 8=0)in Ah.
assert(Cells:forall a,Yct key size a ->w2n key<=w2n a /\w2n a+8<=w2n hp).
{ intros a(j & J & ->);rewrite(Ynn key size j ltac:(pose proof(w2n_lt hp);lia)J);lia. }
split;[intros a Read;destruct(Cells a Read);split;[assumption|right;lia]|split;[lia|split;[right;lia|]]].
intros a Read;destruct(Cells a Read);unfold Yu4;repeat split;right;lia.
Qed.
End QrC.

Module Qapa.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli Qbf.
Import QrC.
Theorem YcwB {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaJ5 tab(array_order a)(YcT a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready & Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
destruct(YaQ1 s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(YcT a)key size(Qar.table_stride r)Lay0 End0 Al Relative)as(Sep & Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_ & Bound & _);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(YaGV s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcT a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(YewE s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(Ycwz s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qapa.

Module Qaka.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QYV QrC Qbf QR4.
Theorem YbiI {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let cap:=YcT a in
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
YHk tab(array_order a)cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,(w2n Yy<=w2n cell \/ (88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp)) ->
Ynz base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r) ->
YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready & Shape)Heap Limit Sep KeyFit M T K V Run base bytes cell Where Apart Own.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(YbF6 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(YbJm s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,YcT;lia).
assert(Rdy:YxL s tab(array_keys a)(array_nodes a)(array_order a)size(Qar.table_stride r)cap pos frontier)by(split;[exact Fresh|exists rt,l,g;auto]).
destruct Where as[High|(Base & Len & Top)].
* exact(YbMB s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier(Word value)key ret Rdy(proj1 Nx)ltac:(lia)ltac:(lia)MinCap Heap Floor Limit M T V K Width Run cell High).
* assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(YatJ s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V(or_intror(conj Width(conj Rdy Bounds)))Base Len Top Apart Run cell Own).
+ exact(YgHK s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row Sep KeyFit M T V K Width Run base bytes cell Apart Own).
Qed.
End Qaka.

Module QbmX.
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
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QbNp QbCv Qoi QeE QR4.
Import QzM.
Import QbNq QV0 QbA.
Import Qjc QgW.
Import Qamm QrC Qapa Qaka Qbf.
Theorem YkFG {F}(s t:state 64 F)hp r peer child key value ret:
YaM s hp r ->YaM s hp peer ->Yat(YV peer)r ->
YG child ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaJ5(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->Y8(memory t)child off=Y8(memory s)child off) /\
exists stop target,w2n hp<=w2n stop /\Yv target=Yv r /\Yas target=Yas r /\
YaM t stop target /\YaM t stop peer /\Yat(YV peer)target /\
Yat(fun b n=>b=child /\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base & Width0 & Wide & Min & Ak & An & Ao & End0 & pos0 & z & ls & slots0 & Lay0 & _) & _).
destruct(YaQ1 s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Relative)as(Sep0 & _ & KeyRoom & _).
pose proof(YbiI s t hp r key value ret R Ptr Limit Sep0 ltac:(pose proof(w2n_lt hp);lia)M T K V Run)as W.
pose proof P as((PB & PW & PS & PC) & _).
assert(Pt:YaM t hp peer).
{ apply(Yed s t hp peer P(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(Ycu s hp _ _ _ _ PC PB PS b len Seg)as(Low & Len & Top).
exact(W b len c(or_intror(conj Low(conj Len Top)))(proj1(YeZ _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low & Hi & _);change(w2n Yy<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold Y8;f_equal;apply(W child 280 _).
+ left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(proj1(YeZ _ _)(Y55 s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+ unfold YA;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YcwB s t hp r key(Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns & ord & stop & H & Align & New)].
+ pose proof(Y55 t Yy r child(proj1(YaSm t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+ set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_ & _ & _ & Min2 & Ak2 & An2 & Ao2 & End & pos & next & live & slots & Layout & _).
pose proof Layout as((_ & NR & _) & _ & KN & _).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(Y55 t Yy q child(proj1(YaSm t stop q New))(proj1 Fr))as Child.
pose proof(YeZE s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(YpT t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End QbmX.

Module QdlO.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW QeE Qamm Qap.
Import QbmX QrC Q0N.
Theorem YhQe {F}(s t:state 64 F)floor hp child a b key value ret:
YeH s floor child a b ->YG child ->w2n floor<=w2n key ->aligned 3 key ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->
mapped s ->Ya s(strlit "t")(Y8(memory s)child 168) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,w2n hp<=w2n stop /\YeH t stop child target b.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)Fr KeyLow AlKey Ptr Al Lim Fit M T K V Run.
rewrite <-Pa in T.
assert(Rel:YaJ5(Yv a)(array_order(table_arrays_at a))(YcT(table_arrays_at a))key hp(Yas a)).
{ right;split;[pose proof Ra as((_ & _ & _ & _ & _ & _ & _ & End & _) & _);unfold YanC;lia|rewrite Wa;auto]. }
apply(YpT s floor hp a ltac:(lia))in Ra.
apply(YpT s floor hp b ltac:(lia))in Rb.
destruct(YkFG s t hp a b child key value ret Ra Rb Apart Fr Ptr Al Lim Rel M T K V Run)as(Keep & stop & target & Grow & Adr & Width & Updated & Peer & Sep & Child).
exists stop,target;split;[exact Grow|unfold YeH;rewrite(Keep 168 ltac:(lia)),(Keep 176 ltac:(lia)),Adr,Width].
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Updated(conj Peer(conj Sep(conj Child Cb)))))))).
Qed.
End QdlO.

Module QsA.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Local Opaque guestAst.
Import Qab QdE QtD.
Import QeG QmN QOk QLi Qyc Qbq Qb1 Qns QbU Qao QaE QZ0 Qcl Qag Q4i Qiy Qm3 Qa1 QdW Qfc QdH Qac QbK Qqv QfU.
Import QTv Q4U.
Import QT8 QaO QbI QaI Qad Qaw QQk Qsi QZ.
Import alignment.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import lemmas.
Import asm.
Import panLang.
Import Qaau QjZ QbD Qam Qbi Qax Qao QcZ.
Import QaX Qat QMt Qn4 Qir.
Local Opaque guestAst Yi evaluate.
Import Qgh.
Import QaM QOO Qac.
Import QYN QsF QAg Qbs QaY Qae Qad QnG Qbc Qdl.
Import Qabx QaI QcD QhY Qbe Qak Qag.

Import QeQ QU9 QaO Qco QpO QkX QaB Qhz QcZ.
Import QE7 QgW QdlO Qcd QbA.
Lemma Yh5 {F}(s t:state 64 F)hp child a b:
Yl t=Yl s ->YeH s hp child a b ->YeH t hp child a b.
Proof.
intros Fr(A & B & Wa & Wb & Ra & Rb & Apart & Ca & Cb);pose proof(f_equal(@memory 64 F)Fr:memory t=memory s)as Mem.
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yhs s t hp a Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Ra)(conj(Yhs s t hp b Mem(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Theorem YlJA {F}(s t:state 64 F)child tab key floor hp a b ret:
mapped s ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->YeH s floor child a b ->YG child ->
w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop target,w2n hp<=w2n stop /\YeH t stop child target b.
Proof.
intros M K Ev(D & Slot)Rows Fr Low Ak Hp Ah Lim Fit Run.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;rewrite K in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Addr:Y8(memory en)child 168=tab)by(change(Y8(memory s)child 168=tab);unfold Y8;unfold Yj in Slot;rewrite Slot;reflexivity).
destruct(YhQe en fin floor hp child a b key(n2w 1)rv(Yh5 s en _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit M ltac:(rewrite Addr;reflexivity)eq_refl eq_refl SetCall)as(stop & target & Span & Post).
assert(Out:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
exists stop,target;exact(conj Span(Yh5 fin t _ _ _ _ Out Post)).
Qed.
Theorem YfNc {F}(s t:state 64 F)child tab key floor hp a b:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->YeH s floor child a b ->YG child ->
w2n floor<=w2n key ->aligned 3 key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(delegated_warm,s)=(None,t) ->
locals t=locals s /\exists stop target,w2n hp<=w2n stop /\YeH t stop child target b.
Proof.
intros M K Ev Slot Rows Fr Low Ak Hp Ah Lim Fit Run.
destruct(YcW s t None _ _ Run)as(fn & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YlJA entry z child tab key floor hp a b ret M eq_refl Ev Slot(Yh5 s entry _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit Call)as(stop & target & Span & Post).
split;[exact Names|exists stop,target;exact(conj Span(Yh5 z t _ _ _ _ Outer Post))].
Qed.
End QsA.

Module QfY.
Import QlY.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import QaA Qgr Qbm.
Import Qrx.
Import QcP.
Import Qas8.
Import Qavs Qbf QgW QaG QsA QbA Qap.
Lemma Ycd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl t=Yl s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E G;pose proof G as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Gl:globals t=globals s)by(exact(f_equal(@globals 64 F)E)).
refine(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp G H _ Al(conj(N.le_refl _)Lim)_ _ _ _ _);try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.
Lemma Ybl5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b row key name:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->YG child ->YeH s hp child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
List.In row tx_rows ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
YeH t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Member Key Run;pose proof G as(h & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YgZ4 en fin bs pl rows n bo arr tx log builder msg fence first child hp a b transaction_fields row _ key(n2w 1)rv(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yh5 s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yh5 fin t _ _ _ _ Exit New).
Qed.
Lemma YcgD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b addr ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->YG child ->YeH s hp child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YeH t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Addr Run;pose proof G as(h & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en(owner_record block_fields bs tx msg)(record_offset row)=Word(Yv item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YgZ4 en fin bs pl rows n bo arr tx log builder msg fence first child hp a b block_fields row _ addr(n2w 1)rv(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(Yh5 s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem)ltac:(discriminate)Member SlotE Me T K V Body)as New.
exact(Yh5 fin t _ _ _ _ Exit New).
Qed.
End QfY.

Module QbbW.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QgW QeE QbA Qbf Qcd Qap QPB.
Theorem YfRb input ctxt s0 k sys dispatch en last lower bs child hp a b rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF dispatch ->reached YaF dispatch after_block_read en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yo en hp ->w2n hp<=w2n Yy ->w2n YF<=w2n bs ->
w2n bs<=w2n(Yv a) ->w2n bs<=w2n(Yv b) ->YG child ->
(forall f,f=168 \/f=176 ->Yf0 dispatch(child+n2w f)%w) ->
YeH en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YeH last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Order(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb)Run Time.
pose proof(Yn _ _ _ _ _ _ Active Site)as W;pose proof(Yn _ _ _ _ _ _ Sys W)as Root.
destruct(Yac9 input ctxt s0 k sys after_block_read en D Sys W)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(Yv r) ->YaM en hp r ->YaM last hp r).
{ intros r Low R;apply(Yed en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base & Width & Wide & Rep) & _).
pose proof Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
pose proof Lay as((HR & NR & OR) & KL & KN & _).
intros base len addr Seg(Lo & Hi);pose proof(Ycu en hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(YjH en last addr rv(YN _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia)Nib ltac:(lia)ltac:(lia)U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->Y8(memory last)child f=Y8(memory en)child f).
{ intros f Fld;unfold Y8;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low & End & _);change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base & Width & Wide & Rep) & _).
destruct(Ycu en hp _ _ _ _ Rep Base Wide(Yv a)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
apply(YfRc input ctxt s0 k dispatch en last rv nib _ D(Yn _ _ _ _ _ _ Sys Active)Site High(Order _ Fld)Nib);[change(w2n hp<=scratchStart)in Limit;lia|exact Run]. }
unfold YeH;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbbW.

Module Q2z.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QR4 QBo QOY QcD QnD Qcd.
Import QZc.
Lemma Ybvv {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
YaR s bs tx msg fence first owns ->
(forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->
Yak s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsF & TxF & Fence & Top & First & Bs & Ts & Block & Tx & Warm & (Items & Apart) & Unique & Bounds)Cover.
apply Y84;exists hp,old,fresh,warm.
split;[exact H|split;[exact Al|split;[exact Limit|split;[exact BsF|split;[exact TxF|split;[exact Fence|split;[exact Top|split;[exact First|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[split;[|exact Apart]|]]]]]].
- intros r I;destruct(Items r I)as(R & Sep);split;[exact R|intros b len c k O Seg;exact(Sep _ _ _ _(Cover _ _ O)Seg)].
- split;[exact Unique|intros b len O;apply Bounds;now apply Cover].
Qed.
End Q2z.

Module QbR7.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Lemma Yb9V {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
Yat owns a /\Yat owns b.
Proof.
intros owns(hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(Ya6 s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(Ya6 s floor hp b storage(proj1 Rb)Bready Pb)).
rewrite Aeq,Beq;exact(conj(proj2(proj1 Group account Ia))(proj2(proj1 Group storage Ib))).
Qed.
End QbR7.

Module Qtv.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU.
Import QPB Qap QbA QfY QsA QbbW Q2z.
Import Qa6 Qf8 Qbc QaG Qaq QbR7 QgW Qcd QeE Qcj.
Import Qbf Qa4 QtZ.
Lemma YbFP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
YeH s floor child a b ->Ybf s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[104;112;120;168] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
YeH t hp child a b /\Ybf t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h & H & Al & Lim & R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(Yb9V s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fence & Top & First & _).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[104;112;120;168] ->i<=168)by(intros i[<-|[<-|[<-|[<-|[]]]]];lia).
assert(P:forall r,YaM s hp r ->Yat owns r ->YaM t hp r).
{ intros r Row Sep;apply(Yed s t hp r Row Dom Byte);intros base len addr Seg(Start & End).
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YS in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->Y8(memory t)child i=Y8(memory s)child i)by(intros i I;unfold Y8;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia]. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split;[unfold YeH;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybf in *;rewrite !C,!M by auto;exact L.
Qed.
End Qtv.

Module Qa1O.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn Qa6 QKy Q9N.
Import Qkj.
Import QaQ.
Import QjN.
Import QagH QjD QhL Qcl QY3 Qap Qci.
Import QbF Qaqm QaA QaB QaE Qtv QaG QgW Qcj QhH Qel QG QQ Qau QeG QbK.
Lemma Yg2C {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->Ybf s child msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros G R L Dom Byte Heap Slots;pose proof G as(hp & _ & _ & _ & H & _ & Limit & _).
exists hp;apply(YbFP s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte);[intros addr Bound _;apply Heap;change(w2n hp<=scratchStart)in Limit;lia|exact Slots].
Qed.
Lemma Ylfu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->Ybf s child msg ->
memaddrs t=memaddrs s ->be t=be s ->code s=Yi ->globals t=globals s ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->caller_path(Ylj "frame_start")Ycq t prepared s ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros G R L Dom Byte C Gl Cur Fr Low Gap Path.
apply(Yg2C s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
- exact(Yg8I s t rec C Gl Cur Low ltac:(pose proof(w2n_lt child);lia)Path).
- intros off O;rewrite Gl in Cur;destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
destruct(YSD s last rec C Cur Snap)as(_ & Keep);injection Same as Mt _;unfold Yj;rewrite <-Mt;apply Keep;intro E;apply(f_equal w2n)in E.
pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ykoe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec rv:
Yak s bs pl rows n bo arr tx log builder msg fence first ->YeH s floor child a b ->Ybf s child msg ->
mapped s ->Ybd s ->YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->
exists hp,YeH t hp child a b /\Ybf t child msg.
Proof.
intros G R L M Empty Ev Cur Fr Low Gap Q Run.
destruct(Yag8 s t child rec rv M Empty Ev Cur Fr Gap Q Run)as(_ & Keep).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yg2C s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yj;apply Keep;split.
+ intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qa1O.

Module QD8.
Import QEH QM5 QaA.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU.
Import QPB QtZ Qap QbA QfY QsA QbbW Q2z.
Import Qa6 Qf8 Qbc QaG Qaq QbR7 QgW Qcd QeE Qcj.
Lemma child_rows_data {F}(s t:state 64 F)hp child a b:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YeH s hp child a b ->YeH t hp child a b.
Proof.
intros Mem Dom Byte(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);unfold YeH;rewrite Mem.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yhs s t hp a Mem Dom Byte Ra)(conj(Yhs s t hp b Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Lemma YaaA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeH s hp child a b ->Ybf s child msg ->YG child ->Yah bs tx ->
memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YeH t hp child a b /\Ybf t child msg.
Proof.
intros buf G R L Fr(Lo & Hi)Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(Yb9V s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A & B).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(O:owns buf 64)by(left;apply active_key_region).
assert(P:forall r,YaM s hp r ->Yat owns r ->YaM t hp r).
{ intros r Row Sep;apply(Yed s t hp r Row Dom Byte);intros base len addr Seg(Start & End);apply Around;specialize(Sep buf 64 base len O Seg);unfold YS in Sep;lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).
change(w2n buf+64<=w2n tx)in Hi.
assert(KeepC:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Around;right;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Around;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[unfold YeH;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybf in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
End QD8.

Module QdN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QgR Qab.
Import Qa7 Qa1O QgW Qcj.
Import Qag QD8 QtZ Qaq QaG Qbf Qtv.
Definition YcZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:=
Yak s bs pl rows n bo arr tx log builder msg fence first /\
(exists hp,YeH s hp child a b) /\Ybf s child msg.
Lemma Yx2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first child a b ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->
YcZ t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G & (floor & R) & L)Keys Dom Byte Heap Slots;pose proof G as(hp & _ & _ & _ & H & Al & Limit & _).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(W:forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr)by(intros;apply Heap;change(w2n hp<=scratchStart)in Limit;lia).
split;[apply(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Limit));try assumption;apply Keys;cbn;auto|].
destruct(YbFP s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte(fun addr Bound _=>W addr Bound)Slots)as(Rt & Lt);split;[exists hp;exact Rt|exact Lt].
Qed.
Lemma Yoe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YcZ s bs pl rows n bo arr tx log builder msg fence first child a b ->
YcZ t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros E D B L;apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first child a b L);try assumption.
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
- intros;unfold Yj;now rewrite(f_equal fst E:memory t=memory s).
Qed.
End QdN.

Module QO3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QgR Qab.
Import Qa7 Qa1O QaG QgW Qcj.
Import QdN.
Lemma Ye8T {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first a b:
Ydv Y5Y f=true ->mapped s ->YD s ev ->YG ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & Look & _);rewrite(proj1 M)in Look.
pose proof(YvH _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i Y3P ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(YAI p en ev _ _ addr(proj1 M)Ev(Yyb _ _ Globals) (YvH _ _ Calls)Check Away)as Safe.
exact(YgH p en addr(proj1 M)Safe(p,en)(reached_root _ _) (Qbw.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(Yzm k _ Closed s f args p ls rt(proj1 M)Enter Name)as Bdy.
exact(Yao _ _ Closed(p,en)(proj1 M)Bdy r t Run).
- intros addr H;apply Keep;intros i[<-|[<-|[<-|[<-|[]]]]];apply Ypy;try exact Fr;lia.
- intros off O;unfold Yj;apply Keep;intros i I E;apply Ydg in E;[destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|change(dimword 64)with 18446744073709551616;lia|destruct I as[<-|[<-|[<-|[<-|[]]]]];reflexivity].
Qed.
Lemma YdMB {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YD s ev ->YG ev ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YBw s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read).
exact(proj2(proj2(YDF s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(YNo s t tag exn(proj1 M)Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(YBw s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Read);now rewrite(proj1(YDF s t ev sp rv Ev Read Run)).
+ now rewrite(f_equal snd(YNo s t tag exn(proj1 M)Run):globals t=globals s).
- intros addr H;apply Keep;apply Ypy;try exact Fr;lia.
- intros off O;unfold Yj;apply Keep;intro E;destruct O as[->| ->];apply Ydg in E;[discriminate|reflexivity|reflexivity|discriminate|reflexivity|reflexivity].
Qed.
End QO3.

Module Q8F.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import Parameters.
Import QaE QgR QOh QN4 Qpu.
Definition YaTn(ev addr:word 64):=forall i,List.In i[8;16;232] ->addr<>(ev+n2w i)%w.
Definition YdfT {F}(s t:state 64 F)(ev top:word 64):=forall addr,w2n top<=w2n addr ->YaTn ev addr ->memory t addr=memory s addr.
Lemma YiX9 {F}(s t:state 64 F)ev ns sp cap top:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "ns")ns ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=w2n top ->evaluate(YdxN,s)=(None,t) ->YdfT s t ev top /\YD t ev /\Yj t ev 8=panSem.Word ns /\locals t=locals s /\Yj t ev 232=panSem.Word cap /\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(Ya3 _ _ _ _ Run)as(u & Copy & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & Base & Size).
destruct(QfZ.copy_call_range s u(Var Local(strlit "ns")) (Ya7(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)])ns(32*w2n sp) (proj1 M)Ns(YcDN _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt top);lia)Copy)as(Loc & Around).
pose proof(globals_check_sound _ YzT YdxL eq_refl s u _(proj1 M)Copy)as Gu.
assert(Eu:YD u ev)by(unfold YD;rewrite Gu;exact Ev).
assert(Nu:Ya u(strlit "ns")ns)by(unfold Ya;rewrite Loc;exact Ns).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns))Base)as(_ & New & B).
destruct(Ybi _ _ _ _ Base)as(Lv & Gv).
assert(Ev':YD v ev)by(unfold YD;now rewrite Gv,Gu).
assert(Cv:Ya v(strlit "ncap")cap)by(unfold Ya;rewrite Lv,Loc;exact Cap).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap))Size)as(_ & NewCap & Z).
destruct(Ybi _ _ _ _ Size)as(Lt & Gt).
split;[intros a Bound Away;rewrite Z,B by(apply Away;cbn;auto);apply Around;right;lia|].
split;[unfold YD;now rewrite Gt,Gv,Gu|split;[unfold Yj;rewrite Z;[exact New|intro E;apply Ydg in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem YiX0 {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(Ybfi,s)=(None,t) ->YdfT s t ev top /\YD t ev /\locals t=locals s /\exists base,Yj t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*w2n capacity<=w2n top /\Yj t ev 232=panSem.Word capacity /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(YaFG _ _ _ _ _ s t E)as(vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(YcDN _ _ _ Cap)as Bytes.
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64)in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
destruct(Yya bytes entry u val(proj1 M)eq_refl B)as(p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=Ypx bytes top)in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity)by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(YP _ _ _ _ B M).
assert(Ex:YD x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:Ya x(strlit "sp")sp /\Ya x(strlit "ncap")capacity)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(YiX9 x z ev ns sp capacity top Map Fr Ex eq_refl(proj1 K)(proj2 K)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt top);lia)Install)as(Copy & Active & Ptr & Loc & NewCap & Gl).
split;[|split;[exact Active|split;[unfold YcP;cbn[locals set_locals];rewrite Loc;apply YbjV|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(YcP s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Bound Away;change(memory z a=memory s a);rewrite(Copy a Bound Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Q8F.

Module QoK.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik Qq7 QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import Parameters.
Import QaE QgR QOh QN4 Qpu.
Import QUN QGr QHe Qjt QcE QdO Qah QbU.
Import Q8F.
Lemma YiX5 {F} (s t:state 64 F)ev sp cap fp top:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "sp")sp ->Ya s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(Yari,s)=(None,t) ->YdfT s t ev top /\YD t ev /\locals t=locals s /\exists base,Yj t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*Yyn cap<=w2n top /\Yj t ev 232=panSem.Word(n2w(Yyn cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64)by(unfold size;change(dimword 64)with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul[Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn[eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap)at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn[Yari evaluate_body]in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq Ybpa Ybfi,x)with(o,u)=>(o,YcP s u(strlit "ncap"))end=(None,t))in E.
destruct(evaluate(Seq Ybpa Ybfi,x))as[r u]eqn:B in E;injection E as -> <-.
destruct(Ya3 _ _ _ _ B)as(y & Clamp & Alloc).
pose proof(YehW x y size eq_refl Fit Clamp)as Y.
set(n:=Yyn cap).
assert(Ncap:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,Yyn;change(dimword 64)with 18446744073709551616;lia]).
assert(Env:Yx y=Yx s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,Yyn;fold size;destruct(N.ltb_spec 1024 size)as[Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn[set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as(Eq & My & Loc);pose proof(f_equal snd Eq)as G;change(globals y=globals s)in G.
assert(Keys:Ya y(strlit "sp")sp /\Ya y(strlit "ncap")(n2w n))by(unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:YD y ev)by(unfold YD;now rewrite G).
destruct(YiX0 y u ev sp(n2w n)fp top My Fr Ey(proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi)ltac:(rewrite G;exact Lo)Floor O ltac:(rewrite Ncap;unfold n,Yyn;lia)ltac:(rewrite Ncap;apply N.le_min_l)Alloc)as(Keep & Eu & Lu & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
split;[intros a BoundA Away;change(memory u a=memory s a);rewrite(Keep a BoundA Away);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold YcP;cbn[set_locals locals];rewrite Lu,Loc;apply YbjV|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem YaBr {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->YG ev ->YD s ev ->Yj s ev 16=panSem.Word sp ->Yj s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YdfT s t ev top /\(w2n top<=w2n ev ->exists base,Yj t ev 8=panSem.Word base /\Yj t ev 16=panSem.Word(sp+n2w 1)%w /\Yj t ev 232=panSem.Word(n2w(Yyn cap)) /\scratchStart<=w2n base /\w2n base+32*Yyn cap<=w2n top /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YahE _ _ _ s t sp _(YeC s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YahE _ _ _ x u cap _(YeC x ev 232 cap Ev(D 232 ltac:(cbn;auto))Cap)B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:Ya y(strlit "sp")sp /\Ya y(strlit "cap")cap)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq YayF Ybng,y)=(Some(panSem.Return ret),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YayF,y))as[[out|]mid]eqn:Test.
{ injection Body as -> ->;pose proof(YbZ4 y v sp cap _(proj1 K) (proj2 K)At(proj2 Range)Test)as R.
exfalso;exact(Yih Yari eq_refl y v _ R). }
rename Body into After.
destruct(YiX5 y mid ev sp cap fp top M Fr Ev(proj1 K)(proj2 K)Hi Lo Floor Ordered At Range(YbZ4 y mid sp cap _(proj1 K)(proj2 K)At(proj2 Range)Test))as(Keep & Em & Loc & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
assert(Sm:Ya mid(strlit "sp")sp)by(unfold Ya;rewrite Loc;apply K).
pose proof(Ycgt mid v sp _ Sm ltac:(lia)After)as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(YP _ _ _ _ Test(M:mapped y))as Mm.
assert(Read:eval mid(Ya7(strlit "ev")8)=Some(ValWord ns))by(apply(YeC mid ev 8 ns Em);[apply(Yca mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a BoundA Away;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(Ye10 mid v ev ns sp ret Em Read Sm ltac:(unfold Yyn in Span;pose proof(w2n_lt top);lia)Wid Tail a)as W.
rewrite W;[exact(Keep a BoundA Away)|right;unfold Yyn in Span;lia|apply Away;cbn;auto].
- intro Top;assert(Sz:w2n(n2w(Yyn cap):word 64)=Yyn cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yyn;change(dimword 64)with 18446744073709551616;lia]).
destruct(YcwO mid v ev ns sp(n2w(Yyn cap))ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia)ltac:(rewrite Sz;unfold Yyn;lia)Wid Tail)as(Gl & Ptr & CapV & Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold Yj in *;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
End QoK.

Module QQX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Lemma YeUs {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,i=168 \/i=176 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=168 \/i=176 ->YaTn ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply Ydg in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
{ intros k In;exact(globals_check_sound k _(Yvk k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run). }
all: destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Ypy;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(Yczw s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QQX.

Module Qeg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Definition Yg2 {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:=
Ya0 s ev rec /\YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma Yix {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yl t=Yl s ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Frame(Stack & G).
assert(E:Yx t=Yx s)by(change(Yx(Yl t)=Yx(Yl s));now rewrite Frame).
split;[exact(YhF s t ev rec E Stack)|apply(Yoe s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E);[exact(f_equal(@memaddrs _ _)Frame)|exact(f_equal(@be _ _)Frame)|exact G]].
Qed.
Lemma Yads {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros E D B(Stack & G);split;[exact(YhF s t ev rec E Stack)|exact(Yoe s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G)].
Qed.
Lemma YrN {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(stmt,s)=(r,t) ->YaU r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _)Live Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(Ye8T x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdMB(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Yoe x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUs(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Yoe x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
End Qeg.

Module Qamn.
Import QVs.
Import QCy.
Import QaA.
Import QdE QaQ QbJ.
Import QA0 Qb4.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QakO Qck QeC Qdh Qdm Qb2.
Import Qft Qfc Qre QmN.

Import QW8 QMt Qjn Qa6 QKy Q9N.
Import Qkj.
Import QaQ.
Import QagH QjD QaoW QY3 Qcl QjN Q9k QeG Q2l QaI.
Import Qbq QfF Qap Qm3 Qel Qb1 QbF Qdu Qbo Qah QaE.
Import Qa1O QaG QgW Qcj.
Import QdN QdO.
Lemma Yduh {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ybd s ->YD s ev ->YG ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->
evaluate(Ymd,s)=(Some(panSem.Return rv),t) ->YcZ t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 M);apply(Yca s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Yen ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(YaPj s t ev rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k helpers _(Ymd,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold Yj;apply Keep;split.
+ intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qamn.

Module Q5c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Theorem YaO7 {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first a b:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->Yg2 z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(Yz,s)=(None,t) ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Yix z(set_locals(locals s)z)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Yix z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(Yix u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(Yduh entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem Ye91 {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first a b:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yz,s)=(None,t) ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(YaO7 s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold YvU in Check;destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(YkK _ _ _ Path(YaY s op)eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(YrN leaf(YaY s op)z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr(Yix s(YaY s op)ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Q5c.

Module Qb8N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Lemma Ygjc {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first account storage:
YG ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr Low High A Width((V & C & B & Stack) & G)E.
destruct(YKr a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl & Keep).
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold Yj in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
- intros off O;unfold Yj;apply Keep;right;rewrite Yq by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qb8N.

Module QcDB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd QcZ Qbq.
Import Qb8N Qeg.
Lemma Yhac {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya7(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeC s ev k v Ev);[apply(Yca s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(Ya7(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(Ya7(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya7(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(Ya0F(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yav;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yav;try discriminate;exact I).
rewrite(YblG s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=YaeD base sp i);set(pb:=YaeD base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(Ya0F(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yav;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yav;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yav;[discriminate|exact Sh]).
rewrite(YblG s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(YaYu _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(YaYu _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcM _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(YcM _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbRg base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(YbRg base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(Ygjc s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (Yix s s6 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)WriteA)as Lu.
destruct(Ybi _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ygjc u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(Yix z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QcDB.

Module QbyS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower(Var Local(strlit "item")) (Ya7(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:Yh guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import Qeg QcDB.
Lemma YheL {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(swap_call,s)=(r,t) ->YaU r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(Yix u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(Yhac en u ev rec(n2w 0)item sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YjRf {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "item")item ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(YrN _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(YrN _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YP _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yhv _ _ _ _ Charge);exact Item).
assert(H:eval x(Ya7(strlit "ev")16)=Some(ValWord sp))by(apply(YeC x ev _ _ V);[apply(Yca x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ya7(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Yix x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(YheL x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Flow).
* pose proof(YheL x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(YrN swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl(YP _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End QbyS.

Module QcVq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Theorem Yi74 {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(YOc,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V & C & B & Stack) & G & (floor & Rows) & Links).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YHi s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+ unfold Yo;now rewrite Gl.
+ lia.
+ now rewrite(proj2 Mu),(proj2 M).
+ congruence.
+ intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YbFP s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru & L);split;[exists hp;exact Ru|exact L]. }
pose proof(YrN YPi u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(Yads z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QcVq.

Module QcqU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YaBG n)].
Import Qeg QcVq QE6.
Lemma Yi7Q {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->YG ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(YrN(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(YrN(push_charge nbytes)s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
exact(Yi74 u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage(YP _ _ _ _ E M)Fr A Size Lu Run Good).
Qed.
Theorem Yi7W {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(Yi7Q en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A Size(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(Yads u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End QcqU.

Module Qr9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.


Definition Y9n b:= ((144<=?b) && (b<=?159)) || YaJl b.
End Qr9.

Module Qauj.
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
Definition Ye4y(G:YbtS)(e:exp 64):bool:=match e with
|RField 0(Var Local k)=>match FLOOKUP G k with Some(Comb(One::_))=>true|_=>false end
|_=>YcEw G e end.
Lemma Yk0f {F} G e(s:state 64 F)v:YaO5 G s ->Ye4y G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold Ye4y;destruct e;try solve[intros;eapply Ycdc;eassumption].
destruct n;[|intros;eapply Ycdc;eassumption].
destruct e;try solve[intros;eapply Ycdc;eassumption].
destruct v0;[|intros;eapply Ycdc;eassumption].
destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh as[|xs|];try discriminate;destruct xs as[|a xs];try discriminate;destruct a;try discriminate.
intros _ E;specialize(Env _ _ K);unfold YH3 in Env;destruct(FLOOKUP(locals s)m)as[val|]eqn:Read;[|discriminate];injection Env as S.
destruct val as[w|vs|nm fs];try discriminate;destruct vs as[|w vs];try discriminate.
cbn[shape_of list.MAP]in S;injection S as Sw _.
cbn[eval]in E;rewrite Read in E;replace(0<?list.LENGTH(w::vs))with true in E by(symmetry;apply N.ltb_lt;unfold list.LENGTH;cbn;lia);change(Some w=Some v)in E;injection E as ->;exact(Ye4 _ Sw).
Qed.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(YaE mark allow)(functions guestAst)=true.
Fixpoint projection_store_scope(known:YbtS)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && projection_store_scope known a && projection_store_scope known b
|If _ a b=>projection_store_scope known a && projection_store_scope known b
|Dec k sh _ b=>projection_store_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && projection_store_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || Ye4y known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate Yi.
Theorem YbyH {F} p:forall known,projection_store_scope known p=true ->forall(s t:state 64 F)a e,
code s=Yi ->YaO5 known s ->reached p s(Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(YaT mark allow closed _ _ _ _ C Q At);congruence];
destruct(Ya5 _ _ _ _ At)as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn[projection_store_scope]in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply Ye5;eassumption|apply(YbJh _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(Yk0f _ _ _ _ Keys Q E).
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
End Qauj.

Module QauR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Lemma YjtS {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first account storage:
YG ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr A Width((V & C & B & Stack) & G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YKr a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold Yj in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(Yx2 s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
- intros off O;unfold Yj;apply Keep;right;rewrite !Off by lia;lia.
Qed.
End QauR.

Module QV7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL.
Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaves:forall q,leaf q=true ->YdX root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YaHn p:YeM leaf allow p=true ->YdX root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdX root start Lift p).
{ refine(YxF root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q Pass x r t At Px E Flow)(conj D(conj B eq_refl))).
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QV7.

Module Qauk.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(a b:table_instance).
Let P:=fun x:state 64 F=>Yg2 x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma YjtW:
mapped start ->YG ev ->
forall site f args,YcE f=true ->YJ site f args ->YcC root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(Ye8T x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdMB(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr(Yoe x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUs(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width(Yoe x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx)Body Good).
Qed.
Lemma YfCj(leaf:prog 64->bool)fuel:
mapped start ->YG ev ->
(forall p,leaf p=true ->YdX root start P p) ->
forall p,YeM(fun q=>leaf q ||Yd9(effect_function YcE fuel)q)
(YDL(effect_function YcE fuel))p=true ->YdX root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>Yads x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(YaHn root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(YrN q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+ exact(Yoq root start P T YcE(YjtW M Fr)M fuel site f args Write Here).
Qed.
End Regions.
End Qauk.

Module Q2A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) && bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydv(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaE jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:YeM(fun q=>jump_dest_write q ||Yd9(effect_function YcE 2)q)(YDL(effect_function YcE 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(Yfl(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with |-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with |-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W & D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _ |- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Theorem YgeD {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YG ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(jump_body conditional,s)=(r,t) ->YaU r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow.
refine(YfCj _ s ev rec bs pl rows n bo arr tx log builder msg fence first a b jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(YjtS x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first a b Fr(Ydy x _ ev 0 Ev)_ Live E).
exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Q2A.

Module QuB.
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
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcB2 QcpO QcpC Qbe.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Definition Yafn:prog 64:=match Yh guestFn_op_calldataload with DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>panLang.Skip end.
Definition Ya2K:prog 64:=match Yafn with DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition Yacl:prog 64:=match Ya2K with Seq _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Lemma YdlG {F} (s t:state 64 F)hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Yafn,s)=(Some(panSem.Return ret),t) ->
exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\
w2n hp+32<=w2n Yy /\evaluate(Ya2K,x)=(Some(panSem.Return ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YM5).
pose proof(Ybg9 s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(Yar1 _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu & Cu & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdK entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YP _ _ _ _ Alloc(YP _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YdlI {F} (s t:state 64 F)dst mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<dimword 64 ->evaluate(Ya2K,s)=(Some(panSem.Return ret),t) ->
exists(x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\YdA s x(w2n dst)32 /\
evaluate(Yacl,x)=(Some(panSem.Return ret),z) /\Yx t=Yx z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in Ya2K with Seq ?p ?q=>destruct(Ydl p q s t ret(fun a b w R=>YlT p eq_refl a b w R)Run)as(u & Read & Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(Ycg1 s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu & Gu & W)end.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbP 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(Ydl p q entry z ret(fun a b w R=>YlT p eq_refl a b w R)Rest)as(x & Release & Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(Yabp entry x mark Ce Me Release)as(_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YP _ _ _ _ Release(YP _ _ _ _ Decode(YP _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma YdlF {F} (s t:state 64 F)hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Yafn,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\
w2n hp+32<=w2n Yy /\evaluate(Ya2K,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap E;destruct(YbwA _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YM5).
pose proof(Ybg9 s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(Yar1 _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu & Cu & ->).
destruct(YbwA _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdK entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid)by(exact(YP _ _ _ _ Alloc(YP _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.

Lemma YdlH {F} (s t:state 64 F)dst mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<dimword 64 ->evaluate(Ya2K,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\YdA s x(w2n dst)32 /\
evaluate(Yacl,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in Ya2K with Seq ?p ?q=>destruct(YcwM(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u & Read & Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(Ycg1 s u a b c d e(n2w 32)dst(proj1 M)eq_refl D ltac:(vm_compute;reflexivity)Room Read)as(Lu & Gu & W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbwA _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbP 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YcwM(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x & Release & Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(Yabp entry x mark Ce Me Release)as(_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(YP _ _ _ _ Release(YP _ _ _ _ Decode(YP _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End QuB.

Module Qaf2.
Import Base Classical.
Import panLang.
Import Qd1.
Section Nodes.
Variable leaf:prog 64->bool.
Variable callee:funname->bool.
Lemma YbD2 p:leaf p=true ->YeM leaf callee p=true.
Proof. intros H;destruct p;cbn[YeM];now rewrite H. Qed.
Lemma YdmC k sh f args q:callee f=true ->YeM leaf callee q=true ->YeM leaf callee(DecCall k sh f args q)=true.
Proof. intros F Q;cbn[YeM];destruct(leaf _);[reflexivity|now rewrite F,Q]. Qed.
Lemma YfCz p q:YeM leaf callee p=true ->YeM leaf callee q=true ->YeM leaf callee(Seq p q)=true.
Proof. intros P Q;cbn[YeM];destruct(leaf _);[reflexivity|now rewrite P,Q]. Qed.
Lemma YfB4 k sh e q:YeM leaf callee q=true ->YeM leaf callee(Dec k sh e q)=true.
Proof. intros Q;cbn[YeM];now destruct(leaf _). Qed.
End Nodes.
End Qaf2.

Module QahS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Import QuB.
Example calldata_end_checked:Yd9(effect_function YcE 2)Yacl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhT7 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YG ev ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Yafn,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Live Run Good;pose proof Live as((V & C & B & Stack) & G & (floor & Rows) & Links).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\
w2n hp+32<=w2n Yy /\evaluate(Ya2K,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlG s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlF s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)32 /\evaluate(Yacl,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlI x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlH x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yg2 u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(YHi s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+ unfold Yo;now rewrite Gl.
+ lia.
+ now rewrite(proj2 Mu),(proj2 M).
+ congruence.
+ intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(YbFP s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M))ltac:(congruence)ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem)ltac:(intros;apply Upper;lia))as(Ru & L);split;[exists hp;exact Ru|exact L]. }
pose proof(YrN Yacl u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(Yads z t ev rec bs pl rows n bo arr tx log builder msg fence first a b(eq_trans End Last));[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End QahS.

Module QbNs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Import QuB.
Import QaY Qaf2 Qauk QahS QOh Qd1 Ql4.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=Yafn)then true else false.
Local Definition data_leaf p:=chosen_calldata p ||Yd9(effect_function YcE 2)p.
Local Definition data_call:=YDL(effect_function YcE 2).
Lemma calldata_load_checked:YeM data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdmC;[vm_compute;reflexivity|apply YfCz].
- apply YbD2;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YfB4,YdmC;[vm_compute;reflexivity|].
change(YeM data_leaf data_call Yafn=true);apply YbD2;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(Yafn,s)<>(None,t).
Proof.
intro E;unfold Yafn in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YaFG _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(YaFG _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(Ya3 _ _ _ _ E2)as(mid & _ & E3).
destruct(YaFG _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yctb p eq_refl u z3 E4)end.
Qed.
Theorem YhT1 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->YG ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaU r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in *.
refine(YfCj prog s ev rec bs pl rows n bo arr tx log builder msg fence first a b chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YhT7 x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first a b(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good || contradiction.
Qed.
End QbNs.

Module Qb8O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Lemma YcZm {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
(exists cost,YfR op dispatcher=Some(cost,Some(YkV f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->
Yg2 z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros(cost & Route)Look Op M Live Body Run Flow.
destruct(YkK _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold YkV in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Yix u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Yix u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qb8O.

Module QGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.
Import Qeg Q5c QbyS QcqU Qr9.
Theorem YlrO {F} b(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(Ycck b Range)as L.
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(YayQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YayQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Yccm b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YcC5 b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(YjRf en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Body G)as Lu.
apply(Yads u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem Yjth {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first account storage:
Y9n b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yz,s)=(None,t) ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold Y9n,YaJl in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A & B);apply N.leb_le in A,B.
apply(YaO7 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(YlrO b(YaY s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(Yix s(YaY s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(Ye91 s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
apply(YaO7 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(Yi7W b(YaY s(n2w b))z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage(conj A B)eq_refl M Fr(Yix s(YaY s(n2w b))ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live)Run Good).
Qed.
End QGs.

Module QboX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Q2A QbNs Qb8O QGs Qr9.
Definition Yb2T b:=((b=?53) ||(b=?86) ||(b=?87))%bool.
Definition Ybt8 b:=Yb2T b ||Y9n b.
Theorem YjvW {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first a st:
Ybt8 b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a st ->
evaluate(Yz,s)=(None,t) ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first a st.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(Yjth s t ev rec b bs pl rows n bo arr tx log builder msg fence first a st Old Fetch M Fr Low Gap Live Call)].
apply(YaO7 s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in *.
pose proof(Yix s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
unfold Yb2T in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(YcZm en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YhT1 entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yix en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(YcZm en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YgeD false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yix en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(YcZm en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YgeD true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr(Yix en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End QboX.

Module QGO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.
Import Qeg Q5c QbyS QcqU Qr9.
Import QQl QboX.
Definition Ygi2 {F}(s:state 64 F)(op:word 8):=
Ybt8(w2n op)=true \/(Yc1Z(w2w op)=true /\eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem YgiQ {F}(s t:state 64 F)ev rec(op:word 8)bs pl rows n bo arr tx log builder msg fence first account storage:
Ygi2 s op ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(Yz,s)=(None,t) ->Yg2 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros[Static|(Pop & Empty)]Fetch M Fr Low Gap Live Call;[exact(YjvW s t ev rec(w2n op)bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)|].
apply(YaO7 s t ev rec(w2w op)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(w2w op))in *.
pose proof(proj2(Yeqx en z(w2w op)r Pop eq_refl(proj1 M)Empty Run))as Eq.
exact(Yix s z ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq Live).
Qed.
End QGO.

Module QagI.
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

Import QcW.
Import Qow Qce.
Import QB2 Qjq Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz.
Lemma YcNz {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof.
intros At E;destruct(Ya3y _ _ _ _ _ _ _ E)as(x & u & X & B & End).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite X in E;destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem YlU5 {F} (s t:state 64 F)child rec parent previous kind msg ret :
code s=Yi ->FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s) (strlit "ev")=Some(ValWord child) ->
Yiq s rec parent previous kind msg -> (forall en:state 64 F,reached finish_body s Yco en ->memory en=memory s ->Ya en(strlit "rec")rec ->Ya en(strlit "kind")kind ->
YeI Yco en(rec+n2w 8)%w) ->
evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child(Parent & Prev & Kind & Msg)ParentSlot E.
pose proof(reached_root finish_body s)as Path.
destruct(YcNz _ _ _ _ _ _ _ _ _ Path E)as(r & z & R & Step & Body & M0);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "cur_cont")=Some r)in R;rewrite Rec in R;injection R as <-.
destruct(YcNz _ _ _ _ _ _ _ _ _ Path Body)as(c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change(FLOOKUP(globals s) (strlit "ev")=Some c)in C;rewrite Child in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YcNz _ _ _ _ _ _ _ _ _ site E)as(val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert(H:Ya st(strlit "rec")rec)by
(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(YDy st rec i _ val H cell V)as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct(YcNz _ _ _ _ _ _ _ _ _ Path Body')as(refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert(Refund:forall flag,Yj s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply(YDy st rec 64 flag refund);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund]end. }
clear Body';rename RefundBody into Body'.
do 5(let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct(YcNz _ _ _ _ _ _ _ _ _ Path Body')as(val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set(entry:=st)in Body' end.
assert(Words:Ya entry(strlit "rec")rec /\ Ya entry(strlit "child")child /\
Ya entry(strlit "kind")kind /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "parent")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as(Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with Yco in Body';
destruct(Ydl Yco rest entry _ _(Ybhx _ creation_prefix_returns)Body')as(mid & Pre & After)end.
clear Body';rename After into Body'.
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylc(strlit "rec")Yco eq_refl _ _ _ Pre I);exact Re).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact P).
assert(Mid:Yj mid rec 8=panSem.Word previous).
{ unfold Yj;rewrite(YgH Yco entry(rec+n2w 8)%w Code(ParentSlot entry(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ _))eq_refl Re K) (Yco,entry) (reached_root _ _)eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre)as Cm;change(code mid=code s)in Cm.
apply(YbkU _ _ _ mid _ _ _ Pm)in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid)in *.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Body';cbn[evaluate_body]in Body'.

lazymatch type of Body' with context[eval ?a ?e]=>destruct(eval a e)as[v|]eqn:Read in Body' end;[|discriminate Body'].
pose proof(YDy pstate rec 8 previous v Rm Mid Read)as ->.
destruct(is_valid_value _ _ _ _)in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(YaNS st last _(eq_trans Cm Code)Body')as(Gev & Gcur);
assert(G:globals t=globals last)by congruence;rewrite G,Gev,Gcur end.
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QagI.

Module Qoq.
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

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep QM0 QIh Qok QiT Qoc Qdi QiV Qek Qh8 QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Definition YegO {F} root(start z t:state 64 F)exn:=exists h last,
reached root start Ywz h /\Yl h=Yl z /\FLOOKUP(locals h)(strlit "err2")=Some exn /\
evaluate(Ywz,h)=(None,last) /\Yl t=Yl last.
Lemma YjOQ {F} root(start s t:state 64 F):code s=Yi ->reached root start YGZ s ->evaluate(YGZ,s)=(None,t) ->
exists en,reached root start finish_body en /\Yl en=Yl s /\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\Yl t=Yl z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\YegO root start z t exn)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn[YGZ evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|discriminate E].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(Yai _ _ _ _ _ _ _ _ _ C finish_decl L)as ->.
assert(Enter:QJ.entry_call s(strlit "finish_child")[]finish_body ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in *;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[reflexivity|]].
destruct(evaluate(finish_body,en))as[[res|]u]eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;[discriminate E|injection E as <-];left;exists v,u;auto.
- destruct(bool_decide _)eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr"))as[sh|]eqn:Sh in E;[|discriminate E].
destruct(_ && _)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u))in *;exists h,t.
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Lemma YbcC {F} (s t:state 64 F):code s=Yi ->eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(Qep.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C Clean Run;destruct(YbI _ _ _ _ _ Run I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YaQ YI(Yh guestFn_frame_epilogue)st)as(j & W);
exact(proj1(Yeh0 st z rv j Clean Body W))end.
Qed.
End Qoq.

Module QaCC.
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
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Definition YbYy:=match YjZ with Seq _ q=>q|_=>panLang.Skip end.
Definition Yw7:=match YbYy with Seq _ q=>q|_=>panLang.Skip end.
Definition journal_call:prog 64:=Call(Some(None,None))(strlit "state_restore")[Var Local(strlit "prep_snapshot")].
Example cleanup_order:YjZ=Seq Ybo8 YbYy /\YbYy=Seq journal_call Yw7.
Proof. split;reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yaea {F}(s t:state 64 F)ret:
evaluate(YjZ,s)=(Some(panSem.Return ret),t) ->
reached YjZ s YbYy s /\evaluate(YbYy,s)=(Some(panSem.Return ret),t).
Proof.
intros Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ybo8,s))as[[r|]mid]eqn:Gate.
{ injection Run as -> ->;exfalso;exact(@YK8 F(fun _=>false)(fun _=>False)
ltac:(intros e Bad;discriminate Bad)Ybo8 eq_refl s t ret Gate). }
assert(Mid:mid=s).
{ pose proof Gate as G;change(evaluate(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))YcLi panLang.Skip,s)=(None,mid))in G.
rewrite evaluate_eqn in G;cbn[evaluate_body]in G;destruct(eval s _)as[[[w]| |]|]in G;try discriminate G.
destruct(negb _)in G;[|rewrite(evaluate_eqn panLang.Skip)in G;now injection G].
match type of G with evaluate(?p,?u)=_=>let body:=eval hnf in p in change(evaluate(body,u)=(None,mid))in G end.
do 4(lazymatch type of G with evaluate(Seq ?first ?tail,?st)=_=>rewrite(evaluate_eqn(Seq first tail)st)in G;cbn[evaluate_body]in G;rewrite fix_clock_evaluate in G;
destruct(evaluate(first,st))as[[?|]?]in G;[discriminate G|]end).
rewrite(evaluate_eqn(Raise _ _))in G;cbn[evaluate_body]in G.
destruct(FLOOKUP _ _)in G;try discriminate G;destruct(eval _ _)in G;try discriminate G;destruct(_ && _)%bool in G;discriminate G. }
subst mid;split;[rewrite(proj1 cleanup_order);eapply reached_child;[apply reached_root|apply seq_right_run;exact Gate]|exact Run].
Qed.
End QaCC.

Module QaJH.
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
Import QG QT QN QJ Qaf QbB QaK5 Qaz0 QaCC QdH QaQ QQ QaN Qai QbG Qam QbD QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Yahu {F}(h t:state 64 F)ret:
evaluate(YjZ,h)=(Some(panSem.Return ret),t) ->exists err,Ya h(strlit "perr")err.
Proof.
intro Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn Ybo8)in Run.
change Ybo8 with(If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))YcLi panLang.Skip)in Run.
cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals h)(strlit "perr"))as[[[w]| |]|]eqn:P;[exists w;exact P|..].
all:discriminate Run.
Qed.
Theorem Ycop {F}(start h:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
exists msg bank,Ya h(strlit "msg")msg /\w2n msg+176<=scratchStart /\Ya h(strlit "prep_reservoir")bank.
Proof.
intros M Base Prior Saved At Time;pose proof(proj1 M)as C.
destruct checked_child_restore_parents as(_ & _ & _ & H0 & H1 & H2 & H3 & H4 & _).
destruct(Yks _ _ _ _ _ H0 C At eq_refl)as(u & P0 & E0).
destruct(Yks _ _ _ _ _ H1 C P0 eq_refl)as(v & P1 & E1).
destruct(Yks _ _ _ _ _ H2 C P1 eq_refl)as(z & P2 & E2).
destruct(Yks _ _ _ _ _ H3 C P2 eq_refl)as(y & P3 & E3).
destruct(Yks _ _ _ _ _ H4 C P3 eq_refl)as(x & P4 & E4).
pose proof(YA8 _ _ _ _ E0);pose proof(YA8 _ _ _ _ E1);pose proof(YA8 _ _ _ _ E2);
pose proof(YA8 _ _ _ _ E3);pose proof(YA8 _ _ _ _ E4).
destruct(Ybiz start x lower M Base Prior Saved P4 ltac:(lia))as(msg & Msg & Ext).
assert(My:Ya y(strlit "msg")msg)by(inversion E4;subst;exact Msg).
assert(Mz:Ya z(strlit "msg")msg).
{ unfold Yaer in E3;inversion E3;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _ |- _=>destruct K as(vs & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P3)Fn L)as Bad;discriminate Bad end.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact My. }
assert(V:Ya v(strlit "msg")msg /\exists bank,Ya v(strlit "prep_reservoir")bank).
{ unfold YaZg in E2;inversion E2;subst.
match goal with H:One=shape_of ?w |- _=>destruct(Ye4 w(eq_sym H))as[b ->]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Mz|eexists;reflexivity]. }
destruct V as(Mv & bank & Bank).
assert(U:Ya u(strlit "msg")msg /\Ya u(strlit "prep_reservoir")bank).
{ unfold Ybeq in E1;inversion E1;subst;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
unfold YI7 in E0;inversion E0;subst.
- match goal with K:QJ.entry_call _ _ _ _ _ _ |- _=>destruct K as(vs & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaX,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ P0)Fn L)as Bad;discriminate Bad end.
- exists msg,bank;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct U;auto.
Qed.
End QaJH.

Module QaGt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qit QdE QaE QaCC Qam Qak QaJ QaF QaL QaB Qav Qre QJ Qaf Qfo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:
YG child ->Ylw s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->Ylw t child.
Proof.
intros Fr(sp & fp & X & Y & Bound & Al & Safe)A V Sep Run.
destruct(YbE _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold Yj in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Definition Ybxm:prog 64:=Call(Some(None,None))(strlit "refill_frame_state_gas")[].
Definition Ybsf:prog 64:=Call(Some(None,None))(strlit "frame_halt")[Var Local(strlit "perr")].
Lemma YkBi {F}(s t:state 64 F)child:
mapped s ->YG child ->YD s child ->Ylw s child ->
evaluate(Ybxm,s)=(None,t) ->locals t=locals s /\YD t child /\Ylw t child.
Proof.
intros M Fr Ev Pack Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
split;[reflexivity|exact(YkBj(set_locals ls(dec_clock s))mid child v M Fr Ev Pack Body)].
Qed.
Lemma YiZw {F}(s t:state 64 F)child err:
mapped s ->YG child ->YD s child ->Ya s(strlit "perr")err ->Ylw s child ->
evaluate(Ybsf,s)=(None,t) ->Ylw t child.
Proof.
intros M Fr Ev Err Pack Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?en)=_=>eapply(YiZx en mid child err v)end;[exact M|exact Fr|exact Ev|reflexivity|exact Pack|exact Body].
Qed.
Definition YaoQ:=match Yw7 with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem YfDU {F}(s t:state 64 F)child msg bank err ret:
mapped s ->YG child ->YD s child ->Ylw s child ->
Ya s(strlit "msg")msg ->w2n msg+56<=w2n child ->
Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
evaluate(Yw7,s)=(Some(panSem.Return ret),t) ->Ylw t child.
Proof.
intros M Fr Ev Pack Msg Gap Bank Err Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfl(strlit "ev")200)(Const(n2w 0)))(Seq Ybxm(Seq Ybsf YaoQ))),s)=
(Some(panSem.Return ret),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t ret eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t ret eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t ret eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaB a b st t ret eq_refl End)as(last & Halt & Restore)end.
pose proof Fr as(_ & Fit & _);change(w2n child+280<=2965299200)in Fit.
assert(Pu:Ylw u child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pack|exact(Ybc s _ msg(n2w 48)Msg)|exact(Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))| |exact First].
intros a[->| ->]Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Ybi _ _ _ _ First)as(Lu & Gu),(Ybi _ _ _ _ Second)as(Ly & Gy).
assert(Eu:YD u child)by(unfold YD;rewrite Gu;exact Ev).
assert(Py:Ylw y child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pu|exact(Ydy u _ child 200 Eu)|exact(eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))| |exact Second].
intros a H;exact(Yd8w child(n2w 0)(n2w 0)a 200 Fr H ltac:(lia)). }
pose proof(YP _ _ _ _ First M)as Mu;pose proof(YP _ _ _ _ Second Mu)as My.
assert(Ey:YD y child)by(unfold YD;rewrite Gy;exact Eu).
destruct(YkBi y z child My Fr Ey Py Refill)as(Lz & Ez & Pz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YiZw z last child err(YP _ _ _ _ Refill My)Fr Ez Er Pz Halt)as Final.
assert(Keep:forall a,memory t a=memory last a).
{ intros a.
exact(YaGb YaoQ last a(proj1(YP _ _ _ _ Halt(YP _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YaoQ eq_refl _ _ _(reached_root _ _)Restore Logic.I). }
destruct Final as(sp & fp & X & Y & Bound & Al & Safe);exists sp,fp;unfold Yj in *;rewrite !Keep;auto.
Qed.
End QaGt.

Module Qak6.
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
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import QG Qi3 QaCC QAE Qj8 QaC Qdu Qbt QhJ Qaq5 QhL QaJH QaGt Qaj Qai QbG Qab QA5 Qaw Qjm QQ.
Import lemmas.
Local Opaque evaluate Yi.
Lemma YaSp {F}(s t:state 64 F)ret:
FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)(strlit "journal_n") ->
evaluate(YbOo,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YEQ(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YEQ in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in *.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(Yaj1 s w G n)as(snap & size & L & Q & Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite <-Sync,L in Q;injection Q as <-;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma Ycdd {F}(s t:state 64 F):
code s=Yi ->Yzg s ->evaluate(journal_call,s)=(None,t) ->
Yl t=Yl s /\locals t=locals s.
Proof.
intros C Sync Call;destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "prep_snapshot"))as[val|]eqn:V in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(YbOo,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YaSp en z rv);[change(Some val=FLOOKUP(globals s)(strlit "journal_n"));unfold Yzg in Sync;rewrite <-Sync;exact(eq_sym V)|exact Body])end.
subst z;split;reflexivity.
Qed.
Theorem YjDx {F}(start h t:state 64 F)lower child:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->opened_child_layout h child ->Ylw h child ->
Yzg h ->evaluate(YjZ,h)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ylw t child.
Proof.
intros M Base Prior Saved At Layout Packet Sync Run Time;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ycop start h lower M Base Prior Saved At ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(msg & bank & Msg & Ext & Bank).
destruct(Yahu h t _ Run)as(err & Err).
destruct(Yaea h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaB journal_call Yw7 h t _ eq_refl End)as(u & Call & Rest).
destruct(Ycdd h u C Sync Call)as(Frame & Local).
assert(U:reached YjZ h Yw7 u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Call]).
apply(YfDU u t child msg bank err(ValWord child) (path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At U))(proj1 Layout)).
- change(YD(Yl u)child);rewrite Frame;exact(proj1(proj2 Layout)).
- change(Ylw(Yl u)child);rewrite Frame;exact Packet.
- unfold Ya;rewrite Local;exact Msg.
- destruct Layout as((Floor & _) & _);lia.
- unfold Ya;rewrite Local;exact Bank.
- unfold Ya;rewrite Local;exact Err.
- exact Rest.
Qed.
End Qak6.

Module Qup.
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
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import QG Qi3 QaCC QAE Qj8 QaC Qdu Qbt QhJ Qaq5 QhL QaJH QaGt Qaj Qai QbG Qab QA5 Qaw Qjm QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qak6 Qoq Qep Qat QaX Qak.
Lemma YjDE {F}(s t:state 64 F)arg w:
code s=Yi ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yl t=Yl s.
Proof.
intros C A Size Call;destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(YbOo,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(YaSp en z rv);[exact(eq_sym Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma Ya6g {F}(s t:state 64 F)w:
code s=Yi ->eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
evaluate(Qep.epilogue_call,s)=(None,t) ->Yl t=Yl s.
Proof.
intros C A Size Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydl _ _ _ _ _(fun x y v H=>Yih p eq_refl x y _ H)Body)as(mid & Choose & End)end.
assert(Same:Yl mid=Yl en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YjDE en mid(Ya7(strlit "cur_cont")24)w C A Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Same.
Qed.
End Qup.

Module Qv8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Definition Yjvg {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
exists ev rec,YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\stack_tables_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
End Qv8.

Module Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.


Definition Yazf {F}(a:state 64 F):=
eval a Yky=Some(ValWord(n2w 1)) /\
(eval a(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) \/ exists w,eval a(Ya7(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord w)).
End Qqe.

Module Qkl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Definition Yjt {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:=
exists account storage,YcZ s bs pl rows n bo arr tx log builder msg fence first root account storage.


Lemma YMF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:
Yl t=Yl s ->Yjt s bs pl rows n bo arr tx log builder msg fence first root ->
Yjt t bs pl rows n bo arr tx log builder msg fence first root.
Proof.
intros E(a & b & G);exists a,b;apply(Yoe s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[change(Yx(Yl t)=Yx(Yl s));now rewrite E|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)|exact G].
Qed.
End Qkl.

Module QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Inductive driver_prefix {F}(s:state 64 F):state 64 F ->Prop:=
| prefix_entry:driver_prefix s(YcY s)
| prefix_next x y:driver_prefix s x -> Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->driver_prefix s y.
End QbE.

Module QsD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Definition YcXD mark:=YeS(Yi6 mark)QG.entry_call.
Lemma YbcP {F} mark(start s t:state 64 F)p q:
forallb(YqF mark(@Yl2 funname))(functions guestAst)=true ->
code start=Yi ->reached QG.entry_call start p s ->child_run p s q t ->mark q=true ->List.In p(YcXD mark).
Proof.
intros Closed C At Edge On;apply(Yc9 _ _ _ _ _ C At).
pose proof(YN _ _ C _ _ At)as Cs;destruct Edge;cbn[Yi6];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(Yakc _ _ Closed _ _ _ _ _ _ Cs H On).
- discriminate(Yakc _ _ Closed _ _ _ _ _ _ Cs H On).
Qed.
Definition Yb3a(p:prog 64):=match p with While(Cmp asm.NotEqual(Var Local k)(Const _))(Dec d _ _ _)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")|_=>false end.
Definition driver_sequence:=match driver with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YcaF(p:prog 64):=match p with Seq a _=>Yb3a a|_=>false end.
Example loop_parents:YcXD Yb3a=[driver_sequence;Ycc].
Proof. vm_compute;reflexivity. Qed.
Example sequence_parents:YcXD YcaF=[driver].
Proof. vm_compute;reflexivity. Qed.
Example internal_driver_sites:
forallb(YqF Yb3a(@Yl2 funname))(functions guestAst)=true /\forallb(YqF YcaF(@Yl2 funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Lemma YeK9 {F} head(s t:state 64 F):driver_prefix head s ->child_run Ycc s Ycc t ->driver_prefix head t.
Proof.
intros Prefix Edge;inversion Edge;subst.
assert(On:Yal Yap s=true).
{ unfold Yal;rewrite H1;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:K;[apply N.eqb_eq in K;contradiction|reflexivity]. }
destruct H6 as[->| ->];[exact(prefix_next head s t Prefix On H4)|pose proof(YamX _ _ _ H4)as Bad;contradiction].
Qed.
Theorem YU2 {F}(start x:state 64 F):
code start=Yi ->reached QG.entry_call start Ycc x ->
exists head,reached QG.entry_call start driver head /\driver_prefix head x.
Proof.
intros C At;assert(All:forall p s,reached QG.entry_call start p s ->
(p=driver_sequence ->exists head,reached QG.entry_call start driver head /\s=YcY head) /\
(p=Ycc ->exists head,reached QG.entry_call start driver head /\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(YbcP YcaF start s t p driver_sequence(proj2 internal_driver_sites)C Here Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;change(Some(ValWord(n2w 1))=Some val)in H5;injection H5 as <-;reflexivity.
- pose proof(YbcP Yb3a start s t p Ycc(proj1 internal_driver_sites)C Here Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+ destruct(seq_child_cases _ _ _ _ _ Edge)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head & H & ->);exists head;split;[exact H|constructor].
+ destruct(proj2 IH eq_refl)as(head & H & Seen);exists head;split;[exact H|exact(YeK9 head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.
End QsD.

Module QOI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QmU QcN Qa8.
Import Qac Qdy QgW QsA QyG.
Definition Yb9A:=strlit "rollback_child_access".
Definition YbOL:prog 64:=Call(Some(None,None))Yb9A[Var Local(strlit "child")].
Definition YgX0(p:prog 64):= match p with
|Seq(Call _ f _) (Seq(Call _ g _)(panLang.Return _))=> bool_decide(f=strlit "htab_truncate") &&bool_decide(g=strlit "htab_truncate")
|_=>false end.
Example rollback_origins:
YAm YgX0 Yl2(YaCu Yb9A) /\
excludes_site(YhI YgX0 Yl2)(fun _=>true)QG.entry_call=true /\
YWL Yb9A=[YbOL;YbOL].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rollback_decl:FLOOKUP Yi Yb9A=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YkTw {F}(start en:state 64 F)child:
code start=Yi ->reached QG.entry_call start(Yh guestFn_rollback_child_access)en ->Ya en(strlit "child")child ->
exists s,reached QG.entry_call start YbOL s /\Ya s(strlit "child")child /\Yl en=Yl s.
Proof.
intros C At Ch;destruct rollback_origins as((D & P) & Initial & Only).
destruct(Ygb _ _ _ D P QG.entry_call start en _ C Initial eq_refl At eq_refl)as(p & s & Visit & Edge & [Bad|(fn & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YaCu in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name Yb9A p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc9 _ _ _ _ _ C Visit Marked)as Member;change(List.In p(YWL Yb9A))in Member;rewrite Only in Member;destruct Member as[<-|[<-|[]]]. all:try clear Edge.
all:destruct Here as(_ & <-);destruct Enter as(vs & Args & Look & Tick);cbn[YbOL extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "child"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),rollback_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];unfold Ya in Ch;change(Some v=Some(ValWord child))in Ch;injection Ch as ->;exists s;auto.
Qed.
Theorem YkTD {F}(start:state 64 F):
code start=Yi ->(forall s child,reached QG.entry_call start YbOL s ->Ya s(strlit "child")child ->
exists hp a b,w2n child+280<=dimword 64 /\YeH s hp child a b) ->YbPG start.
Proof.
intros C H;apply Ykr2;intros en child At Ch;destruct(YkTw start en child C At Ch)as(s & Here & Word & E).
destruct(H s child Here Word)as(hp & a & b & Room & Rows);exists hp,a,b;split;[exact Room|exact(Yh5 s en hp child a b E Rows)].
Qed.
End QOI.

Module QrO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Definition YcQ2(p:prog 64):=match p with Dec k One(Const _)(Seq(If _(Assign Local d _)_)_)=>bool_decide(k=strlit "done") &&bool_decide(d=strlit "done")|_=>false end.
Example iteration_parent:
YcXD YcQ2=[Ycc] /\forallb(YqF YcQ2(@Yl2 funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Theorem YFV {F}(start x:state 64 F):
code start=Yi ->reached QG.entry_call start YU x ->
exists head pre,reached QG.entry_call start driver head /\driver_prefix head pre /\Yal Yap pre=true /\x=dec_clock pre.
Proof.
intros C At;inversion At as[|p s q u Here Edge];subst.
pose proof(YbcP YcQ2 start s x p YU(proj2 iteration_parent)C Here Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(YU2 start s C Here)as(head & Begin & Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold Yal;match goal with G:eval s Yap=Some(ValWord ?w),NZ:?w<>_,Cl:clock s<>_ |- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.
End QrO.

Module Qjy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Definition Ylz:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]))))(strlit "finish_child")[].
Definition Yvv:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_second;conditional_no;declaration_tail].
Example finish_invocation_route:unique_route Yvv(invokes_name(strlit "finish_child"))YU Ylz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfGn(p:prog 64):=match p with Dec r One(Var Global c)(Dec ch One(Var Global e)_)=>bool_decide(r=strlit "rec") &&bool_decide(c=strlit "cur_cont") &&bool_decide(ch=strlit "child") &&bool_decide(e=strlit "ev")|_=>false end.
Example concrete_finish_calls:YAm YfGn Yl2(YaCu(strlit "finish_child")) /\
excludes_site(YhI YfGn Yl2)(fun _=>true)QG.entry_call=true /\YWL(strlit "finish_child")=[Ylz].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YaA6 {F}(start fin:state 64 F):
code start=Yi ->reached QG.entry_call start Qcz.finish_body fin ->
exists head pre site,reached QG.entry_call start driver head /\driver_prefix head pre /\Yal Yap pre=true /\
follows_route Yvv YU(dec_clock pre)Ylz site /\child_run Ylz site Qcz.finish_body fin /\Yl fin=Yl site.
Proof.
intros C At;destruct concrete_finish_calls as((D & P) & Initial & Only).
destruct(Ygb _ _ _ D P QG.entry_call start fin _ C Initial eq_refl At eq_refl)as(p & site & Visit & Edge & [Bad|(fn & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YaCu in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "finish_child")p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(Yc9(invokes_name(strlit "finish_child"))QG.entry_call start site p C Visit Marked)as Member.
change(List.In p(YWL(strlit "finish_child")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(Ye9 _ _ _ _ start site finish_invocation_route C Visit)as(iter & Hit & Follow).
destruct(YFV start iter C Hit)as(head & pre & Begin & Prefix & On & ->).
exists head,pre,site;auto 9.
Qed.
End Qjy.

Module QO5.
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
Import QjZ QKa QaC QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Section enclosing.
Variable mark:prog 64->bool.
Variable owner:funname.
Variable body:prog 64.
Variable ps:list(varname*shape).
Variable sh:shape.
Definition Ybvt:=excludes_site mark(fun _=>true).
Definition YdKh(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=owner)||YaE mark(fun _=>true)d.
Hypothesis checked:forallb YdKh(functions guestAst)=true.
Hypothesis decl:FLOOKUP Yi owner=Some(ps,(body,sh)).
Lemma Yj0f fs f params b rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(params,(b,rt)) ->forallb YdKh fs=true ->
f<>owner ->Ybvt b=true.
Proof.
intros L T N;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold YdKh,YaE in T;cbn[fst snd]in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YfTM {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Ybvt b=true \/b=body.
Proof.
intros C(vs & _ & L & _);destruct(decide(f=owner))as[->|N];[right;exact(Yai _ _ _ _ _ _ _ _ _ C decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[params[q ret]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Yj0f _ _ _ _ _ D checked N).
Qed.
Lemma Yj0e {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->Ybvt p=true ->Ybvt q=true \/q=body.
Proof.
intros C Step;destruct Step;unfold Ybvt;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YfTM _ _ _ _ _ _ C H).
- apply(YfTM _ _ _ _ _ _ C H).
Qed.
Theorem YiAX {F} root(start s:state 64 F)p:
code start=Yi ->Ybvt root=true ->reached root start p s ->mark p=true ->
exists en,reached root start body en /\reached body en p s.
Proof.
intros C Init R Mark;assert(All:forall q u,reached root start q u ->Ybvt q=true \/exists en,reached root start body en /\reached body en q u).
{ intros q u Site;induction Site;[now left|].
destruct IHSite as[Safe|(en & At & Within)].
- destruct(Yj0e _ _ _ _(YN _ _ C _ _ Site)H Safe)as[S| ->];[now left|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[|exact Ok]. unfold Ybvt in Bad;destruct p;cbn[excludes_site]in Bad;rewrite Mark in Bad;discriminate.
Qed.
End enclosing.
End QO5.

Module QaiM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qow.
Definition YeYJ mark key(p:prog 64):=match p with
|Seq _ b=>negb(mark b)|If _ _ _=>true|Dec k _ _ _=>negb(bool_decide(k=key))|_=>false end.
Lemma YgQt {F} mark key p q(s t:state 64 F):
child_run p s q t ->mark q=true ->YeYJ mark key p=true ->
Yl t=Yl s /\FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Edge;destruct Edge;cbn[YeYJ];intros On Ok;try discriminate Ok;try solve[split;reflexivity].
- split;[reflexivity|];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key))as[E|E];[assert(B:bool_decide(x=key)=true)by(now apply bool_decide_spec);rewrite B in Ok;discriminate|reflexivity].
- rewrite On in Ok;discriminate.
Qed.
Fixpoint closed_register_path(n:nat)mark key goal:Prop:=match n with
|O=>YeS mark QG.entry_call=[goal]
|S rest=>mark QG.entry_call=false /\forallb(YqF mark(@Yl2 funname))(functions guestAst)=true /\forallb(YeYJ mark key)(YcXD mark)=true /\closed_register_path rest(Yi6 mark)key goal end.
Theorem YkCz {F} n mark key goal(start:state 64 F):closed_register_path n mark key goal ->code start=Yi ->
forall q t,reached QG.entry_call start q t ->mark q=true ->
exists en,reached QG.entry_call start goal en /\reached goal en q t /\Yl t=Yl en /\FLOOKUP(locals t)key=FLOOKUP(locals en)key.
Proof.
revert mark;induction n as[|n IH];intros mark Checks C q t At On.
- pose proof(Yc9 mark QG.entry_call start t q C At On)as Hit;change(YeS mark QG.entry_call=[goal])in Checks;rewrite Checks in Hit;destruct Hit as[<-|[]];exists t;split;[exact At|split;[apply reached_root|auto]].
- destruct Checks as(Off & Decl & Safe & Next);inversion At as[|p s q0 t0 Here Edge];subst;[congruence|].
pose proof(YbcP mark start s t p q Decl C Here Edge On)as Member.
apply forallb_forall with(x:=p)in Safe;[|exact Member].
assert(Up:Yi6 mark p=true).
{ clear - On Edge C Here Decl;pose proof(YN _ _ C _ _ Here)as Cs;destruct Edge;cbn[Yi6];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(Yakc _ _ Decl _ _ _ _ _ _ Cs H On).
- discriminate(Yakc _ _ Decl _ _ _ _ _ _ Cs H On). }
destruct(IH _ Next C _ _ Here Up)as(en & First & Path & Frame & Word);destruct(YgQt mark key p q s t Edge On Safe)as(E & W).
exists en;split;[exact First|split;[eapply reached_child;eassumption|split;congruence]].
Qed.
Example rollback_register_path:closed_register_path 5(invokes_name Yb9A)(strlit "child")YdO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkTj {F}(start s:state 64 F)child:
code start=Yi ->reached QG.entry_call start YbOL s ->Ya s(strlit "child")child ->
exists d,reached QG.entry_call start YdO d /\reached YdO d YbOL s /\Yl s=Yl d /\Ya d(strlit "child")child.
Proof.
intros C At W;destruct(YkCz 5 _ _ _ start rollback_register_path C _ _ At eq_refl)as(d & Hit & Path & Eq & R).
exists d;split;[exact Hit|split;[exact Path|split;[exact Eq|unfold Ya in *;now rewrite <-R]]].
Qed.
End QaiM.

Module Qagf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qow.
Import Qjq Qce QaiM.
Definition YfQF(p:prog 64):=match p with Seq(If(Cmp asm.Equal(Var Local k)(Const w))(Dec h _ _ _)_)_=>bool_decide(k=strlit "kind") &&bool_decide(w=n2w 2) &&bool_decide(h=strlit "empty")|_=>false end.
Definition YivZ:=List.repeat declaration_tail 11 ++ [seq_second;seq_second;seq_second].
Example dispatch_finish_route:unique_route YivZ YfQF Qcz.finish_body YdO.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint protected_declarations(n:nat)key(p:prog 64):=match n with O=>true|S m=>match p with Dec k _ _ q=>negb(bool_decide(k=key)) &&protected_declarations m key q|_=>false end end.
Lemma YlpO {F} n key rest p(s:state 64 F)q last:
protected_declarations n key p=true ->follows_route(List.repeat declaration_tail n++rest)p s q last ->
exists en,reached p s(drop_declarations n p)en /\Yl en=Yl s /\FLOOKUP(locals en)key=FLOOKUP(locals s)key /\follows_route rest(drop_declarations n p)en q last.
Proof.
revert p s;induction n as[|n IH];intros p s Check Path;[exists s;destruct p;split;try apply reached_root;auto|].
destruct p;cbn[protected_declarations]in Check;try discriminate Check;apply andb_true_iff in Check as(Other & Tail).
destruct Path as(b & u & [= <-] & Edge & R);destruct(IH _ u Tail R)as(en & Visit & Frame & Word & Follow).
destruct(YgQt(fun _=>true)key _ _ s u Edge eq_refl Other)as(E & W).
exists en;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Visit]|split;[congruence|split;[congruence|exact Follow]]].
Qed.
Lemma Yf3J {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->
memory t=memory s /\memaddrs t=memaddrs s /\be t=be s /\locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as <-;repeat split;reflexivity.
Qed.
Theorem Ykst {F}(start d:state 64 F):
code start=Yi ->reached QG.entry_call start YdO d ->
exists fin ready mid,reached QG.entry_call start Qcz.finish_body fin /\reached Qcz.finish_body fin Yco ready /\Yl ready=Yl fin /\
FLOOKUP(locals ready)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(Yco,ready)=(None,mid) /\
memory d=memory mid /\memaddrs d=memaddrs mid /\be d=be mid /\FLOOKUP(locals d)(strlit "child")=FLOOKUP(locals mid)(strlit "child").
Proof.
intros C At;destruct(Ye9 _ _ _ _ start d dispatch_finish_route C At)as(fin & Hit & q1 & s1 & [= <-] & E1 & q2 & s2 & [= <-] & E2 & Path).
destruct(YlpO 9(strlit "child") [seq_second;seq_second;seq_second] (drop_declarations 2 Qcz.finish_body)s2 _ d eq_refl Path)as(ready & Decls & Fm & L &
q3 & mid & [= <-] & E3 & q4 & p & [= <-] & E4 & q5 & end_ & [= <-] & E5 & _ & ->).
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad & _)|(_ & Run)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Set1)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad & _)|(_ & Set2)];[discriminate Bad|].
exists fin,ready,mid;split;[exact Hit|split].
{ eapply reached_child;[|apply seq_left_run];eapply Yn;[|exact Decls];eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]. }
inversion E1;subst;inversion E2;subst;split;[exact Fm|split].
- rewrite L;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "child"=strlit "child"));[|congruence].
match goal with H:eval _(Var Global(strlit "ev"))=Some ?v |- _=>change(FLOOKUP(globals fin)(strlit "ev")=Some v)in H;exact(eq_sym H)end.
- split;[exact Run|].
destruct(Yf3J _ _ _ _ Set1)as(M1 & D1 & B1 & L1);destruct(Yf3J _ _ _ _ Set2)as(M2 & D2 & B2 & L2);rewrite M2,M1,D2,D1,B2,B1,L2,L1;auto.
Qed.
End Qagf.

Module QC3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qagf QaiM Qjq Qoj Qcd Qow.
Lemma Yb9E {F}(s t:state 64 F)hp child a b:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
YeH s hp child a b ->YeH t hp child a b.
Proof.
intros Mem Dom Byte(P & Q & W & V & Ra & Rb & Sep);unfold YeH;rewrite Mem;exact(conj P(conj Q(conj W(conj V(conj(Yhs s t hp a Mem Dom Byte Ra)(conj(Yhs s t hp b Mem Dom Byte Rb)Sep)))))).
Qed.
Theorem Yktx {F}(start s:state 64 F)child:
code start=Yi ->reached QG.entry_call start YbOL s ->Ya s(strlit "child")child ->
exists head pre site fin ready mid,reached QG.entry_call start driver head /\driver_prefix head pre /\Yal Yap pre=true /\
follows_route Yvv YU(dec_clock pre)Ylz site /\Yl fin=Yl site /\
reached QG.entry_call start Qcz.finish_body fin /\YD fin child /\
reached Qcz.finish_body fin Yco ready /\Yl ready=Yl fin /\Ya ready(strlit "child")child /\
evaluate(Yco,ready)=(None,mid) /\memory s=memory mid /\memaddrs s=memaddrs mid /\be s=be mid.
Proof.
intros C Hit W;destruct(YkTj start s child C Hit W)as(d & D & Path & Eq & Ch).
destruct(Ykst start d C D)as(fin & ready & mid & Within & Stage & Frame & Local & Run & Mem & Dom & Byte & Bound).
destruct(YaA6 start fin C Within)as(head & pre & site & Start & Prefix & On & Route & Edge & Fs).
assert(Keep:=Ylc(strlit "child")Yco eq_refl _ _ _ Run Logic.I).
unfold Ya in Ch;rewrite Bound,Keep in Ch;exists head,pre,site,fin,ready,mid.
split;[exact Start|split;[exact Prefix|split;[exact On|split;[exact Route|split;[exact Fs|split;[exact Within|]]]]]].
split;[unfold YD;now rewrite <-Local|split;[exact Stage|split;[exact Frame|split;[exact Ch|split;[exact Run|]]]]].
change(memory(Yl s)=memory mid /\memaddrs(Yl s)=memaddrs mid /\be(Yl s)=be mid);rewrite Eq;auto.
Qed.
End QC3.

Module QoX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Theorem Ya4i {F}(iter site:state 64 F):
code iter=Yi ->follows_route Yvv YU iter Ylz site ->
exists mid ep,evaluate(Ygf,Ya2 iter)=(None,mid) /\Yl mid=Yl iter /\evaluate(Qep.epilogue_call,mid)=(None,ep) /\Yl site=Yl ep.
Proof.
intros Code(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & q6 & s6 & [= <-] & E6 & q7 & last & [= <-] & E7 & _ & ->).
assert(S1:s1=Ya2 iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad & _)|(_ & Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~Ya mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w),Eq:(if _ then _ else _)=_ |- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as <-;discriminate Eq end. }
destruct(YaQ YI Ygf(Ya2 iter))as(j & W).
destruct(YaBe _ _ j Step W)as[(_ & Same & _)|(pc & u & n & _ & Call & N & Last & _)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|inversion E7;reflexivity]]].
- exfalso;apply NotZero;rewrite Last.
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 iter)pc)u n Code Call N);unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold YcP,Ya;cbn[set_var set_locals locals res_var];repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End QoX.

Module QmV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QoX Qak.
Definition YWZ {F}(s:state 64 F):=
eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists w,eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem YbV6 {F}(iter site fin:state 64 F):
code iter=Yi ->follows_route Yvv YU iter Ylz site ->Yl fin=Yl site ->
YWZ iter ->Yl fin=Yl iter.
Proof.
intros C Path E Healthy;destruct(Ya4i iter site C Path)as(mid & ep & _ & Same & Run & End).
assert(M:code mid=Yi)by(change(code(Yl mid)=Yi);now rewrite Same).
assert(H:YWZ mid)by(change(YWZ(Yl mid));now rewrite Same).
rewrite E,End,<-Same;destruct H as[Clean|(w & Snap & Size)];[exact(YbcC mid ep M Clean Run)|exact(Ya6g mid ep w M Snap Size Run)].
Qed.
End QmV.

Module Qld.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qagf QaiM Qjq Qoj Qcd Qow.
Import QC3 QmV Qak.
Definition YBQ {F}(s:state 64 F)child:=exists hp a b,w2n child+280<=dimword 64 /\YeH s hp child a b.
Lemma YawZ {F}(s t:state 64 F):
~Ya s(strlit "kind")(n2w 2) ->evaluate(Yco,s)=(None,t) ->t=s.
Proof.
intros Other Run;unfold Yco in Run;cbn[drop_declarations Yh guestFn_finish_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals s)(strlit "kind"))as[[[k]| |]|]eqn:K;try discriminate Run.
cbn[ValWord asm.word_cmp]in Run;destruct(bool_decide(k=n2w 2))eqn:Is.
- apply bool_decide_spec in Is;subst k;contradiction.
- change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.
Lemma YSe {F}(s t:state 64 F)child:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YBQ s child ->YBQ t child.
Proof. intros M D B(hp & a & b & Room & R);exists hp,a,b;split;[exact Room|exact(Yb9E s t hp child a b M D B R)]. Qed.
End Qld.

Module QAM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qagf QaiM Qjq Qoj Qcd Qow.
Import QC3 QmV Qak.
Import Qld QtZ Qcj QdN Qeg QaG.
Theorem Ya5R {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first old child a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first old a b ->YG child ->Ybf s child msg ->
YcZ s bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G & (floor & R) & (A & B))Fr Links;destruct(YDx s bs pl rows n bo arr tx log builder msg fence first old floor a b G R A B)as(hp & H & Al & Cap & Pa & Pb & Wa & Wb & Ra & Rb & Apart & _).
pose proof Links as(Ac & St);split;[exact G|split;[|exact Links]];exists hp.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Cap;destruct Fr as(Low & _);lia).
split;[congruence|split;[congruence|]].
exact(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(Y55 s hp a child(proj1 Ra)Floor)(Y55 s hp b child(proj1 Rb)Floor))))))).
Qed.
End QAM.

Module QBJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qagf QaiM Qjq Qoj Qcd Qow.
Import QC3 QmV Qak.
Import Qld QtZ Qcj QdN Qeg QaG.
Import Qad Qbf QeE Qe0 Qa4 QbA.
Theorem YctK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent child a b:
YcZ s bs pl rows n bo arr tx log builder msg fence first parent a b ->YG child ->
(forall hp,Yo s hp ->Yo t hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
Y8(memory t)child 168=Y8(memory s)parent 168 ->Y8(memory t)child 176=Y8(memory s)parent 176 ->
YcZ t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G & (floor & R) & (A & B))Fr Heap Bs Ts Dom Byte Keep Ca Cb.
destruct(YDx s bs pl rows n bo arr tx log builder msg fence first parent floor a b G R A B)as(hp & H & Al & Cap & Pa & Pb & Wa & Wb & Ra & Rb & Apart & _).
assert(Hi:w2n hp<=scratchStart)by(exact Cap).
split;[apply(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp G H(Heap hp H)Al(conj(N.le_refl _)Cap)Bs Ts Dom Byte);intros;apply Keep;lia|].
assert(P:forall r,YaM s hp r ->YaM t hp r).
{ intros r Row;apply(Yed s t hp r Row Dom Byte).
destruct Row as((Base & Width & Wide & Rep) & _);intros base len addr Seg(Lo & End).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound);apply Keep;lia. }
assert(Low:w2n hp<=w2n child)by(destruct Fr as(Low & _);lia).
split.
- exists hp;split;[congruence|split;[congruence|]];pose proof(P a Ra)as At;pose proof(P b Rb)as Bt.
exact(conj Wa(conj Wb(conj At(conj Bt(conj Apart(conj(Y55 t hp a child(proj1 At)Low)(Y55 t hp b child(proj1 Bt)Low))))))).
- destruct G as(h0 & old & fresh & warm & H0 & _ & Bound & _ & _ & _ & Stop & Top & _).
assert(h0=hp)by(unfold Yo in H,H0;rewrite H in H0;injection H0 as E;now symmetry);subst h0.
unfold Ybf;rewrite Ca,Cb,A,B;split;unfold Y8;f_equal;symmetry;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QBJ.

Module Q8o.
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
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbK QfD QAf Q2J Qvm Qai QbG Qaw Qjm QA5 QdE Qft QZK QiX QbF QY QbB QcQ QDD QU QZ QaQ QbD QmU QdW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap QgB.
Import Qfc QbA.
Import Qkj QapU QiP QcK QmN.
Import Qgn.
Theorem YaXr input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->Ya x(strlit "msg")msg ->Yj x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(Y8(memory x)msg i)+32<=scratchStart) ->
Yc8 t child msg /\Y8(memory t)child 176=Y8(memory t)msg 160 /\YOB t child 168 264 /\YOB t child 176 272.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
set(en:=set_locals ls(dec_clock x))in *.
assert(Visit:reached QG.entry_call start YfI en).
{ eapply reached_child;[exact Site|unfold YnZ;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YX9 en t _ Run)as Strict.
pose proof(Y3X start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg /\Ya en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Y8j in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye4 v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI en(strlit "ev")D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybo en msg 120)as L.
pose proof(YFz en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(Yf6R input ctxt s0 k en t msg(n2w 0) (ValWord child)hp fp sp D Visit Kind Msg(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_)))))))Sized Room Fit Tabs Run)as(ch & [= <-] & Global & (Addr & Storage) & Sa & Sb).
destruct(YTy en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
split;[|split;[|exact(conj Sa Sb)]].
2: { rewrite Storage;unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by lia;lia]. }
exists tab;split;[exact Global|split].
- pose proof(Ybo t child 168)as Word;rewrite Addr in Word;unfold Y8 in Word;change(Yj en msg 152=panSem.Word tab)in Slot;unfold Yj in Slot;rewrite Slot in Word;exact Word.
- unfold Yj;rewrite Keep;[exact Slot|rewrite Yq by lia;lia].
Qed.
End Q8o.

Module QBD.
Import Qbo.
Import Qad.
Import QOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycl &&
call_global_check k(preserves_key k 10)YfI.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbA Qafu Qkj Qalr QaA QcK.
Import Q8o Qgn.
Lemma YhwC input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaV s bs pl rows n bo arr tx log builder ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\YaV after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\forall fence first,YcR s bs pl rows n bo arr tx log builder msg fence first ->Yc8 after frame msg /\Y8(memory after)frame 176=Y8(memory after)msg 160 /\YOB after frame 168 264 /\YOB after frame 176 272.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgP _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycl s)Run)as(b & z & Path & At & _ & E).
destruct(YrI _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(YAU _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y8j L)as ->.
destruct(Ye4 v(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YauT 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(YYy _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbCT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YBe _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1z input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(Yb67 s b msg Path Msg)as(Bm & Mem).
assert(Fb:Yg4 b msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
destruct(YctL input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycl s YnZ b)in Steps.
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbD key _(Ybw key 10)YfI Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YGQ _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
pose proof G as(hp & old & fresh & H & Al & Hi & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(Y3n s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=YR bs pl rows n bo arr tx log builder fence first).
pose proof(Yb3J s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(YaXr input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab(proj1 Fb)Bm Slot Tabs).
Qed.
End QBD.

Module QPe.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import QZ QY QkT.
Open Scope N_scope.

Lemma YalH {F} (s t : state 64 F)msg floor :
w2n msg + 176 <= dimword 64 -> floor <= w2n msg ->
memaddrs t = memaddrs s ->
(forall a,floor <= w2n a -> memory t a = memory s a) ->
YiL s msg -> YiL t msg.
Proof.
intros Room Above Domain Keep(flag & Read & Choice).
assert(Fields : forall i,i < 176 ->
memory t(msg + n2w i)%w = memory s(msg + n2w i)%w).
{ intros i B. apply Keep. rewrite Yq by lia. lia. }
exists flag. split.
- unfold Yj in *. rewrite Fields by lia. exact Read.
- destruct Choice as[Zero | Value]; [left;exact Zero | right].
cbn[mem_load mem_load_f]in Value |- *.
change(byte.bytes_in_word * n2w(size_of_sh_with_ctxt(structs t)One))%w
with(n2w 8 : word 64).
change(byte.bytes_in_word * n2w(size_of_sh_with_ctxt(structs s)One))%w
with(n2w 8 : word 64)in Value.
repeat rewrite <- WORD_ADD_ASSOC in Value |- *.
repeat rewrite word_add_n2w in Value |- *.
rewrite Domain. repeat rewrite Fields by(cbn;lia). exact Value.
Qed.
End QPe.

Module QoB.
Import Base.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panSem.
Import QU QPh QN QeT QbCw QJw.
Open Scope N_scope.
Definition YlW {F}(s:state 64 F):=exists tr addr a b c d,
Ya s(strlit "transfer")tr /\Ya s(strlit "code_address")addr /\
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) /\(tr=n2w 0 \/quad a b c d=YIc).
End QoB.

Module Q8G.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qbq Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import QaM Qsy Qa8 Qag Qaa Qci Qbu Qj3 QnL QkI Qgg Qap Qks QeT.
Import QjN Qac.
Lemma YlqB {F}(s t:state 64 F)ev empty keys:
(forall key,List.In key keys ->framed key YDS=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u last,reached Ybm s(snd Yw8)u /\
evaluate(snd Yw8,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
YAr keys s u /\ Yl t=Yl last /\ globals u=globals s /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in Run;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydl _ _ _ _ _(YlT YDS eq_refl)Next)as(y & Clear & Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 x y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & last & V & Tail & End2).
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YTe(snd Yw8),u)=(Some(panSem.Return(ValWord(n2w 1))),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YTe,u))as[[r|]mid]eqn:Guard.
{ injection Tail as -> ->;discriminate(YcOb _ _ _ Guard). }
destruct(YblD _ _ Guard)as(-> & _).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member)as(Fk & Kmsg & Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(Ybl key YDS Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G Foot)].
Qed.

Theorem Yev7 {F}(s t:state 64 F)ev empty keys:
prefix_target child_msg_mark keys(snd Yw8)=Some child_msg_site ->
(forall key,List.In key keys ->framed key YDS=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached Ybm s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last /\YAr keys s v /\globals v=globals s /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YlqB s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Foot).
destruct(YgP _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
assert(Cu:code u=Yi)by(rewrite(YlG _ _ _ _ At);exact C).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
Qed.
End Q8G.
