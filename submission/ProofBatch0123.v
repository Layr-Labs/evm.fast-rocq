From Candidate Require Import ProofBatch0097 ProofBatch0000 ProofBatch0121 ProofBatch0035 ProofBatch0016 ProofBatch0009 ProofBatch0033 ProofBatch0084 ProofBatch0036 ProofBatch0055 ProofBatch0122 ProofBatch0042 ProofBatch0014 ProofBatch0015 ProofBatch0022 ProofBatch0019 ProofBatch0067 ProofBatch0066 ProofBatch0054 ProofBatch0004 ProofBatch0006 ProofBatch0083 ProofBatch0089 ProofBatch0023 ProofBatch0027 ProofBatch0120 ProofBatch0081 ProofBatch0046 ProofBatch0005 ProofBatch0082 ProofBatch0045 ProofBatch0057 ProofBatch0024 ProofBatch0037 ProofBatch0078 ProofBatch0063 ProofBatch0059 ProofBatch0018 ProofBatch0070 ProofBatch0075 ProofBatch0080 ProofBatch0092 ProofBatch0091 ProofBatch0099 ProofBatch0053 ProofBatch0090 ProofBatch0008 ProofBatch0001 ProofBatch0062 ProofBatch0117 ProofBatch0116 ProofBatch0065 ProofBatch0044 ProofBatch0003 ProofBatch0007 ProofBatch0088 ProofBatch0118 ProofBatch0119 ProofBatch0058 ProofBatch0011 ProofBatch0098 ProofBatch0077 ProofBatch0056 ProofBatch0020 ProofBatch0028 ProofBatch0043 ProofBatch0096 ProofBatch0106 ProofBatch0012 ProofBatch0086 ProofBatch0095 ProofBatch0110 ProofBatch0047 ProofBatch0041 ProofBatch0061 ProofBatch0013 ProofBatch0094 ProofBatch0076 ProofBatch0074 ProofBatch0100 ProofBatch0072 ProofBatch0051 ProofBatch0103 ProofBatch0087 ProofBatch0030 ProofBatch0064 ProofBatch0025 ProofBatch0073 ProofBatch0010 ProofBatch0026 ProofBatch0071 ProofBatch0038 ProofBatch0039 ProofBatch0052 ProofBatch0034 ProofBatch0068 ProofBatch0049 ProofBatch0031 ProofBatch0069 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0017 ProofBatch0032 ProofBatch0060 ProofBatch0108 ProofBatch0102 ProofBatch0079 ProofBatch0085 ProofBatch0114 ProofBatch0107 ProofBatch0105 ProofBatch0101.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qclr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy QT QaRj QaKl Qan QaK Qap QbY QUu Qbr QWa QQ Qa6 QbHr Qai QJ QbT0 QavC Qaa QN QG Qv7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YelL input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
Ya5M e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
refine(YihR start e pre e d ev rec r C Root M Fr Gap _
(YihH e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here.
refine(Yflf _ e e ev rec site _ args Fr _).
refine(YcxB input ctxt s0 k lower a u e e ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(Yaje start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End Qclr.

Module Qb4C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import asm.
Import QaB QFK QY QT Qqs Qv6 Qjf Qb8 QcK Qap QaJ Qak QaE QWz Qaim QaV QpV QQ Qqk Qab Qbq QaCR QZ QVO Qae0 Qamt QN Qk5 Qj3 Qajf Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YbJa ev base off i:
YG ev ->YPq ev base off ->i<=232 ->i<>112 ->
(base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(Floor & Roof & _) [(-> & ->)|Low]I Ne E.
- apply Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YjSO {F} base off(s t:state 64 F)ev:
mapped s ->YG ev ->YPq ev base off ->YD s ev ->
evaluate(Yo2,s)=(None,t) ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
unfold Yj;apply Other;apply(YbJa ev base off _ Fr Loc);lia.
Qed.

Lemma YgRA {F} base off(s t:state 64 F)ev rec r:
mapped s ->YG ev ->YPq ev base off ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(YOy,s)=(r,t) ->Yaf r ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:Ydo s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(Yt5 64 "gas",s)=(None,u) /\
evaluate(Yt5 72 "reservoir",u)=(None,v) /\evaluate(Yo2,v)=(None,w) /\
evaluate(YHU,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w & Cond & Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u & v & w & A & B & Cond & Push).
pose proof(Yagp s u s ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v s ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(YbI8 w ev rec base off Fr Gap(proj1 Iw)Loc)as(Cls & _ & Words & Apart & _).
assert(Ptr:Yj t base off=Yj w base off)by
exact(YatQ _ w t ev rec 2 _ _ reject_push_effect(YP _ _ _ _ Cond Mv)Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow ||contradiction)).
rewrite Ptr.
rewrite(YjSO base off v w ev Mv Fr Loc(proj1(proj1(proj1 Iv)))Cond).
destruct(YaYZ _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(YaYZ _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YD in Ev;rewrite Ev in Act;injection Act as <-.
rewrite(proj2(Ybi _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold Yj;rewrite Other,Keep by(apply(YbJa ev base off _ Fr Loc);lia);reflexivity.
Qed.

Theorem YkFt {F} base off(s t:state 64 F)ev rec flag:
mapped s ->YG ev ->YPq ev base off ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(Yb8H s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).

pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
pose proof(YgRA base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold Yj in *;rewrite(f_equal(@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YbJa ev base off _ Fr Loc);lia.
Qed.
End Qb4C.

Module Qaj0.
Import QaCR Qb4C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbv Qxl QY QT Qn9 QU QZ Qap QaF QbV QTs QLv QFp Qbr QatO Qj9 Qsb QQ Qpp Qer Qab QJ Qag QVO Qj6 QN Qk5 Qam Qav.
Import Qao.
Import QxX Qbe Qd6 QeL Qqw Qis Qa3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YkML {F} base off(x z o:state 64 F)ev rec r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->
Yj z base off=Yj x base off.
Proof.
intros Mx Fe Gap Loc((Sx & Ox) & Bx)Run Flow.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qav.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbI _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
unfold Yj;apply Keep;intros i In.
apply(YbJa ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Definition YJt(p:prog 64):bool:=Yc6h p ||match p with panLang.Store a e=>YuS[64;72;184]a e |_=>false end.

Definition YYl {F} base off(s o:state 64 F)ev rec(x:state 64 F):=
qbb o ev rec x /\Yj x base off=Yj s base off.

Lemma YfCu {F} base off(s t o:state 64 F)ev rec stmt r bound:
Yj7 YJt bound stmt=true ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->qbb o ev rec s ->
(forall site f args,bound f=true ->Yaz6 f=false ->YJ site f args ->
Yha stmt s(YYl base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->YaU r ->YYl base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x /\Yj x base off=Yj s base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _(H & Slot);split;[exact(YoF o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)
by(intros x z E(H & Slot);split;[exact(YoF o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YDL bound f=true ->YJ site f args ->
Yha stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply YsG;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(Yaz6 f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix & Slot)Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
unfold Yaz6 in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+ split;[exact(YTY _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(YbI8 x ev rec base off Fe Gap(proj1(proj1 Ix))Loc)as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(YBk _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+ apply bool_decide_spec in Credit;subst f.
split;[exact(Yau6 _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YamB Look)as ->.
rewrite <-Slot;unfold Yj.
apply(YF7(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YbJa ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(Yawx stmt s Q Same(fun p=>YJt p || arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(Ydf _(YbP 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix & Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YJt in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply Ya8C in Rc;subst q.
exact(conj(Ybj2 x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YkML base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+ destruct q;try discriminate Sp.
split;[exact(Ybly x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite <-Slot;unfold Yj.

pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_ =>
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));apply(YbJa ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Lemma Ygcw {F} base off(s t o:state 64 F)ev rec stmt r:
(stmt=Yyd \/stmt=YAF) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->qbb o ev rec s ->
evaluate(stmt,s)=(r,t) ->YaU r ->Yj t base off=Yj s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yj7 YJt Yaz6 stmt=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YfCu base off s t o ev rec stmt r Yaz6 Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.

Definition Yb6t {F}(s o:state 64 F)ev rec:=YYl ev 112 s o ev rec.
End Qaj0.

Module Qasl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe Qxl QY Qke QZ Qap Qbu QTs QLv Qbr Qj9 Qsb QxX QQ Qer Qab Q3J Qao Qbv Qaj0 QN Qam.
Import Qis QaaD Qa3 QaCR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma Yacv:
Yj7 YJt(YEw YXj)(before_mark gc_m1 Yby)=true /\
Yj7 YJt(YEw(fun _=>false))YaBm=true /\
Yj7 YJt(YEw YL5)(before_mark gc_m2 Ygs)=true /\
Yj7 YJt(YEw YNR)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfJF {F} base off(s t o:state 64 F)ev rec stmt r writers:
Yj7 YJt(YEw writers)stmt=true ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->qbb o ev rec s ->
(forall site f args,writers f=true ->YJ site f args ->
Yha stmt s(YYl base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->YaU r ->YYl base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(YfCu base off s t o ev rec stmt r(YEw writers)Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold Yaz6 in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold YEw in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;refine(reader_invocation stmt s(YYl base off s o ev rec)_ Ar _ M site args Here).
intros x z E _ _(H & Slot);split;[exact(YoF o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply YsG;intros x p ls rt r0 z At(Ix & Slot)Enter Body Fl.
split;[exact(YaAb _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
rewrite <-Slot;unfold Yj.
apply(YF7(set_locals ls(dec_clock x))z ev _ YabE r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+ apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End Qasl.

Module QcLr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qci QjN Qxl QY Qke Qkb Qap Qbu QaV QBF Qbr Qj9 Qsb QaM QQ Qer Qab Qao QJ Qbv Qac Qasl Qaj0 Qaa QN QRJ.
Import Qis QaaD QaCR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(YYl base off en o ev rec).
Definition YbUa p(s:state 64 F) (writers:mlstring->bool):=
forall site f args,writers f=true ->YJ site f args ->
Yha p s(YYl base off s o ev rec)site f args.

Definition YfJx:=
YbUa(before_mark gc_m1 Yby)en YXj /\
(forall s,reached Yby en gc_col s ->YbUa gc_col s YNR) /\
(forall s,reached Yby en Ygs s ->YbUa(before_mark gc_m2 Ygs)s YL5).

Hypotheses(M:mapped en)(Fe:YG ev)(Gap:w2n rec+104<=w2n ev)(Loc:YPq ev base off).

Lemma YfKu s t p r writers:
Yj7 YJt(YEw writers)p=true ->
mapped s ->YbUa p s writers ->
Inv s ->evaluate(p,s)=(r,t) ->YaU r ->Inv t.
Proof.
intros Check Ms Sites(Bank & Slot)Run Flow.
destruct(YfJF base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q & E).
exact(conj Q(eq_trans E Slot)).
Qed.

Lemma YfK9 p mark c a b(s t:state 64 F)r first arm:
prefix_target mark[]p=Some(Seq(If c a panLang.Skip)b) ->
Yj7 YJt(YEw first)(before_mark mark p)=true ->
Yj7 YJt(YEw arm)a=true ->
YbUa(before_mark mark p)s first ->(forall u,reached Yby en a u ->YbUa a u arm) ->
reached Yby en p s ->Inv s ->evaluate(p,s)=(r,t) ->Yaf r ->
Inv t \/exists m last,reached Yby en b m /\Inv m /\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s /\
reached Yby en(Seq(If c a panLang.Skip)b)u /\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(YCt _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaU v ->Inv y).
{ intros y v E G;exact(YfKu s y _ v first K Ms Start Is E G). }
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre & Slot).
assert(Iu:Inv u).
{ split;[exact(YoF o pre u ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->YaU v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YfKu u m _ v arm L(path_mapped _ _ _ _ M Site) (ArmSites u SiteB)Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank & E).
split;[exact(YgC o last t ev rec Exit Bank)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.

Theorem YfLk t r:
YfJx -> qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yaf r ->
Inv t \/exists m last,reached Yby en YcN m /\Inv m /\
evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros(Get & Inc & Reads)Seed Run Flow.
destruct Yacv as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct(YfK9 _ _ _ _ _ en t r _(fun _=>false)C1 K1 K2 Get(fun x _ site f args N=>False_rect _(Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)
as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct(YfK9 _ _ _ _ _ m last r _ _ C2 K3 K4(Reads m Visit)Inc Visit Im Rest Flow)
as[(B & Slot)|(u & z & Hit & Iu & Body & Final)].
- left;split;[exact(YgC o last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.

Definition YijC {F}(en o:state 64 F)ev rec M Fe Gap :=
YfLk ev 112 en o ev rec M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcLr.

Module QdFQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QT Qke QaaD QaQI QKT Qa9V Qc6x QbPE Qcla Qc6y Qc6z QaK Qap QaV Qj9 Qsb QsK QQ QbZ QeV Qab Qai Qao QJ Qac QcLr Qaj0 Qis Qaa QN Qa3 QG Qbp1 Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YhGO input ctxt s0 k lower(a u h o:S)ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "increment_nonce")args ->
YRN(body)h(strlit "increment_nonce")YawY ->
Yha(body)h(Yb6t h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix & Slot)Enter Body Fl.
split;[exact(YfP0 input ctxt s0 k lower a u h o ev rec body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd At)(YMU x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YdHX(Some h)input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(YoF o x _ ev rec eq_refl Ix)Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Theorem Yii6 input ctxt s0 k lower(a u en o t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->YelO ev en ->
qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yaf r ->
Yb6t en o ev rec t \/exists m last,reached Yby en YcN m /\Yb6t en o ev rec m /\
evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R Body Low Me Fr Gap(Get & Inc & Others)Init Run Flow.
refine(YijC en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
exact(YgYk(Some en)input ctxt s0 k lower a u en o ev rec gc_m1 Yby site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YNR in Name;apply bool_decide_spec in Name;subst f.
exact(YhGO input ctxt s0 k lower a u s o ev rec gc_col site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(YfLp(Some s)s o ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(YgYh(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Ygs site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(YgYf(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Ygs site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QdFQ.

Module Qas1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qci QjN Qkg Qxl QY Qke QaaD QaQI Qa9V QAZ Qamf Qcla QaK Qap Qbu QaV QBF Qbr Qj9 Qsb QaM QQ Qab Qai QJ Qac Qasl QdFQ Qaj0 Qaa QN QG QRJ Qbp1 QaCR QcLr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark YrQ YcN).

Lemma Ybz4:
Yj7 YJt(YEw YRf)prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YcbF(w last:S)ret:
evaluate(Yhr,w)<>(Some(panSem.Return ret),last).
Proof.
unfold Yhr;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.

Definition YcM2 base off(en o t:S)ev rec r:=
exists h z w last v,reached Yby en YcN h /\qbb o ev rec h /\Yl t=Yl z /\
evaluate(YcN,h)=(r,z) /\reached YcN h Yhr w /\YYl base off en o ev rec w /\
evaluate(Yhr,w)=(v,last) /\Yl t=Yl last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).

Definition YigS(en o t:S)ev rec r:=YcM2 ev 112 en o t ev rec r.

Theorem creation_launch_cell base off(en o t:S)ev rec r:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(YYl base off en o ev rec t \/exists h z,reached Yby en YcN h /\YYl base off en o ev rec h /\
evaluate(YcN,h)=(r,z) /\Yl t=Yl z) ->
(forall h,reached Yby en YcN h ->YbUa base off o ev rec prefix h YRf) ->
Yaf r ->
YYl base off en o ev rec t \/YcM2 base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h & z & At & (Bank & Slot) & Rest & Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaU v ->YYl base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:YYl base off h o ev rec pre).
{ refine(YfJF base off h pre o ev rec _ v YRf Ybz4 Mh Fr Gap Loc Bank(Sites h At)Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path YrQ(Seq Yhr(panLang.Return(panLang.Const(n2w 1))))w YcN h /\
reached Yby en(Seq Yhr(panLang.Return(panLang.Const(n2w 1))))w /\
evaluate(Seq Yhr(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(YCt _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B & E);split;[exact(YgC o z t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Check pre None Exec Logic.I)as(Ipre & Saved).
assert(Iw:YYl base off en o ev rec w).
{ split;[exact(YoF o pre w ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold YcM2;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(YcbF w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.

Theorem YigW input ctxt s0 k lower(a u en o t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->YelO ev en ->
(forall h,reached Yby en YcN h ->YRN prefix h(strlit "increment_nonce")YawY) ->
qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yaf r ->
Yb6t en o ev rec t \/YigS en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap(or_introl(conj eq_refl eq_refl))
(Yii6 input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow)_ Flow).
intros h At.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(YhgS(Some h)input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(YgYj(Some h)input ctxt s0 k lower a u h o ev rec YrQ YcN site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End Qas1.

Module QzO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QLy QY Qke Qamg QaL0 QAZ Qamf QaK Qap QaV Qbr Qsb QWa QQ Qab Qai QJ Qac Qas1 Qaj0 Qaa QN QG Qv7 Qbp1.
Import Qj9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YHD(d:bool)(e:S)ev rec :=
inputs92 d e ev rec /\
(forall h,reached(Ye1 d)e YcN h ->
forall w last ex,tail_active h ->reached YcN h Yhr w ->
evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yawb w) /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
Ya5M e ev rec pre).

Definition YeLR d(e t:S)ev rec r:=
r=Some(panSem.Return(ValWord(n2w 1))) /\
exists h z w last,reached(Ye1 d)e YcN h /\qbb e ev rec h /\Yl t=Yl z /\
evaluate(YcN,h)=(r,z) /\reached YcN h Yhr w /\Yb6t e e ev rec w /\
evaluate(Yhr,w)=(None,last) /\Yl t=Yl last.

Theorem YfK1 input ctxt s0 k lower(a u e en t:S)d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->reached(Ye1 d)e Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YHD d e ev rec ->
evaluate(Yby,en)=(r,t) ->Yaf r ->
Yb6t e e ev rec t \/YeLR d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap((G & Tail) & Seeds & Setup)Run Flow.
destruct(YVX d e en(proj1 Me)At)as(pre & Exec & Eq).
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
pose proof(YgC e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:Yj en ev 112=Yj e ev 112).
{ unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(Yn _ _ _ _ _ _ Handler At)as R.
destruct(YigW input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low
(path_mapped _ _ _ _ Me At)Fr Gap(G en At)
(fun h V=>proj1(Tail h(Yn _ _ _ _ _ _ At V)))Init Run Flow)
as[(Bt & End)|(h & z & w & last & v & V & Hbank & Zframe & Rest & Call & (Bw & Ptr) & Test & Exit & Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(Yn _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> & Ret)|(-> & ex & ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(YdAr input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ Rh Call))
Body Low Fr Gap(Seeds h Rh w last ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank))))Call Test)Bw Test)as(B & Keep).
left;split;[exact(YgC e last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End QzO.

Module QaCr.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QaL0 Qamf.
Import QiD QapH Qfm Qkm BBCall Qhq BBCopy QsN Qku QeD Qa5Q Qb2 QdA QwD QY Qke QbnT QbKK Qa5R Qbp0 QbAf QbDK QbTZ QbuF Qbxq Qbbd QajZ QakI QacO Qkq Qau Qb8 Qan QaK Qdi Qa1 Qbj Qap Qca Qak Qaj QaN Qc6 QuH Qhk QaB0 QZr QawO Qaup QbY QeP QvG QpV QbE QcB Qa5 QQ QaQ QiT QkF Qab Qai QaH Qkx Qe6 Qfg Qeo QJ Qag Qxd Qi1 QcY Qaa QN QYT Qxj QaCP Qx5 Qy9 QG Qay QwP QnM Qms QFJ QxO QxA Qv4 Qv7 Qbp1 Qa15 Qb4A Qayz.
Import QT Qbu Qgx Qcwe QaQI Qa9V QAZ Qac Qj9 Qaw QaHw QaLk QvT Qyw Qmp Qcb9 QuX Qcc QbS QbPD QbQ.
Import QbeY QFO Qcwi Qcwj Qamg QbAd QxF Qsb.
Import QbDM.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QIz Qald.
Import Qclr QzO QY.
Definition Yfir(watch:option(word 64))(a w:RunState):=
forall anchor,watch=Some anchor ->Yu0 w anchor /\Yj w anchor 32=Yj a anchor 32.

Definition YdSS(track:bool) (watch:option(word 64)) (a u:RunState)ev rec :=
exists w mid,Yfir watch a w /\(track=true ->Yj w ev 112=Yj a ev 112) /\reached Yz a Yhr w /\qbb a ev rec w /\Yh3 w ev /\
YarK w /\(forall anchor,YaQP a u anchor ->Yu0 w anchor) /\
(exists b,reached Yz a(nonce_tail false)b /\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\
evaluate(Yhr,w)=(None,mid) /\Yl u=Yl mid.

Definition Yc6r := YdSS false None.

Definition YfLi(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab a ev ->
forall z,YbM5 a z ev rec(w2n op) ->u=set_locals(locals a)z ->
Yc6r a u ev rec ->YS7 start a a u ev rec tail lower /\YcjS a u.


Theorem YaGn input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YzN start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->Y7 a ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yab a ev ->
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached Yz a(Ye1 d)e ->
reached QG.entry_call start(Ye1 d)e ->
Yl e=Yl a ->(pair_ready d e ev rec /\
forall h,reached(Ye1 d)e YcN h ->
YRN(before_mark YrQ YcN)h(strlit "increment_nonce")YawY /\
(forall w,reached YcN h Yhr w ->Yh3 w ev)) /\
YHD d e ev rec /\
(forall h,reached(Ye1 d)e YcN h ->tail_active h ->
forall w last v,reached YcN h Yhr w ->evaluate(YcN,h)=(Some(panSem.Return v),last) ->YbJ2 h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(YhAr input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(Yfpo start lower M H100)as H99.
pose proof(Yfpq input ctxt s0 k lower D M U P H99)as H98.
pose proof(Yfpp start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(YaUl a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(b1 & p1 & rows1 & n1 & bo1 & arr1 & tx1 & log1 & builder1 & msg1 & fence1 & first1 & _ & _ & _ & Both).
intros d e Op Handler Root Ea.
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yexg input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix & Sender).
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(Ye1 d)e Yby en ->reached Yby en Ygs w ->
YamA w ev /\YaAw w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0 & Warm & Transport & ca & Arg & Owned).
destruct(YdPR input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row & Make).
exact(conj Row(Make ca Arg Owned(Transport(Y2w a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Ye1 d)e Yby en ->reached Yby en branch t ->
(branch=gc_col \/branch=YcN) ->Yb4r t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(YdHW input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yd4N w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row & Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(YbWX w ev Mw Seed)|]].
exact(YcjV input ctxt s0 k lower a u w ev D U P Site
(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc & Seeds);split.
{ destruct(YaVP d e h(proj1 Me)AtH)as(en & AtG & Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcN AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(YdAq input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))
Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(YelL input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(Yewa input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(YfKV input ctxt s0 k lower a u e ev rec d
D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(YVX d e en(proj1 Me)R)as(pre & RunP & Eq).
pose proof(Prefix e None pre(reached_root _ _)I RunP Logic.I)as Ip.
split.
+ exact(YgC e pre en ev rec Eq(conj(proj1 Ip)(proj1(proj2 Ip)))).
+ exact(Yf5y input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))en R).
Qed.

Theorem Ykka input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YzN start lower ->
YfLi start lower ->YfKG start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(YaGn input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->
forall z,YbM5 a z ev rec(if d then 245 else 240) ->u=set_locals(locals a)z ->
Yc6r a u ev rec).
{ intros d Op z(e & value & t & h & last & Handler & Ea & Hrun & Ez & AtH & Ih & Rlast & Et)Exit.
assert(Decl:Yh(Yaz(if d then 245 else 240))=Ye1 d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea))h AtH)as(SeedN & Fits).
destruct(Yhg1 input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w & mid & Sc & Iw & Call & Last).
pose proof(proj2(proj2(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,YaQP a u anchor ->Yu0 w anchor).
{ intros anchor Seed.
assert(Final:Yl u=Yl last)by(rewrite Exit;change(Yl z=Yl last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(YdH7 anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj Iw(conj(Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(Yl z=Yl mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a Yan=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YgL6 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe)))Body)as[Ok|(z & Hit & Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a Yan=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YgL7 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe)))Body)as[Ok|(z & Hit & Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End QaCr.

Module Qa5S.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Q0F QoH QY QU QWA QaK Qap QCD QaV QQu Qbr Qsb QpV QQ Qbp Qab Qai QJ Qac QzO Qaj0 QVO QN QG Qk5 Qv7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YaNh input ctxt s0 k lower(a u e t:S)d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YHD d e ev rec ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
Yb6t e e ev rec t \/
((exists v,r=Some(panSem.Return v)) /\YeLR d e t ev rec(Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YO0 e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B & Pl & _) & Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in *.
pose proof(fun result=>YfK1 input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- destruct(Step _ Throw eq_refl)as[(B & Ptr)|(Bad & _)];[|discriminate Bad].
left;split;[exact(YgC e mid t ev rec Back B)|].
unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:Yl post=Yl mid)by exact(QWA.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B & Ptr)|(Eq & h & z & v & last & Visit & Hbank & Zframe & Rest & Reach & W & Test & Exit)].
+ left;pose proof(YgC e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(YP _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
split.
* apply(YgC e w t ev rec Back).
split;[exact(YLp post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(Yr8 _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
* destruct(Y4A post ev rec Fe Gap(proj1 Bp))as(Cls & _ & Words & Apart & _).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YatQ _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+ injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r post w _ Hs Tail)as(ret & ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QCD.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End Qa5S.

Module Qc6A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QY QT QU QabB QeO Qb8 QaK Qap Qgx Qaj QQ Qbp Qab Qai QaH QJ Qac Qag Qa5S QzO QVO QiU QN QG Qay QhH Qv7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yigk input ctxt s0 k lower(a u:S)op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->
(forall(d:bool)h,op=(if d then 245 else 240) ->reached Yz a(Ye1 d)h ->
Yl h=Yl a ->YHD d h ev rec /\
(YeLR d h u ev rec(Some(panSem.Return(ValWord(n2w 1)))) ->Yj u ev 112=Yj h ev 112)) ->
Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Ye1 d)by(rewrite Kind;destruct d;reflexivity).
pose proof(Yis Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(Y4A a ev rec Fe Gap Sx)as(_ & Hand & _).
destruct(YaQ YI Yz a)as(kk & W).
destruct(YgY a u(n2w op)kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(Yajb _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx & Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite <-Slot.
destruct(YaNh input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap Ctx HRun Logic.I)as[(_ & Eq)|(_ & Live)].
+ unfold Yj;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+ apply Normal.
destruct Live as(Ret & b & y & w & last & At & Bh & Ez & Hit & Bw & Start & Test & End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(Yaja _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(YaNh input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)
as[(((St & _) & _) & Keep)|((v & Bad) & _)];[|discriminate Bad].
assert(Slot:Yj z ev 112=Yj a ev 112).
{ unfold Yj in Keep|-*;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal(@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
pose proof(YP _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End Qc6A.

Module QbPF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeF Qks QT QU Qak QKj QBe QJ Qac Qag QN QaX QQG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YgsS(s t:S)ret parent prev msg:
YVe s parent prev msg(n2w 2) ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists en last z,reached(Yh guestFn_start_child)s YfJ en /\
YVe en parent prev msg(n2w 2) /\evaluate(YfJ,en)=(Some(panSem.Return ret),last) /\
Yl t=Yl last /\
reached(Yh guestFn_start_child)s YfX(YjA s) /\
evaluate(YfX,YjA s)=(None,z) /\en=z /\Y5d s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in Body end.
assert(B:YVe u parent prev msg(n2w 2)).
{ destruct Bind as(C & Ev & Rec & Msg & Kind);unfold YVe,u,Ya;cbn[set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A & N).
destruct(Yfoc _ _ _ _ _ _ _ _ _ A B Body)as(u1 & Step1 & B1 & T1).
destruct(YK6 _ _ _ _ _ _ _ T1)as(Guard & T2).
destruct(Yfoc _ _ _ _ _ _ _ _ _ N B1 T2)as(en & Step3 & B3 & T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as <-.
split;[reflexivity|].
change(evaluate(YfX,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply YbpZ;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn[YfX Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind))))in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End QbPF.

Module QaVw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaHA Qks Qgg QT QU QMa QaL0 QAZ Qb8 QbPF QKj QxT QBe QJ Qac Qag Qbs Qaa QN QQG.
Import QbeY QeD QhC Qb9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yb4B(s t:S)ev rec:
code s=Yi ->YarK s ->Yaw s ev rec ->evaluate(Yhr,s)=(None,t) ->
exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\
YarK en /\Ya en(strlit "kind")(n2w 2) /\
(forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\
reached Yhr s YfX en /\Yl en=Yl s /\
evaluate(YfX,en)=(None,z) /\caller=z /\
reached Yhr s YfJ caller /\YVe caller ev rec msg(n2w 2) /\
evaluate(YfJ,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\YiE caller(strlit "csnap"::Yfw).
Proof.
intros C(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp) ((Ev & Rec & _) & _)Run.
destruct(YcW s t None _ _ Run)as(p & ls & rt & rv & fin & Entry & Body & Exit & _).
assert(At:reached Yhr s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs & A & L & _).
pose proof(YaEr s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Bind:YVe entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YgsS entry fin rv ev rec m Bind Body)as(caller & last & z & Hit & B & RunO & End & Pre & RunP & Data & Snap & Names).
assert(Keys:YiE caller(strlit "csnap"::Yfw)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w & H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(YjA entry),z,caller,last,rv.
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(Ync s(YjA entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts & Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yb2 s(YjA entry)_ _ _ _ _ _(Ya1 s(YjA entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(Yn _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data
(conj(Yn _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End QaVw.

Module QaTX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QhC Qb9 QY QU QMa QbeY Qac Qcca QIz QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YaDw(s en:S)anchor:
Yl en=Yl s ->YarK en ->Yu0 s anchor ->Yu0 en anchor.
Proof.
intros Frame(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & _ & _ & sp & fp &
_ & _ & _ & Cm & _ & _ & _ & _ & Ms & Fs & Room & Sp & Fp)
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & cm & ca & sender & _ & _ &
T & J & Floor & _ & Addr & New & Sent & Read & _ & _ & _ & Ptr & _).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite <-G,Sp in Ptr;injection Ptr as <-.
destruct(Ync s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te & Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold Yj;rewrite W;exact Addr.
- unfold Yj;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(Yb2 s en _ _ _ _ _ _(Ya1 s en bs tx anchor fence first Frame)R).
Qed.
End QaTX.

Module QbPG.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaDC QcaI Qgg QT QU QMa QaCr QaK Qap Qaj Qj9 Qsb QQ QaVw Qab Qai QBe QJ Qac Qaa QN QG QQG Qaw.
Import QFO QAZ QbeY.
Import QxF.
Import QIz Qald QaTX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdpF(a caller:S) :=
exists b w,reached Yz a(nonce_tail false)b /\reached Yz a Yhr w /\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\
(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).

Import QY.
Definition Ye1t(track:bool) (watch:option(word 64)) (a u:S)ev rec :=
exists msg caller last rv,Yfir watch a caller /\(track=true ->Yj caller ev 112=Yj a ev 112) /\
reached Yz a YfJ caller /\YVe caller ev rec msg(n2w 2) /\
YdpF a caller /\(forall anchor,YaQP a u anchor ->Yu0 caller anchor) /\
YarK caller /\Y7 caller /\qbb a ev rec caller /\Yh3 caller ev /\
evaluate(YfJ,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last /\
exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry /\
Ya entry(strlit "msg")msg /\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller /\
evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached Yz a Ymh ready /\Yl ready=Yl opened /\
YiE ready(strlit "csnap"::Yfw) /\locals ready=locals caller /\
evaluate(Ymh,ready)=(Some(panSem.Return rv),last).

Definition YkNK := Ye1t false None.

Theorem YdSO track watch input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->YdSS track watch a u ev rec ->Ye1t track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap(w & mid & Tracked & Slot & Rd & Iw & Fits & Index & Tagged & (b & Rb & Fb) & Call & End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(Yb4B w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)
as(msg & en & z & caller & last & rv & Same & Seed & Kind0 & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:Yh3 en ev)by(change(Yh3(Yl en)ev);rewrite Frame;exact Fits).
destruct(proj1(YbtL en)Seed)as(orig & Initial).
pose proof(YeEn orig input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Visit Initial Kind0 Names(YgC a w en ev rec Frame Iw)Pre Fit)as(ForOrig & Room & _).
pose proof(proj2(YbtL caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:Yasx en).
{ destruct Seed as(bs & pl & rows & n & bo & arr & tx & log & builder & m & fence & first & cm & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(YbsQ input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Base(YgC a w en ev rec Frame Iw)Pre)as(Iz & Keep).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite DRun).
assert(Origin:YdpF a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp &
_ & _ & _ & _ & _ & _ & _ & _ & _ & Fp & _ & _ & FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,YaQP a u anchor ->Yu0 caller anchor).
{ intros anchor H.
pose proof(YaDw w en anchor Frame Seed(Tagged anchor H))as StartRows.
exact(proj1(YeEn anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names(YgC a w en ev rec Frame Iw)Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row & Saved).
pose proof(YaDw w en anchor Frame Seed Row)as StartRows.
destruct(YeEn anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names(YgC a w en ev rec Frame Iw)Pre Fit)as(Final & _ & WordKeep).
split;[exact Final|rewrite WordKeep;unfold Yj;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(Yj(Yl en)ev 112=Yj a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(YVL input ctxt s0 k lower _ a caller D U P Root Visit Time)
(conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C & _ & _ & Cm & Kind).
destruct(YdpE _ _ _ _ _ _ C Cm Kind Visit RunO)
as(entry & opened & frame & ready & Ro & Msg & K & F & E & Rr & Fr & L & Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold YiE,Ya;rewrite L;exact Keys.
Qed.

Definition YkOj := YdSO false None.
End QbPG.

Module QbY7.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw6 QY Qgg QT Qa2 QU QcW QaK Qap Qj9 QQ Qab QBe QJ Qac Qag Qmh QbPG QN QkW QQG Qaw.
Import QbeY.
Import QxF.
Import QIz Qald.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QY.
Import QaCr.
Definition YgU8(track:bool) (watch:option(word 64)) (a u:S)ev rec :=
exists msg caller last rv,Yfir watch a caller /\(track=true ->Yj caller ev 112=Yj a ev 112) /\
reached Yz a YfJ caller /\YVe caller ev rec msg(n2w 2) /\
YdpF a caller /\(forall anchor,YaQP a u anchor ->Yu0 caller anchor) /\
YarK caller /\Y7 caller /\qbb a ev rec caller /\Yh3 caller ev /\
evaluate(YfJ,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last /\
exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry /\
Ya entry(strlit "msg")msg /\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller /\
evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached Yz a Ymh ready /\Yl ready=Yl opened /\
YiE ready(strlit "csnap"::Yfw) /\locals ready=locals caller /\
evaluate(Ymh,ready)=(Some(panSem.Return rv),last) /\
exists sp child cr mark mark2 entry0 final out,
FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec /\
frame=ValWord child /\YG child /\w2n child+280<=w2n sp /\
FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\
Ya ready(strlit "child_mark")mark /\Ya ready(strlit "child_mem_mark")mark2 /\
reached Yz a(Yh guestFn_frame_start)entry0 /\mapped entry0 /\
globals entry0=globals opened /\(forall addr,~YHY cr addr ->memory entry0 addr=memory opened addr) /\
Yiq entry0 cr ev rec(n2w 2)msg /\
Yj entry0 cr 48=panSem.Word mark /\Yj entry0 cr 56=panSem.Word mark2 /\
evaluate(Yh guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\
Yx u=Yx final.

Theorem YdSC track watch(a u:S)ev rec:
mapped a ->YG ev ->w2n rec+104<=w2n ev ->Ye1t track watch a u ev rec ->YgU8 track watch a u ev rec.
Proof.
intros Ma Fe Gap(msg & caller & last & rv & Tracked & Slot & Visit & Bind & Origin & Tagged & Launch & Arena & Q & Room & Run & Exit &
en & opened & frame & ready & Ro & M & K & F & Open & After & AF & Scalars & L & Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C & Ev & Prev & _).
destruct Arena as(hp & fp & sp & (_ & Fe0 & Se0) & _ & _ & Floor & Low & _).
destruct(YeK caller ev rec(proj1(proj1 Q)))as(top & H & _ & Le).
rewrite Se0 in H;injection H as <-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite <-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(Y3q en opened ev fp sp frame(proj1 Me)Ev Fe0 Se0 Floor Low ltac:(lia)Fe Open)as(child & -> & Fr & End & _).
destruct(Y09 en opened ev rec(n2w 2)msg _(proj1 Me)Ev Prev K M Open)
as(c & cr & [= <-] & _ & Cur & OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:Yiq ready cr ev rec(n2w 2)msg)by(change(Yiq(Yl ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark & W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2 & W2).
destruct(Yc6b Yz a ready last cr ev rec(n2w 2)msg mark mark2 rv
After(path_mapped _ _ _ _ Ma After)CurR Lready W1 W2 Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Keep & Link & A & B & Body & Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(Yx(Yl u)=Yx final);rewrite Exit;exact Fin.
Qed.

Definition YkL0 := YdSC false None.
End QbY7.

Module QcLs.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qcli.
Import QhC QakG QeD QAs QY QU Qvz QbeY QN Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YijF(s en:S)msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj en msg off=Yj s msg off) ->
Ya s(strlit "cm")msg ->YarK s ->
YbwZ en msg /\exists key,YlB6 en msg key.
Proof.
intros Frame J Cells Cm(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & m & recipient & sender & sp & fp &
(R & Ix & Fld & Links) & Log & Mark & Name & Recv & B & Send & A & _).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as <-.
pose proof(YrL s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yb2 s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxg s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(Yb2 s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(Yxg s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient(or_intror B)))))).
Qed.
End QcLs.

Module QcLt.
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
Import alignment.
Import SourceSemantics Parameters.
Import ListNotations.
Import Qbup Qcbu QFO Qa8C QY QU QAZ QaK QZ Qap QaE QbQ QBe QJ QaW Qac QbA QbPG Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YifQ(start d t s last:S)ev(rec:word 64)child cr sp fp rv lower:
reached QG.entry_call start Yz d ->
evaluate(Yz,d)=(None,t) ->lower<=clock t ->
reached Yz d YfJ s ->
evaluate(YfJ,s)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->
YdpF d s ->YG ev ->w2n rec+104<=w2n ev ->Yab s ev ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
Yj t cr 48=panSem.Word sp ->Yj t cr 56=panSem.Word fp ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
Ya7X t child cr ->YauP start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit(b & w & Rb & Rw & Fbw & W & Names)Fr Gap
(p & Ptr & Base & Len & Fit)Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as <-.
unfold Ya in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as <-.
assert(Cut:forall q y,reached Yz d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(YaN _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists(nonce_tail false),b,YfJ,s,last,rv.
pose proof(YaN _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj(or_intror eq_refl)(conj Rb(conj(N.le_trans _ _ _ Time(Cut _ _ Rb))
(conj(or_intror eq_refl)(conj Visit(conj Call(conj(N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last)_)))))))).
assert(Mark:Y8(memory t)cr 56=fp)by(change(theWord(Yj t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory s)ev i).
{ intros i Bound;unfold Y8;rewrite Upper;[reflexivity|].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YbPa;rewrite !Fields by lia;auto.
- split.
+ refine(Yc4E start d t t cr _ _ _(reached_root _ _)Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists Yhr,w,Yabv;refine(conj(Yn _ _ _ _ _ _ Root Rw)(conj _(conj(Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+ intros c A;pose proof(proj1(proj1 Ready))as B;unfold YD in A,B;rewrite B in A;now injection A as <-.
Qed.
End QcLt.

Module Qb4D.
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
Import alignment.
Import SourceSemantics Parameters.
Import ListNotations.
Import QVc QbpU Qax5 QakG QY QT Qah Qa2 QU QcLs Qgw Qia QcK QcW QaK QZ QafM QbF Qap Qko Qbg QaE QbQ Qaj QbK Qj9 QQ QbZ QiP QgB QyW QoL Qab Qai QBe QJ Qov QbY7 QiX Qj4 Qaa QN QG Qet QxG Qad Qaw.
Import QhC QcLt Qa8C Qbup Qac Qag.
Import QxF QbDM Qcli Qcca QIz Qald Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YdpL track watch input ctxt s0 k lower(d t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Yz d ->
mapped d ->YG ev ->w2n rec+104<=w2n ev ->
YC QG.entry_call(set_clock k s0)lower ->
YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(Yz,d)=(None,t) ->YgU8 track watch d t ev rec ->
(track=true ->Yj t ev 112=Yj d ev 112) /\
(forall anchor,watch=Some anchor ->Yj t anchor 32=Yj d anchor 32) /\
YauP(set_clock k s0)d t ev lower /\YdV d t ev rec /\
(exists caller,reached Yz d YfJ caller /\qbb d ev rec caller /\Yh3 caller ev /\
(forall i,i<280 ->Yj t ev i=Yj caller ev i)) /\
YcjS d t /\exists child cr msg,YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YG child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
Yiq t cr ev rec(n2w 2)msg /\Yab t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run
(msg & s & last & rv & Tracked & Slot & Visit & (Cs & Ev & Old & Cm & _) & Origin & Tagged & Launch & Arena & Q & Fits & Call & Exit &
en & opened & frame & ready & Ro & M & K & F & Open & After & AF & Scalars & L & Resumed &
sp & child & cr & mark & mark2 & entry & final & out & Sp & Le & -> & Fr & End & Cur & W1 & W2 &
LocalStart & Men & Gentry & Keep & Link & Cell48 & Cell56 & Body & Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & _ & _ & top & _ &
_ & _ & _ & Name & _ & _ & _ & _ & _ & _ & Size & Sc & _).
unfold Ya in Name;rewrite Cm in Name;injection Name as <-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp & fp & st & (Hp & Fp & St) & Ord).
rewrite Sp in St;injection St as <-.
pose proof Ord as(_ & Limit & Floor & Low & _).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen;auto).
pose proof P as(_ & Fe & Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:YpE en)by(exists rec;now rewrite Gen).
assert(Em:Ybd en).
{ destruct Q as((((_ & _ & Emp & _) & _) & _) & _);unfold Ybd;rewrite Gen;exact Emp. }
pose proof(YFz en opened ev msg fp msg _(ValWord child)Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)Open)as CodeRoom.
pose proof(YFR en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YSh en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Post)
as(cc & cr0 & [= <-] & Act & Cur0 & Bottom & Gap & Placed & _).
rewrite Cur in Cur0;injection Cur0 as <-.
destruct(YRU en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom(Ybo en msg 40)(Ybo en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(YTy en opened ev(n2w 2)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off & Off & ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj s msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Ev':YD entry child)by(unfold YD;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(Registered:forall key,List.In key Yxv ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(Yao key _ C(Yh guestFn_frame_open,en) (proj1 Me)H _ _ Open);exact(f_equal(fun g=>FLOOKUP g key)Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
* exact Hp.
* unfold Yo;rewrite Gentry;exact Ho.
* exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
* exact(conj(N.le_refl _)Limit).
* exact(Registered _(or_intror(or_introl eq_refl))).
* exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
* now rewrite(proj2 Men),(proj2 Ms).
* rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
* intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i & I & ->);rewrite Yq in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbD _ _(Ybw _ 10)_ Check en opened _(proj1 Me)Open),Gen;reflexivity. }
pose proof(YijF s entry msg hp TableFrame Journal(fun i I=>Fields i ltac:(lia))Cm Launch)as Seeds.
destruct Seeds as(Rows & key & Seed).
assert(Paid:YxK entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(YagO en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3)Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5)Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(YtZ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YajI en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(YaJL input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef & CurF & Watch & _ & Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite Yq in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,Yu0 s anchor ->
(exists bs tx fence first,Yb4 t bs tx anchor fence first key) /\Yj t anchor 32=Yj s anchor 32).
{ intros anchor AtLaunch.
pose proof(Yjpw s msg anchor Cm AtLaunch)as StartRows.
pose proof(YkyJ s entry msg anchor hp TableFrame Journal(fun i I=>Fields i ltac:(lia))StartRows)as RowsAtEntry.
pose proof(Ykze input ctxt s0 k lower d t entry final child cr msg key out anchor
D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr
(proj1(proj2 Paid)) (proj2(proj2 Paid))RowsAtEntry(proj1 Seed)Body Final)as(Key & WordKeep).
split;[exact Key|exact(eq_trans WordKeep(YkyI s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row & Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YeMC input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out
D Init(Yn _ _ _ _ _ _ Root Ro)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))
Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybo en msg 120)CodeRoom Open Gentry Keep
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr(or_intror Paid)U Pairs(N.le_trans _ _ _ Time Cl)Body)as Bank.
unfold Ya in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & saved &
_ & _ & _ & _ & _ & _ & _ & _ & _ & Mk & _ & _ & Fm).
unfold Ya in Mk;rewrite W2 in Mk;injection Mk as <-.
refine(YifQ _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0
(proj2 Q)Fm W1 W2 _ _ _ Upper(Yb74 final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y2L child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell48.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y2L child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold YD;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y2L child cr cr 16 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(Yj t child 112=panSem.Word msg).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y2L child cr cr 40 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+ unfold Yj;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,Yq in High by lia;lia].
+ split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor(Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold YD;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y2L child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yiq;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- destruct(YbZs en opened ev(n2w 2)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
assert(Buf:Yab entry child).
{ refine(Yio opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold Ymm in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yej final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(Yc1c input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
End Qb4D.

Module QaqW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qa8H QbL Qkh QaKI QPY QUL QhC QzY QRK QeD Qb9 QeH QT QU QbnS Qke Qbr5 Qa9W QbDL QbY5 QbAf Qarq Qan QaK QZ Qap QaE Qvz Qhk QvG QQ QbZ Qa6 Qbp Qab QFb Q8P Qai QJ Qald Qaa QN QdY QG Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Opaque evaluate Yi dispatcher guestAst.

Import extra.

Import ListNotations.

Definition YaUK msg(d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,
w2n YF<=w2n bs /\YdG s bs pl rows n bo arr tx log builder msg fence first /\
Yb4 s bs tx msg fence first ca /\Ya s(strlit "contract_address")ca /\
Yah bs tx /\YG ev /\YD s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma YdP7 msg(d s t:S)ev:
YaUK msg d s ->YD s ev ->gas_step s t ev ->YXG s t ->YaUK msg d t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J)Act(G & D & B & W)Names.
unfold YD in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:Y57 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YAN s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YQl s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+ unfold YD;rewrite G;exact Act.
+ rewrite G;exact Sp.
+ unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+ exact(Yk7 bs tx msg fence first s t sender Pass Key).

+ pose proof(proj1 I)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct I as(R & Reads & Fields & Links).
refine(YrL s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma YdP1 msg input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YaUK msg d s ->
QJ.entry_call s(strlit "is_account_alive")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
YaUK msg d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(YbEK input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(Yb2 en z bs tx msg fence first ca Pass
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfh z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb2 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YD z ev);unfold YD.
rewrite(Y3F en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Yk7 bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya1 z q _ _ _ _ _ eq_refl X(Pass X(Ya1 s en _ _ _ _ _ eq_refl X R))).
- refine(Yeb z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yf9c input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr
(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma YgOu msg input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YaUK msg d s ->
QJ.entry_call s(strlit "account_deployable")QUL.Ynr b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,YG1(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yck1 input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
pose proof(YenJ input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb2 s en bs tx msg fence first ca Enter Created)
(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yeb s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qkh.YeG s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yeb z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YQl s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Yk7 bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem Ya70 msg input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped en ->reached Yby en branch t ->(branch=gc_col \/branch=YcN) ->
(forall w s,reached Yby en Ygs w ->evaluate(Ys4,w)=(None,s) ->YaUK msg a s) ->
exists child,YG1 t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yb4o en t branch(proj1 M)At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Y9y,Yae2 in E,Path.
destruct(Qarq.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YP _ _ _ _ Warm Mw)as Ms.
destruct(Yan5 _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YdP1 msg input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YP _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(Yctm ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(YdP7 msg a q x ev Post Active Gas Names)as X.
unfold YFg in PathX,Reach.
destruct(Yan5 _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qarq.YTA _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YgOu msg input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QaqW.

Module Qap5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qi7 QbL QZi QUL QhC Q2R QbzG QaE6 QeD Qb9 Qkg QY QT QU Qke QaY6 Q7d QQC Qcwf Qa5R Qbp0 Qbcr QAZ QaiJ QbPy QacO QmD Qiu Qan QcK QaK QZ Qap QTN QFC QaE Qaj Qvz Qhk Qj9 QvG QsK QQ QbZ Qa6 Qab QFb Q3P QXQ Q8P Qai Qbq QJ Qac Qag Qald QaqW QbA Qaa QN QdY QG Qad Qbo Qv7 Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Definition YakW msg(a s:S)ev:=exists bs pl rows n bo arr tx log builder fence first ca,
YG ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152 /\Yjr s msg 152 /\
Ya s(strlit "contract_address")ca /\Yb4 s bs tx msg fence first ca /\
YdG s bs pl rows n bo arr tx log builder msg fence first /\w2n YF<=w2n bs /\Yah bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
Ya s(strlit "sender_address")sender /\Ycv bs tx msg fence first s sender /\
Ybu s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma YaxQ msg(a s t:S)ev:mapped s ->YakW msg a s ev ->
evaluate(Ys4,s)=(None,t) ->YaUK msg a t.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & Fields & J)Run.
destruct(Y5h s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(Y92 s t ev(Y8(memory s)ev 168)ca M K Ev
(conj(Yca s ev 168 M Fr ltac:(lia)eq_refl)(Ybo s ev 168))Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(YfLo s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(conj(Yk7 bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YD;rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YUD en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.

Theorem YaYN input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped h ->YIz a h ev bs tx msg fence first ->reached Yby h Ygs w ->
YamA w ev /\
(forall ca,Ya h(strlit "contract_address")ca ->Yb4 h bs tx msg fence first ca ->
Yjr h msg 152 ->YakW msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & J)Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:YFw true x tx addr).
{ destruct(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL x bs tx addr(proj2(proj2 Ix))(YazL x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfh x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Yk7 bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(YafC input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(Yfh z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(YbW8 w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Yjr w msg 152).
{ apply(Y2w z w msg Frame);apply Linked;apply(Y2w x c msg eq_refl).
refine(YbA0 h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(Ysn c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YD x ev);unfold YD;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yazk YbA7 warming_closed Yby warming_spine h w Ygs(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YaiX(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb2 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb2 c z bs tx msg fence first ca Move
(Yb2 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YQl h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YJO c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+ split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
* unfold Ya;rewrite LocalSender;exact KeyAt.
* refine(Yk7 bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)).
* assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm & Reads & Fields & Links).
pose proof(YrL h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yeb z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(YbIg input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YXk input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YHS input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Definition Ykzb(a u:S)msg :=
forall(second:bool)e h ev rec w last,
reached Yz a(Ye1 second)e ->Yl e=Yl a ->
reached(Ye1 second)e YcN h ->qbb a ev rec h ->
reached YcN h Yhr w ->
evaluate(YcN,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
Yl u=Yl last ->
forall en,reached(Ye1 second)e Yby en ->reached Yby en YcN h ->
exists owner bs tx fence first ca,YIz a en owner bs tx msg fence first /\
Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152.

Theorem Ykym input ctxt s0 k lower(a u:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Ykzb a u msg ->YaQP a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
change(reached(Ye1 second)e YcN h)in AtH.
destruct(YaVP second e h(proj1 Me)AtH)as(en & Entry & Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(Yn _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)
as(owner & bs & tx & fence & first & ca & Tables & Addr & K & Link).
assert(Warm:forall b s,reached Yby en Ygs b ->evaluate(Ys4,b)=(None,s) ->YaUK msg a s).
{ intros b s Hit Body.
pose proof(proj2(YaYN input ctxt s0 k lower a u en b owner bs tx msg fence first
D U P Site Gc Run Low Men Tables Hit)ca Addr K Link)as Index.
exact(YaxQ msg a b s owner(path_mapped _ _ _ _ Men Hit)Index Body). }
destruct(Ya70 msg input ctxt s0 k lower a u en h YcN D U P Site Gc Run Low Men Path
(or_intror eq_refl)Warm)as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold YD in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact Contract.
Qed.
End Qap5.

Module QaKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qi7 QaLU QJ3 QbOS QT QU Qan Qaj Qnl Qhk QQ QbZ Qab Qai QJ Qnu Qaa Qbf QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition Yabm {F}(s:state 64 F)bs tx key:=
YcL bs key \/
(YeR s tx 8 20 key /\YeR s bs 72 20 key).

Theorem YeXA input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,Yabm s bs tx key ->Ya s(strlit "addr")key ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
YFx bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:YdQ s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Yog s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(YfL s bs tx key(proj2(proj2 Ix))L)as(Tx & Bl).
exact(YaSV input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(YFx bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(Yahk bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y0d bs pl rows n bo arr tx log builder msg fence first s u v A
(Yahk bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y0d bs pl rows n bo arr tx log builder msg fence first s u v A
(Ybjx bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Y0d bs pl rows n bo arr tx log builder msg fence first s en last A
(YdEL input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key
(Ynf s en tx 8 20 key Fr TxKey)
(Ynf s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QaKP.

Module Qb4E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaLU QyJ QaE4 QeD QR9 Qxq Qcj QY QT QU Qm7 Qb8 Qan QaK Qap QaE Qgx QbQ Qhk QaV Qte QsK QKZ QQ Qab Q5G QaeA Q3P Qai Qao QJ Qac QaKP Qnu Qaa QaG QN QG Qam Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yc4s input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YF<=w2n bs ->YdG x bs pl rows n bo arr tx log builder msg fence first ->
(Yabm x bs tx key \/ YdQ x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yh2 x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(YfL en bs tx key(proj2(proj2 Ien))
(YCQ x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx & Bl).
exact(proj1(proj2(YaSV input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Tx Bl Arg(proj1 Ien)))). }
assert(Q:Yabm en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(Ynf x en _ _ _ _ eq_refl Tx)(Ynf x en _ _ _ _ eq_refl Bl)). }
destruct(YeXA input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien)as(_ & Kept & _).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yhw(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma Yk6T input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YF<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
reached(Yey op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdG x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm /\ YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(YaRB op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(Yc4s input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix
(or_introl(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.

Lemma Yj4B input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
sender_site site=true ->YJ site(strlit "get_account")args ->
forall x p ls rt r z,reached(Yey op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(YrB a u e x z YbU _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(Yk6T input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKb op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a x addr Reg Key)).
Qed.
End Qb4E.

Module QcLu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLy Qbgm QeD QT QaRj Qbiy QaKl Qan QaK Qap QbY QUu Qbr QsK QQ Qa6 Qab QFb QbHr Q3P Q8P Qai QJ QavC QaCR QUk Qb4E Qaa QN QG Qv7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yii1 input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
mapped e ->YG ev ->w2n rec+104<=w2n ev ->w2n YF<=w2n bs ->Yah bs tx ->
YbY e Yc3 Yc2 YF ->
QaKl.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->
launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yahh e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(YcM6 msg 32 start e pre e d ev rec r(or_intror(YaJP e msg Msg))C Root M Fr Gap _
(Yelw e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live & Slot0)Enter Body Fl.
destruct Seed as(I & (Idx & Target) & _).
split.
- refine(proj1(YcxB input ctxt s0 k lower a u e e ev rec YiY(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yaje start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite <-Slot0.
destruct(YrB a u e x z YiY(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
destruct(Ybdn start e x ev rec site args C Root M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YAN e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(Dom & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKb 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Yk7 bs tx msg fence first e x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(YaQI e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr & Addr & Key).
exact(Yc4s input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcLu.

Module QaNA.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeD QY QbPB QbPA Qa5R Qau Qb8 QmD Qan QaK Qap QbQ Qaj QuH Qhk QawO Qaup QbY QvG QpV QQ Qab Qai QJ Qac Qag Qald Qap5 Qaa QN QdY QG Qeu Qng QaT Qaw QLy Qke Q7d QhC QU Qbr QcLu QaCR Qv7.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma Yad1 input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yab a ev ->Y7 a ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->
Yjr a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
forall d e,reached Yz a(Ye1 d)e ->Yl e=Yl a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:YbY e Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeb a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(Yii1 input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(YcSk input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YcSm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfh a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfS bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix & Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y2w a e msg Ea Init))))].
Qed.

Lemma YgOz input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->Yab a ev ->Y7 a ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->
Yjr a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
YaQP a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(Ykym input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea)en AtG)as(Seed & ca & Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End QaNA.

Module Qao4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QhC QEr QU Qke Q7d QAZ Qb8 QmD QaK QaE QQ Qab Qai QJ Qald QaqW QIz Qap5 Qaa QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YaYM input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
reached Yby en YcN h ->Yaw h ev rec ->
reached YcN h Yhr w ->evaluate(YcN,h)=(r,t) ->Yp7 r ->
Yu0 w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached Yby en Ygs w ->YakW msg a w ev).
{ intros w0 At;exact(proj2(YaYN input ctxt s0 k lower a u en w0 ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcN) ->
exists child,YG1 h child msg).
{ intros branch h0 At Kind;refine(Ya70 msg input ctxt s0 k lower a u en h0 branch
D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YaxQ msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child & Packet).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Named & _).
pose proof(proj1(proj1 Stack))as Active.
unfold YD in Named,Active;rewrite Active in Named;injection Named as <-.
exact(YfZw msg input ctxt s0 k lower a u h w t ev rec r D U P Site
(Yn _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow).
Qed.
End Qao4.

Module Qc6B.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QbL Qbe QUL QhC Qb9 QbOS QY QT QU Qke QbeX QajZ QacO Qm7 QaK Qap Qbu QvG QsK QQ Qab Qai QjK Qao QJ Qaj0 Qap5 Qis Qe4 Qnu Qi8 Qaa QUA QN Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YgOK msg(a s:S)ev:
YakW msg a s ev ->YaAw s ev.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9(split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.

Lemma YifA msg input ctxt s0 k lower(a u s o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->YakW msg a s ev ->
YJ site(strlit "is_account_alive")args ->
Yha(before_mark gc_m2 Ygs)s(YYl msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0 & Slot)Enter Body Fl.
split;[exact(YeoE input ctxt s0 k lower a u s o ev rec gc_m2 Ygs site args
D U P Site R DRun Low M Fr Gap Here(YbWX s ev M(YgOK msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite <-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(Yg5 _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(YaxQ msg a s w ev M Seed Warm)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & child & sp & Floor & Ix & Created & K & _).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yhw(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(Yfh w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb2 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YkJ en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx & Bl).
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
cbn[Yh body guestFn_is_account_alive]in V,Body.
destruct(YeE _ _ _ _ _ _ _ _ _ _ V Body)
as(values & b & l & ty & val & mid & last & Eval & Lk & AtB & Read & Tail & Post & Frame & ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:Ya en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as <-.
assert(Fo:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=Yi)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(YdEL input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first
D AtB U P Read Tm Floor ca(Ynf en y _ _ _ _ eq_refl Tx)
(Ynf en y _ _ _ _ eq_refl Bl)eq_refl
(YPP en y _ _ _ _ _ _ _ _ _ _ _ _(proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(YP _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check sx last _(proj1 My)Post)as Data.
unfold Yj;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
Qed.
End Qc6B.

Module QdFR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QzH Qqi QY QT Qke QaaD QbHo QAZ Qamf Qkb Qau QaK Qap Qbu Qaj QaV Qj9 QQ QeV Qab Qai QfO Qao QJ Qas1 QcLr Qaj0 Qis Qaa QN Qa3 QG QnL.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yif1 msg input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a body h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
w2n(msg+n2w 32)%w+8<=scratchStart ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->
Yha(before_mark mark body)h(YYl msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route(Ix & Fits)Enter Body Fl.
split;[exact(YcOu input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgN mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(YwH _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YaM5 start a Yz lower site' x args Map
(Qau.Yad _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(YIp(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(YUk(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
rewrite <-Fits;unfold Yj;apply Outside;left;lia.
Qed.

Theorem Yih9 msg input ctxt s0 k lower(a u en o t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
YfJx msg 32 en o ev rec ->
(forall h,reached Yby en YcN h ->forall site args,YJ site(strlit "increment_nonce")args ->
Yha(before_mark YrQ YcN)h(YYl msg 32 h o ev rec)site(strlit "increment_nonce")args) ->
qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yaf r ->
YYl msg 32 en o ev rec t \/YcM2 msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap(or_intror Below)
(YfLk msg 32 en o ev rec Me Fr Gap(or_intror Below)t r Writers Init Run Flow)_ Flow).
intros h At site f args Name Here;unfold YRf,YNR in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(Yif1 msg input ctxt s0 k lower a u h o ev rec YrQ YcN site args D U P Site
(Yn _ _ _ _ _ _ R At)Body Low Below Fr Gap Here).
Qed.
End QdFR.

Module QdFS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QbL QaKI QUL QhC Qb9 QT Qke QaRi Qbr5 QbnT Qbxo QajZ QacO QaK Qap Qbu QvG QsK QQ QbZ QeV Qab Qai QjK Qao QJ Qc6B QaqW Qaj0 Qap5 Qis Qi8 Qaa QN Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma Yigc msg input ctxt s0 k lower(a u s o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Ygs s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->YakW msg a s ev ->
YJ site(strlit "account_deployable")args ->
Yha(before_mark gc_m2 Ygs)s(YYl msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0 & Slot)Enter Body Fl.
split;[exact(YeoD input ctxt s0 k lower a u s o ev rec gc_m2 Ygs site args
D U P Site R DRun Low M Fr Gap Here(YcjV input ctxt s0 k lower a u s ev D U P Site R DRun Low M(YgOK msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite <-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrB a u s x z gc_m2 Ygs site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUL.Ynr Y9H)w site x)in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite Y9y,Yae2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(YdP1 msg input ctxt s0 k lower a w fin b l ty val D U P
(Yn _ _ _ _ _ _ Site Hit)(YP _ _ _ _ Warm M)
(YaxQ msg a s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
pose proof Post as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & f0 & i0 & ca0 & sender0 & child & sp0 & _ & _ & _ & _ & _ & _ & Active & _).
assert(Mq:mapped q)by exact(YP _ _ _ _ Call(YP _ _ _ _ Warm M)).
destruct(Ya3H child q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(YdP7 msg a q x child Post Active G Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & owner & sp &
Floor & Ix & Created & K & Order & Owner & Ev & Sp & SpLow & _).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[QUL.Ynr extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Ya1 x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(YfN4 input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Ev Sp SpLow Floor Order Addr(Yb2 x en bs tx msg fence first ca Enter Created)
(Yfh x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QdFS.

Module QdFT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbL QZi QaE6 QeD QT Qke QaQI Qbcr Qbbd QakI QaK Qbu QsK QQ Qab QFb Q8P Qai Qao QJ Qaj0 Qb4E Qis Qaa QN Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YiiR input ctxt s0 k lower(a u h o:S)ev rec bs tx msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y3S h ev bs tx msg fence first ->
YJ site(strlit "get_account")args ->
Yha(before_mark gc_m1 Yby)h(YYl msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & _)
Here x p ls rt r z Route(Ix0 & Slot)Enter Body Fl.
split.
{ refine(Ydr8 input ctxt s0 k lower a u h o ev rec gc_m1 Yby site args
Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite <-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ybdo h x site args(proj1 M)At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(YEf ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(YrB a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
exact(Yc4s input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(YvE bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QdFT.

Module QdFU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbL QY QT Qke QacO QZ Qbu QsK QQ Qbq QjK Qao Qaj0 Qap5 Qis Qi8 QUA QN Qaq Qar Qa3 QbTl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.
Lemma creation_warm_word a(s o:S)ev rec site args msg:
mapped s ->w2n rec+104<=w2n ev ->YakW msg a s ev ->
YJ site(strlit "warm_address")args ->
Yha(before_mark gc_m2 Ygs)s(YYl msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fe & Ev & Link & Tr & K & Key & I & _)Here x p ls rt r z Route(Ix & Fits)Enter Body Fl.
split;[exact(YdpZ s o ev rec site args M Fe Gap
(YbW8 s ev bs pl rows n bo arr tx log builder msg fence first(proj1 I)Link)
Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YUb)s site x)in Route.
assert(E:x=s).
{ destruct(Yew _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x en z ex(proj1 M)Body). }
pose proof(YPP s en _ _ _ _ _ _ _ _ _ _ _ _(proj1 I)eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(Yj s msg 152=Word(Yv peer))in Slot.
assert(S168:Yj en ev 168=Word(Yv peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo & Span & Top).
assert(Away:Yat(fun c len=>c=fence /\len=w2n first-w2n fence)peer).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(YcFe en z ev hp peer addr rv fence(w2n first-w2n fence)M Ev
(conj(Yca en ev 168 M Fe ltac:(lia)eq_refl)S168)Addr(proj1(proj1 Gr _ Member))Hp Lim Body
Lo Span Top(proj1(YeZ _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QdFU.

Module Qc6C.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QhC QU Qke QaaD Q7d QAZ QakI QmD QaK Qbu QaV Qj9 QQ Qab Qai Qao QJ Qald Qc6B QdFR QdFS Qas1 QdFT QdFU QaqW Qaj0 QUk Qap5 Qis Qaa QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YfKk(en o:S)ev rec msg:=
forall branch h root,(branch=gc_col /\root=gc_col \/branch=YcN /\root=before_mark YrQ YcN) ->
reached Yby en branch h ->(exists child,YG1 h child msg) ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha root h(YYl msg 32 h o ev rec)site(strlit "increment_nonce")args.

Theorem Yi9v input ctxt s0 k lower(a u en o t:S)ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YIz a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Yb4 en bs tx msg fence first ca ->Yjr en msg 152 ->
YfKk en o ev rec msg ->
qbb o ev rec en ->evaluate(Yby,en)=(r,t) ->Yaf r ->
YYl msg 32 en o ev rec t \/YcM2 msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:Y3S en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10(split;[assumption|]);exact Aa. }
assert(Root:Yahh en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached Yby en Ygs w ->YakW msg a w ev).
{ intros w At;exact(proj2(YaYN input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcN) ->
exists child,YG1 h child msg).
{ intros branch h At Kind;refine(Ya70 msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YaxQ msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(Yih9 msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap
(YaJP en msg Root)_ _ Init Run Flow).
2:{ intros h At;exact(Nonce YcN h _(or_intror(conj eq_refl eq_refl))At(Contract _ _ At(or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
exact(YiiR input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold YNR in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At(Contract _ _ At(or_introl eq_refl))site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(Yn _ _ _ _ _ _ R At)as Rw.
unfold YL5 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap(Ready w At)Here).
+ apply bool_decide_spec in A;subst f.
exact(YifA msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
+ apply bool_decide_spec in B;subst f.
exact(Yigc msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
Qed.
End Qc6C.

Module QdFV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QbL QZi QhC QeD Qb9 QY QT Qke QKT Qa9V Qas0 QUV QAZ QaK QZ Qap Qsb QsK QQ QbZ QeV Qab Qai QJ Qald Qc6C Qaa QN Qaq QdY Qa3 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma Yihk input ctxt s0 k lower(a u en o:S)ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby en ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->
YG ev ->w2n rec+104<=w2n ev ->YfKk en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At(child & Packet)
site args Here x p ls rt r z Route(Bank & Slot)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YMU x site _ args p ls rt Here Enter)).
- exact(proj2(YrB a u h x z YrQ YcN site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya4 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(YaCC hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(YaPG h x child hit site args Mh Act L Here)as(Gas & Names & ->).
all: destruct(Yau1 h x child msg Packet Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Owner & Active & Tables & Sender & Key & J & Floor & _);
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[QZi.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjh(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(Yeb x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:QeD.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb2 x c _ _ _ _ _ _(Qb9.Ya1 x c _ _ _ _ _ eq_refl)Created));
split.
all: try solve[refine(Yb4q input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(YoF o x c ev rec eq_refl Bank));
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;
exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all: rewrite <-Slot;unfold Yj;
refine(proj1(YdAl input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time)_ _);
destruct(proj1 Tables)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & _);
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QdFV.

Module QdFW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QLy Q0F QhC QY QU Qke Q7d QWA QAZ QmD QaK Qap QCD QaV QQu Qbr Qj9 Qsb QQ Qbp Qab Qai QJ Qac QdFV Qc6C Qaj0 QaCR QUk Qaa QN QG Qk5 Qv7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition Ykyk d(e t:S)ev rec msg(r:option(result 64)):=
exists en h z w last v mid,
reached(Ye1 d)e Yby en /\reached Yby en YcN h /\
qbb e ev rec h /\Yl t=Yl z /\evaluate(YcN,h)=(mid,z) /\
reached YcN h Yhr w /\YYl msg 32 e e ev rec w /\
evaluate(Yhr,w)=(v,last) /\Yl t=Yl last /\
((v=None /\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/
(v=r /\mid=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).

Theorem YfKl input ctxt s0 k lower(a u e t:S)d ev rec r bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) ->
evaluate(Ye1 d,e)=(r,t) ->Yaf r ->
Yj t msg 32=Yj e msg 32 \/Ykyk d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YO0 e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in *.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Saved).
assert(Q:qbb e ev rec en)by exact(YoF e pre en ev rec(eq_sym Data)(conj Banks Buffer)).
assert(Msg:Yj en msg 32=Yj e msg 32).
{ unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>Yi9v input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link
(Yihk input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap)Q)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- destruct(Step _ Throw eq_refl)as[(_ & Ptr)|(h & z & v & last & res & Visit & Hbank & Zframe & Rest & Reach & (Bw & Ptr) & Test & Exit & Cases)].
+ left;unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+ right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_ & Bad)|(E & _)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:Yl post=Yl mid)by exact(QWA.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B & Ptr)|(h & z & v & last & res & Visit & Hbank & Zframe & Rest & Reach & (Bw & Ptr) & Test & Exit & Cases)].
+ left;pose proof(YgC e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(YP _ _ _ _ Call Men).
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(YSY post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls & _ & Words & Apart & _).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YatQ _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+ destruct Cases as[(-> & Eq)|(_ & err & Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r post w _ Hs Tail)as(ret & ->).
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QCD.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QdFW.

Module QdFX.
Import SourceSemantics Parameters SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhC QaHA Qks QY QT QU QMa Qcb4 QAZ Qan QaK Qap Qaj Qj9 Qsb QQ QeV QKj Qab Qai QJ Qac Qag Qaa QN QdY QG.
Import QIz QaL0 Qaq QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Ykem msg input ctxt s0 k lower(a u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a YfX s ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->
YaHQ s msg ->Ya s(strlit "kind")(n2w 2) ->
(forall m,Ya s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->
evaluate(YfX,s)=(None,z) ->Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd Body Cut M
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & T & J & Floor & Cm & Cell & K)Kind Sp Pre.
pose proof(proj1(YaJr bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Rd Body Cut M T J Floor Cm Cell K Kind(Sp m Cm)Pre))as Words.
pose proof(proj1 T)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Bound & _).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YA;rewrite Yq by lia;lia.
Qed.

Lemma Yijy msg input ctxt s0 k lower(a u w last:S)ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped w ->
Yu0 w msg ->evaluate(Yhr,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
Yj last msg 32=Yj w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & sender & sp & fp &
T & J & Floor & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _)Run.
assert(Seed:YaHQ w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Ya48 msg w last ex(proj1 Mw)Seed Run)as(s & z & (Ready & Kind & Name) & At & Frame & Pre & Data).
assert(Sp0:forall x,Ya s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold Ya in H;rewrite Name,Cm in H;injection H as <-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(Ykem msg input ctxt s0 k lower a u s z D U P Root(Yn _ _ _ _ _ _ Rd At)
Body Cut(path_mapped _ _ _ _ Mw At)Ready Kind Sp0 Pre)as Saved.
unfold Yj in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End QdFX.

Module QdFY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QLy QhC QY QT QU Qke QabB Q7d QAZ QeO Qb8 QmD QaK Qap Qgx Qaj Qbr Qj9 QQ Qbp Qab Qai QaH QJ Qac Qag Qao4 Qa5S QdFW QzO QdFX Qaj0 QaCR QUk QiU Qaa QN QG Qay QhH Qv7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition YjOD d(e t:S)ev rec msg:=
exists h z w last,reached(Ye1 d)e YcN h /\qbb e ev rec h /\Yl t=Yl z /\
evaluate(YcN,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached YcN h Yhr w /\
YYl msg 32 e e ev rec w /\evaluate(Yhr,w)=(None,last) /\Yl t=Yl last.

Lemma Yigl input ctxt s0 k lower(a u:S)op ev rec bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->
w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall(d:bool)e,op=(if d then 245 else 240) ->reached Yz a(Ye1 d)e ->
Yl e=Yl a ->YHD d e ev rec /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaU r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Ye1 d)e Yby en ->
YIz a en ev bs tx msg fence first /\
exists ca,Ya en(strlit "contract_address")ca /\Yb4 en bs tx msg fence first ca /\Yjr en msg 152) /\
(YjOD d e u ev rec msg ->Yj u msg 32=Yj a msg 32)) ->
Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Ye1 d)by(rewrite Kind;destruct d;reflexivity).
pose proof(Yis Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(YSY a ev rec _ Fe Gap Sx Below)as(_ & Hand & _).
destruct(YaQ YI Yz a)as(kk & W).
destruct(YgY a u(n2w op)kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(Yajb _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_ & Setup & Sender & Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
destruct(YfKl input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap Below Setup Sender HRun Logic.I)
as[Eq|(en & b & y & w & last & v & mid & Path & At & Bh & Ez & Hit & Bw & Start & Test & End & Cases)].
+ unfold Yj in Eq|-*;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq,
(f_equal(@memory 64 _)En:memory h=memory a);reflexivity.
+ destruct Cases as[(-> & -> & _)|(_ & _ & err & Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(Yn _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(Yaja _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(YaNh input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)
as[(((St & _) & _) & _)|((v & Bad) & _)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_ & Setup & Sender & _).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj z msg 32=Yj a msg 32).
{ change(Yj(Yl z)msg 32=Yj(Yl a)msg 32);change(Yl h=Yl a)in En;rewrite HEnd,<-En.
destruct(YfKl input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
Mh Fe Gap Below Setup Sender HRun eq_refl)
as[Eq|(en & b & y & w & last & v & mid & Path & At & Bh & Ez & Hit & Bw & (Bank & Saved) & Test & End & Cases)].
- exact Eq.
- destruct Cases as[(_ & _ & val & Bad)|(-> & -> & _)];[discriminate Bad|].
destruct(Sender en Path)as(Seed & ca & Arg & Key & Link).
pose proof(Yn _ _ _ _ _ _ AtH Path)as R.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ R At)Bw)as Visit.
pose proof(YaYM input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca
D U P Root R Call Low(path_mapped _ _ _ _ Mh Path)Gap Seed Arg Key Link At(proj1(proj1 Bh))Bw Hit
(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(Yijy msg input ctxt s0 k lower a u w last exn
D U P Root Visit Call Low(path_mapped _ _ _ _ M Visit)Rows Test)Saved). }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
pose proof(YP _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QdFY.

Module QaN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkm BBCopy Qac QdA QY Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN QNK Qc6 QbE Qa5 QQ QbZ QaQ QiT Qab Qai QaH QJ Qaa QN Qy9 QG Qay Qaw.
Import QaCr Qc6A QzO Qmp QIz Qald QbeY QAZ Qamf QbPG QbY7 Qb4D Qv7 Qj9.
Import QiD Qcj QcK Qan Qhk QeD QaNA QdFY QUk Qa15 QaG QmD Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma Yj7S input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YzN start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->
forall bs pl rows n bo arr tx log builder msg fence first,
YlD bs pl rows n bo arr tx log builder msg fence first a ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->Ybf a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YF<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena
bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(YaGn input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & Ix0 & _ & _ & _ & Fields & Rows).
pose proof(proj1 Ix0)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof(proj1 Ix)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as <-.
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybo,(proj1 Links);reflexivity. }
pose proof(YaUl a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:Yahh a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix)Floor)).
refine(Yigl input ctxt s0 k lower a u(w2n op)ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex
(YaJP a msg Root)_).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea)as((_ & Tail) & Context & Both).
split;[exact Context|].
destruct(Yad1 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup & Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h & last & w & mid & AtH & Ih & Final & Rlast & Sc & (Iw & Slot) & Call & End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e msg 32=Yj a msg 32)by(unfold Yj;now rewrite Mem).
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,YaQP a u anchor ->Yu0 w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YdH7 anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Contract:YaQP a u msg).
{ exact(YgOz input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:YdSS false(Some msg)a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as <-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YdSO false(Some msg)input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YdSC false(Some msg)a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(YdpL false(Some msg)input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
Qed.
End QaN8.

Module Qc6D.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QyJ QeH QT Qah Qb8 QTN QQ Qai QcL QJ Qag QN QkW QG Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YjSi(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.

Lemma YgzW(start s:S)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_get_account)s ->lower<=clock s ->Y7 s.
Proof.
intros M B U P Site Time.
refine(YkX YjSi start s(Yh guestFn_get_account)lower
_ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Lemma YgAN {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(Yey op,h)=(None,pre) ->
FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(Yao _ _(proj2(proj1 journal_globals_fixed)) (Yey op,h) (proj1 M)_ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.

Local Opaque evaluate guestAst Yi.

Lemma YgzX(s t pre:S)ev rec rv:
mapped s ->Y7 s ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->
Yx pre=Yx t ->Yaw pre ev rec ->w2n rec+104<=w2n ev ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M(hp & fp & sp & (_ & _ & Sp) & _)Run Data Ex Gap.
destruct(YeK pre ev rec Ex)as(p0 & Ptr & _ & Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(YJO s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as <-.
exists sp;split;[exact Sp|lia].
Qed.
End Qc6D.

Module Qc6E.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qbe QyJ QR9 QjN QT QcF0 QsK QaM QQ QbZ Qaoy Qab Qao QJ Qag QN Qam.
Open Scope N_scope.
Import ListNotations.

Lemma Yk7g op:(op=241 \/op=242) ->
exists sh args tail,prefix_target sender_site[] (Yey op)=
Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\
arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with |- context[prefix_target sender_site nil(Yey ?op)] =>
let t:=eval vm_compute in(prefix_target sender_site nil(Yey op))in
lazymatch t with Some(DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst Yi.

Lemma YgAI {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(Yey op,h)=(None,pre) ->
exists site x args ls rt rv z,
reached(Yey op)h site x /\sender_site site=true /\YJ site(strlit "get_account")args /\
QJ.entry_call x(strlit "get_account")args(Yh guestFn_get_account)ls rt /\
evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\
Yx pre=Yx z /\memaddrs pre=memaddrs z /\be pre=be z /\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(Yk7g op Op)as(sh & args & tail & Target & Read).
destruct(YcZd _ _ _ _ Target _ _ _ _(reached_root _ h)Run)as(x & last & Path & At & _ & Whole).
destruct(Yjy _ _ _ _ _ Path _ _ Whole)as(fin & Back & Frame).
rewrite Run in Back;injection Back as <-.
destruct(YgsV _ _ _ _ _ _ _ Whole)as(b & ls & rt & rv & z & next & Entry & Call & Edge & Tail & Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs & _ & Lookup & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(Ydf _(YbP 12)_ Read _ _ _(proj1 Mt)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
pose proof(reached_child _ _ _ _ _ _ At(YMU x(DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account")args _ ls rt(conj eq_refl eq_refl)Entry))as Hit.
exists(DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal(@Yx F)Frame)Data)(conj(eq_trans(f_equal(@memaddrs 64 F)Frame)D)
(conj(eq_trans(f_equal(@be 64 F)Frame)B)_))).
exact(Ya4 _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End Qc6E.

Module Qc6F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qi7 QeD QT QU QaY6 Qan Qap Qhk Qa6 QblV Q3P QXQ Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgAJ input ctxt s0 k lower(s t:S)ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YG ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
w2n YF<=w2n bs ->Ya s(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->
YWS s t ev bs tx msg fence first /\YdG t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:YFw true s tx addr).
{ destruct(YvE bs tx msg fence first s addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfL s bs tx addr(proj2(proj2 Ix))(YazL s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo & _);change(scratchStart<=w2n ev)in Lo.
exact(YHS input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D Site(proj1 Ix)addr Phase Arg Sp ltac:(lia)ltac:(lia)U P Run Time). }
destruct(YafC input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Arg Key Floor Order Run Time)as(Move & Post & Cells & _).
refine(conj(conj(conj(Cells 32 ltac:(lia))High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End Qc6F.

Module Qcwk.
Import Qb4C.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QyJ Qxq Qxl QY QT QZ Qap QbV Qgx QTs QFp Qbr Qp1 QatO QWa QpV QxX QQ QjR Qer Qab Q3J Qao QJ Qbv QaCR QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition YdKN op:=if(op=?241)%N then YRE else cc_bnd.

Lemma YgAk base off(start e y o:state 64 HostMemory.HostMemory)op ev rec r:
(op=241 \/op=242) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
YcC(Yey op)e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(Yey op,e)=(r,y) ->YaU r ->
launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yj7 YqI(effect_function(YdKN op)5)(Yey op)=true)
by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(Ygny base off start e y o _ ev rec r YbU _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/
op=241 /\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YRE f=true)in B || change(cc_bnd f=true)in B;
unfold YRE,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;
repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
-
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _(H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
-
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _(H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].

- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
- intros x p ls rt r0 z At(Ix & Slot)Enter Body Fl.
split;[exact(Ybcs _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QTs.charge_lookup Look)as ->.
rewrite <-Slot;unfold Yj.
apply(YF7(set_locals ls(dec_clock x))z ev _ YabE r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(YbJa ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End Qcwk.

Module QaW9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QeD QR9 Qxq Qcj QY QT Qb8 QaK Qap QbV QaE Qgx QbQ Qbr Qte QWa QpV QQ QjR Q5G Qccb QaB4 Qbr4 QaeA QbHr Q3P Qai Qao QJ Qbv Qac Qag QbT0 Qcwk Qaa QaG QN QG Qet Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QaCR Q2s QaV.
Definition Ybr2 {F}(e:state 64 F)op ev rec base off site f args:=
forall x p ls rt r z,reached(Yey op)e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z base off=Yj x base off.

Lemma Yceq(e o:S)op ev rec base off site f args:
YG ev ->
((base=ev /\off=112) \/(o=e /\Ybr2 e op ev rec base off site f args)) ->
Ya1D(Yey op)e o ev rec site f args ->
YcC(Yey op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr[(-> & ->)|(-> & WordKeep)]W.
- exact(Yflf _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At(Ix & Slot)Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl))
(eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.

Lemma YdKZ(o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
((base=ev /\off=112) \/(o=e /\Ybr2 e op ev rec base off site f args)) ->
YcC(Yey op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply Yceq;[exact Fr|exact Mode|]. exact(Yhnf input ctxt s0 k lower a u e o ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Ybia input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply Yceq;[exact Fr|exact Mode|]. exact(YcxB input ctxt s0 k lower a u e o ev rec YbU _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Ya9l op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(YKb op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a z addr Reg Key))))
|right No=>Ya7V _(YbvH input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> & WordKeep)].
+ exact(Yj3s o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+ intros x p ls rt r z At(Ix & Slot)Enter Run Fl.
exact(conj(Yb5I input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply Yceq;[exact Fr|exact Mode|].
exact(Ygzl o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.

Lemma YgAL base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
evaluate(Yey op,e)=(r,pre) ->YaU r ->
YPq ev base off ->
(forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
(base=ev /\off=112) \/Ybr2 e op ev rec base off site f args) ->
rjbL e ev rec pre /\Yj pre base off=Yj a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(Yei a e ev rec Data Ex)as Se.
pose proof(Yej a e ev Data Pb)as Be.
assert(Ae:Y7 e)by(unfold Y7,YaL in *;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yj e base off=Yj a base off)by(unfold Yj;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite <-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YgAk base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(Yn _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YdKZ e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.

Lemma Ya7a input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
evaluate(Yey op,e)=(r,pre) ->YaU r ->
rjbL e ev rec pre /\Yj pre ev 112=Yj a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YgAL ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow
(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QaW9.

Module Qb4F.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QeD Qxq Qcj QT Qau Qb8 QaK Qap QaE Qgx QbQ Qaj Qhk QvG Qte QsK QQ Qab Q5G QblV Qc6D QaeA Qcwa Q3P Qc6E Qc6F Qai QJ Qac QaW9 Qaa QaG QN QG Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YdKV input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
evaluate(Yey op,e)=(None,pre) ->
YWS a pre ev bs tx msg fence first /\
YdG pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YgAI op e pre Op Me Prefix)as(site & x & args & ls & rt & rv & z & At & Yes & Here & En & Run & Data & Dom & Byte & _).
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yasm input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(YrB a u e x z YbU _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz & Rp).
pose proof(Yn _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YD e ev)by(unfold YD;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(YaRB op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix
(YKb op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a x addr Reg Key)))
as(addr & Key & Arg).
set(c:=set_locals ls(dec_clock x))in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YgzW start c lower M(Yad _ _ _ D)U P Hit
(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(Ya7a input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack & _) & _) & _).
destruct(YgzX c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp & Sp & Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Yk7 bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YgAJ input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(Yfh x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass & Tz).
split.
- exact(YGF a x pre ev bs tx msg fence first(conj Keep Reg)
(YGF x c pre ev bs tx msg fence first Enter
(YGF c z pre ev bs tx msg fence first Pass(YcNo z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(Yh2 z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YgAN op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End Qb4F.

Module QUe.
Import QdY Qhk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QeD Qcj QT Qb8 Qan QaK Qap Qgx QbQ Qaj Qte QQ Qab Q3P Qb4F Qai QJ Qac Qaw8 Qaa QaG QN QG Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YaxO input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YaQJ h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YdKV input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b & p & r & n' & bo' & ar & tx' & lg & tag & m & f & j & R' & _ & Order & Linked).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct R' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts' & _).
rewrite Ts in Ts';injection Ts' as <-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(YKb 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QUe.

Module Qc6G.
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
Import QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe Qmw QpI PlacedSites QsM Qqc Qrl Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj QeV Qnv Qrz QrD QrH QsP QhS QgM QqO QrS.
Import Ql1 SiteEm Qqo Qax.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition Ylak:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f Ylak.
End Qc6G.

Module QdFZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QaF QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.
Import QAU Qbl.
Import QdC QcB Qqj Qau.



Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Q1S QDF.
Import Qxa QoX Qab Qae QaK QZ Qdy QbH QbE Qcy Qa5 Qaj QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import Qai.
Import QmV.
Import QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import ffi.
Import QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qags.
Import QagY QOw QYE Qbl QpN Qyl Qjq.
Import QxC Qcz QLE Qvf Qro.
Import QlI Qc6 Qcy.
Import QadG Qqc.
Import Qct1.
Import Qaf ProtectedGlobal.
Import QhI QbD Qdr QcE QY.
Import Qrm.
Import QnN QcW.
Import Qks QaJ Qr7 Qfb Qi3 Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ.
Import QL6 Qkr.
Import QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qs9.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import QabP.
Import QaY Q2P.
Import QPy QcHG QcHH Qya.
Import Ql1 SiteEm Qqo Qax.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag.

Import QaV.
Import Qce Qah QpY QbU Qkc.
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
Import QnG Qee Qbc.
Import Qb2i Qa0.
Import QcsN QuS Q6X QcJ QiG Qac.
Import Qd9 QdP QDK Qa3.
Import Qqk QwA Qm5.
Import QQ9 QP1.
Import QaTx QkC Qlp QaM QaC QJ Qio QSh Qdz QU Qll QhB QN.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import Qcr QcHI EndsPush Qc6G QOn Qaew Qaev Qacs QaaZ Qbw QDF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition fd_if:=match YdO with Seq a _=>a|_=>panLang.Skip end.
Definition YduT:=match YdO with Seq _ b=>b|_=>panLang.Skip end.
Definition YfXu:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YesR:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition YesQ:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:YdO=Seq fd_if YduT /\fd_if=If YfXu YesR fd_msg /\fd_msg=Seq YesQ YrJ.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push YesR=true /\ends_push YesQ=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(YaE stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjH1 {F}(x z:state 64 F)args p ls rt r a:code x=Yi ->
QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(Yeh _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
assert(Sep:YeI(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(YaT stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(YaT stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(YgH _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.

 
Lemma Yh9Z(fin m w:state 64 HostMemory.HostMemory)child rec parent prev:
YDX fin child rec parent prev ->
lreach(Yh guestFn_finish_child)fin YrJ m ->evaluate(YrJ,m)=(None,w) ->
memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38)P E.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ P))as Mm.
rewrite cc_eq in E,P.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock m=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock m)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
set(c:=set_var(strlit "actual")val(set_locals(locals m)z))in *.
destruct(evaluate(_,c))as[r' last]eqn:Body in E;injection E as -> <-.
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");Ykx 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(YjH1 m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite <-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(YeoR c last _ _ Body)as(vs2 & b2 & ls2 & rt2 & v2 & u2 & A2 & L2 & Ck2 & Run2 & ->).
assert(Cc:code c=Yi)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(YdF4 c _ b2 ls2 rt2 Cc En2)as(d & src & n & Av).
destruct(Ydvg fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd & Nb & Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(YdF6 c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL & FpH & _);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as <-;reflexivity.
Qed.

 
Theorem YivC(fin ds w:state 64 HostMemory.HostMemory)child rec parent prev:
YDX fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16 /\Yj mid parent 232=Yj fin parent 232 /\Yj mid parent 8=Yj fin parent 8) ->
lreach(Yh guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->
exists sp cap,Yj fin parent 16=panSem.Word sp /\Yj fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(YiIA fin child rec parent prev EF Cr)as(sp & cap & S & C & Room & Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_ & Fi & Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds YfXu)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(YfTJ _ fin parent sp Site(YesR,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(Ya3 _ _ _ _ E)as(m1 & Ea & Ec).
pose proof(YfTJ _ fin parent sp Site(YesQ,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold Yj in *;rewrite(Yh9Z fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QdFZ.

Module QdF0.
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
Import Qaw Qae.
Import Parameters.
Import Qdw.
Import Qjm QVC.

Import QvJ.
Import QKk QuS QqB.
Definition YfYr:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition YfYv:=Y0g(strlit "scratch_release")(YdFD(local_mark(strlit "child_mark"))).
Definition YfYg:=Y0g(strlit "frame_mem_release")(YdFD(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:YiF=Seq YfYv(Seq YfYg YfYr).
Proof. reflexivity. Qed.
End QdF0.

Module Qarw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbL QaE QJ Qaf QN QT QOC Qov Qap QZ QbV QQ ProtectedGlobal Qah QeV Qd7 Qc5 Qbe Qag QeP Qei Qfo Qh7 QtW Ql5 QRa Qdc Qce Qa3 Qao Qaa Qbv QbU Qln QaV QY QvJ.
Import panSem.
Import Qh7 QmX Qcw.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw Qbg.
Import Qv2 QR7 QQm QG7 QMn QPa QIp Qbv Qbr QaV QaE QbF QU QN QT Qaf Qab QQ Qni QdO QaD Qj8 QY QaK ProtectedGlobal QOC Qov Qao QaA Qas QbV QgR Ql5 Qln QbK Qbe Qad Qae QaI Qac Qap.
Import QP1 Qaay Q9z QNA QaL Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv Qak.
Import QcJ QaM Qag QaaQ QeV Qax Qah Qdc Qcr Qh8 Qc5 QZe QJ.
Import Qa3 Q44 Qaa Q79 Qow Qjq QaP Q43 QyI.
Import lemmas.
Import QT QN QU Qbp QdE Qit Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import extra.
Import Q9T Q7a.
Import Q8J Ql5 Qia QMn Qis.
Import QRa QpG Qnx Qeq.

Import QaaT QQv QBc QPa QvJ QBT.


Import QOn QS7 Qa3 QCz Qd9 QDK QdP Qow Qjq Qqk QwA Qm5 Qyl QBk QY QoZ Qap QaE Qao QdX Qd6 QQ Qcf QbF Qad QN QT QJ Qoj QU Qab Qaa QcJ QbA Qet Qac Qag Qdc Qah Qav Qln Qqc.
Import QoF Qcv QbP.
Import QRb Q1S QwM Qqo.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qro Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QaF QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.
Import QAU Qbl.
Import QdC QcB Qqj Qau.



Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Q1S QDF.
Import Qxa QoX Qab Qae QaK QZ Qdy QbH QbE Qcy Qa5 Qaj QrO Qsd Qah Qce Qld Qaa QaQ.
Import QbS Qcc QQK QA3 Qbh Qadt QjL QaE Qbq.
Import Qai.
Import QmV.
Import QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag.
Import QQ QEy QML QbF.

Import Qow QcW Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 Qjq QB2.
Import QagI QaV Qky QbK.
Import Qa1 Qbj Qav QY Qdu Qac Qak Qcz QaC QbN QeO Qep Qok QiT Qdi QiV Qek QJ QN QG Qox QyE Qca Qay QaH QT Qaf.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import ffi.
Import QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qags.
Import QagY QOw QYE Qbl Qyl.
Import QxC QLE Qvf Qro.
Import QlI Qc6 Qcy.
Import QadG Qqc.
Import Qct1.

Import QbD.
Import Qrm.
Import QnN.
Import Qr7 Qi3.
Import QAz QeT Qvj.
Import MessageFields.
Import QL6 Qkr.
Import Qmo.
Import QZK.
Import QdW Qdu Qs9.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import QabP.
Import Q2P.
Import QPy QcHG QcHH Qya.
Import Ql1 SiteEm Qqo.
Import Qeh Qbi Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8.

Import QaV.
Import Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QcZ QjL Qbq Qcc.
Import QnG Qee Qbc.
Import Qb2i.
Import QcsN Q6X QcJ Qac.
Import Qd9 QdP QDK.
Import Qqk QwA.
Import QQ9 QP1.
Import QaTx QkC Qlp QaM Qio QSh Qll QhB.
Import Qc2 Q4S QcN QdQ Qwi.
Import Qcr QcHI EndsPush Qc6G QOn Qaew Qaev Qacs QaaZ QDF.
Import Qoe Qa2 Qks Qgg Qb1 Qmn Qeq Qah.
Import Qaf Qyg Quv Qwn.
Import Qaa Qs6 QkV Qdc QnV Qnx Qpy Qwt QB5 Qdd Qmc QbF QqC Qcu Qax QyU QCO QB6 QCZ QgB QCh QcK Qdr Qcw ProtectedGlobal QyN.
Import Qmh QlF QjC Qj5.
Import QcE.
Import QT QN QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QhP QhD QhI QaP Qf2.
Import Qap.
Import QcW.
Import Qce.
Import QB2 Qoj QnT Qbw QbU QpY QJ Qav.
Import Qcz Qm5.
Import Q21 Qag.
Import Qaey QAF Qjq QcGu QmL Qa3.
Import QaeP QQ2 Qow Qld QZ.
Import QEU Qt1.

Import Qaw Qae.
Import Qdw.
Import Qjm QVC.

Import QvJ.
Import QKk QuS QqB.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QN QT QhQ.
Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Q8D Q51 QaBQ QZ Qfx QbN.
Import QaUW Qa7.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Import Qbby QaJ QaF QaX Qaw QhP.
Import Qfb Qat.
Import GasLimit.
Import Qak QG9 Qay QaH Qik.
Import Qah.
Import QmT QdW.
Import Qow.
Import QAF QcK QbA.
Import QdFZ QPt QdF0 QwK Qce QRb QvJ QuS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition cr_ev:=match YKA with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match YKA with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:YKA=Seq cr_ev(Seq cr_cur YdO) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\
exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true /\no_return cr_cur=true /\no_return fd_if=true /\keeps_key(strlit "ev")Yme fd_if=true /\YduT=YiF.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma Ylv4 {F}(w t:state 64 F)rv parent:
code w=Yi ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->
evaluate(YduT,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_ & _ & _ & _ & Tl);rewrite Tl,finish_arena_code in E.
destruct(Ydl _ _ _ _ _(YlT YfYv eq_refl)E)as(u & S & Next).
destruct(Ydl _ _ _ _ _(YlT YfYg eq_refl)Next)as(v & Fc & Tail).
destruct(Ycyy(strlit "scratch_release")(strlit "scratch_ptr")(YdFD(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1 & _ & G1 & M1 & _).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(Ycyy(strlit "frame_mem_release")(strlit "frame_mem_ptr")(YdFD(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2 & _ & G2 & M2 & _).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold YfYr in Tail.
destruct(Yp5 _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & value & z & Ar & Lr & Cr & Er).
assert(Lp:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_ && _)%bool in Lr;[injection Lr as <- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(Ycvx _ z parent value 16 ltac:(vm_compute;reflexivity)ltac:(discriminate)Evv Cr)as(Mz & _).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _ <-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.

 
Theorem YiKY(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:
YDX fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16 /\Yj mid parent 232=Yj fin parent 232 /\Yj mid parent 8=Yj fin parent 8) ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sp cap,Yj fin parent 16=panSem.Word sp /\Yj fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
Yj t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' & cp' & hp' & ew' & b' & sp' & cap' & fp' & _ & M & _ & Cur & _ & G0 & _).
destruct(YetF fin t rv rec parent Cur G0 Run)
as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt & Hr & Hp).
assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh & Sev & (e8 & Scur)).
destruct fh_checks as(Nev & Ncur & Nif & Kif & _).
rewrite Sh in Rest,Pmid.
destruct(Ydl cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1 & A1 & R1).
destruct(Ydl cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds & A2 & R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(Yaf4 _ _ _ _ A1)as((v1 & V1 & G1) & _).
cbn[eval]in V1;unfold Ya in Pm;rewrite Pm in V1;injection V1 as <-.
rewrite Scur in A2;destruct(Yaf4 _ _ _ _ A2)as(_ & K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(Ydl fd_if YduT ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w & Ei & Et).
destruct(YivC fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp & cap & S & C & Room & Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))
by(rewrite(Yao _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold Yj in *;rewrite Mt,(Ylv4 w u rv parent Cw Evw Et);exact Hw.
Qed.
End Qarw.

Module QC2.
Import QaL QZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxa QoX Qjy Qcz Qep QmV QG.
Import QaZ QJ Qab QQ QN QT Qa1.
Import QY Qae Qac QbH QbE Qa5 Qbj.
Import QaE QbK Qaj Qsd Qah Qce Qld.
Import Qaa QaQ Qap Qa3 Qad Qow Qjq.
Import QdX Qdd Qoc QaY QqQ Qo9 QBc.
Import QwM Qm5 QbG QIK QbQ QmL Qabk.
Import QxN QP2 QJq Qya Qu9.
Import QGv QakX Qamm Qnb Qsm.
Import QAd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import asm.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Lemma Yay0 input ctxt s0 k lower head pre site fin a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->lower+1<=clock pre ->
reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->Yal Yap pre=true ->
reached QG.entry_call start YU(dec_clock pre) ->
follows_route Yvv YU(dec_clock pre)Ylz site ->
child_run Ylz site Qcz.finish_body fin ->
w2n Yy<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start(Live & Restore & _)Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:Yl fin=Yl site)by(inversion Edge;reflexivity).
destruct(classic(YWZ(dec_clock pre)))as[Same|Dirty].
- pose proof(YbV6 _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite E;reflexivity.
- destruct(Ya4i _ site(proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+ pose proof(Ydtq mid ep(proj1 Mm)Zero Run)as Eq.
change(memory(Yl ep)a=memory(Yl mid)a);now rewrite Eq.
+ destruct(YeD input ctxt s0 k QG.entry_call YU(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child & Ev).
pose proof(Ydvt _ _ _ Route Step)as AtMid.
assert(F:YD fin child).
{ unfold YD;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yao _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yd3 _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YBQ mid child)by exact(YSe(dec_clock pre)mid child
(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
exact(proj1(proj2(Yb2Q mid ep child Mm S(YarS _ _ child Mid
(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem YYR input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory)ep en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->lower+1<=clock x ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
reached QG.entry_call start YU(dec_clock x) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
(forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a) /\
(forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(Yd3 _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(Yay0 input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+ exact(YafU _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(YafU _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(YafU _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(YaHd _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem YdcH input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->lower+1<=clock x ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
reached QG.entry_call start YU(dec_clock x) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->
scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
(((forall a,parent_watch parent prev a ->YdS(w2n a)(globals(dec_clock x))))) ->
((FLOOKUP(globals(dec_clock x))(strlit "ev")=Some(ValWord child))) ->
((FLOOKUP(globals(dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) ->
((memory(dec_clock x)rec=Word parent)) ->
((Yj(dec_clock x)rec 0=panSem.Word parent)) ->
((YG child)) ->
((YG parent)) ->
((w2n child+280<=w2n prev)) ->
((w2n prev+104<=w2n parent)) ->
((scratchStart<=w2n prev)) ->
((Yge(dec_clock x)parent)) ->
((Yj(dec_clock x)parent 144=panSem.Word rd)) ->
((Yj(dec_clock x)parent 216=panSem.Word cp)) ->
(((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) ->
((Yj(dec_clock x)parent 8=panSem.Word base)) ->
((Yj(dec_clock x)parent 16=panSem.Word sp)) ->
((Yj(dec_clock x)parent 232=panSem.Word cap)) ->
((w2n sp<w2n cap)) ->
((w2n cap<=1024)) ->
((w2n base+32*w2n cap<=w2n parent)) ->
(((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) ->
((holds(suspended_output parent rec)(memory(dec_clock x)))) ->
((Yab(dec_clock x)parent)) ->
((FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) ->
((w2n fp<=w2n prev)) ->
(((forall ds a,lreach(Yh guestFn_finish_child)en YdO ds ->memory ds=memory en ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) ->
(((forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16))) ->
(((forall ds v a,lreach(Yh guestFn_finish_child)en YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) ->
((Ypb en child)) ->
(((forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child))) ->
(((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev)))) ->
YDX en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(YYR input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(Yaso(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(YeXp(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->YdS(w2n a)(globals en))))by(intros a A;eapply Yg2M;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(Yj en rec 0=panSem.Word parent))by(unfold Yj in *;rewrite R0;exact X5).
assert(E12:(Yj en parent 144=panSem.Word rd))by(unfold Yj in *;rewrite Pk by lia;exact X12).
assert(E13:(Yj en parent 216=panSem.Word cp))by(unfold Yj in *;rewrite Pk by lia;exact X13).
assert(E18:(Yj en parent 8=panSem.Word base))by(unfold Yj in *;rewrite Pk by lia;exact X18).
assert(E19:(Yj en parent 16=panSem.Word sp))by(unfold Yj in *;rewrite Pk by lia;exact X19).
assert(E20:(Yj en parent 232=panSem.Word cap))by(unfold Yj in *;rewrite Pk by lia;exact X20).
assert(E11:(Yge en parent))by exact(YaC1(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(YdbV(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(Yab en parent))by exact(YbL5(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(YfYe input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem YcDM input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->lower<=clock fin ->reached QG.entry_call start Qcz.finish_body fin ->
YD fin child ->YG child ->Ypb fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(YaVp input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp & a & b & _ & (Ac & St & A20 & S52 & AR & SR & Ap1 & Ap2 & Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YaSm _ _ _ AR)(conj(YaSm _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L & _);lia.
Qed.
End QC2.

Module QuU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qae Qaw Qat QbL Qrr Qcw Qbz QpD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QeL QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QdO QaD Qj8 ProtectedGlobal Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qa2 Qit Qiy.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qia QMn Qis.
Import QRa QpG Qeq.

Import QaaT QQv QPa QvJ.
Import Qjt Qgb QG7.



Import QS7 QDK QBk QdX Qd6 QbF Qet Qac.
Import QoF Qcv QbP.
Import QRb.
Import QdS.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qaa Qab QbA QcK QcZ QwA ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl.
Import QmV QdC QcB Qqj Qaj Qau Qai.


Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Qld Q1S Qcz QDF.
Import ffi.
Import QT QN Qaa QJ QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qap QiV Qcc Qbl Qbh QaP Qak QaF QpN QY Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import Qah Q2P QaC.
Import Qa3 QaY.
Open Scope N_scope.

Lemma YcIl(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.

 
Lemma Yh1p {F} p(s:state 64 F)q u:lchild p s q u ->
forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(YcIl _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(evaluate(p,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite <-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _ <-;apply N.eq_le_incl;reflexivity.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,Eq in Ep.
destruct rq;[injection Ep as _ <-;apply N.le_refl|exact(evaluate_clock _ _ _ _ Ep)].
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,H,Eq in Ep.
injection Ep as _ <-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
cbv beta iota delta[ValWord]in Ep.
destruct(negb(bool_decide(w=n2w 0)))in Ep,Eq;rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,Eq in Ep.
destruct rq as[r0|];[destruct r0|];try(injection Ep as _ <-;apply N.le_refl);exact(evaluate_clock _ _ _ _ Ep).
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H2 in Ep.
destruct H3 as[-> | ->];rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- destruct H as(vs & A & L & Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(YcIl _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(YcIl _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- destruct H as(vs & A & L & Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(YcIl _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(YcIl _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite <-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _ <-;apply N.eq_le_incl;reflexivity.
Qed.

 
Theorem YaWY {F} root(s:state 64 F)q u:lreach root s q u ->
forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _ <-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(Yh1p _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End QuU.

Module Qxm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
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
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg QmV.
Import SourceSemantics.
Import QmV QdC QcB Qqj Qaj Qau Qai.

Import lemmas.
Import asm.
Import QOn QwM QRb QQv Qa3 QCz Qd9 QDK QdP Qow Qjq QuS Qqk QwA Qm5 Qyl QBk QoZ QaE Qao QdX Qd6 Qcf QbF QJ Qoj Qab Qaa QcJ QbA Qet.
Import QS7 QgW QAo Q9y QC3 QTh QKb Qcd Qar Qjo.
Import Qr1 QuB.
Import QU Qat Qay QaH QuL Qfi QQ Qb6 QmE Qgn QY.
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
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr Qa9.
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
Import Qjc.
Import Qamm QmL Qld QgW.
Import QT QN QU Qbp QdE Qit QaL Qap QaE Qiy Qek QaQ Qa1 QJ Qac.
Import QaA QcP Qbo QQ ProtectedGlobal QbU Qad Qaa.
Import QdO QfF.
Import Qak Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QdX.
Import Qbe QsM Qgb QeN QiY QjP QjF QbV Qbw Qa2 Qh9 Qjg QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qnv Qrz QrD QrH QsP QhS QqO QrS.
Import Ql1 SiteEm Qqo QrL Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt QgM Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3 QhF Qbc Qh1 Qrl Qrj QeV QaV QrQ Qae Qaw Qat QbL Qrr Qcw Qbz QpD.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ Qaf Qbw ProtectedGlobal.
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QcE QY Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QHe QUN Qkw.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qik Qdl QbD QjK Qkp.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QbC Qb5 Qbn Qbf.
Import QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import Q6D QQO.

Import Qro.
Import QGr QAC Qgb QjE Qjt.
Import Q4s.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QeL QOL Q69 Qd1 QG.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp QbF Qaf QQ Qni QdO QaD Qj8 ProtectedGlobal QaA Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import QT QN QU Qa2 Qbp QdE Qit Qap QZ QY QaE Qiy QaQ QaK Qa1 QJ Qac.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaB QpD Qbw QdP Qq9.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo Qd7.
Import Q9T Q7a.
Import Q8J Qia QMn Qis.
Import QRa QpG Qeq.

Import QaaT QQv QPa QvJ.
Import Qjt Qgb QG7.



Import QS7 QDK Qjq QBk QdX Qd6 Qcf QbF Qet Qac.
Import QoF Qcv QbP.
Import QRb.
Import QdS.


Import QaF Qav QaY Qay QaH QfZ Qkr Qa2 QaP QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qoj Qfi Qzz QacY QyE Qyl Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qj6 Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 Qow QuS QU QoZ QaE QZ Qap Qbq QY Qa3 QadS QJ QQ QT QN Qao Qaa Qab QbA QcK QcZ QwA Qah ProtectedGlobal Qce.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.

Import QbK Qak Qae.
Import Q7L QRN Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB Qdd QaW.
Import Qaey QaeP Qld Q1S Qcz QDF.
Import ffi.
Import QT QN Qaa QJ QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qap QiV Qcc Qbl Qbh QaP Qak QaF QpN QY Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import Qah Q2P QaC.
Import Qa3 QaY.
Import QuU QmL Qld QgW Qamm.
Open Scope N_scope.

 
Lemma prefix_child {F}(e sn:state 64 F):lreach(Yh guestFn_finish_child)e Yco sn ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qa3.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Yco<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Ya59 _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(Yctg _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

 
End Qxm.

Module Qccc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import QaE QJ QN QT Qap QZ QQ.
Import Qa3 Qaa QaV QY Qab Qac QG.
Import QbF QU QbK Qad Qae QbA Qow.
Import Qjq QaQ Qa1 QdX Qdd Qbj Qcy.
Import Qa5 Qep Qoc QqQ Qcz Qo9 QBc.
Import QwM Qqk QwA Qm5 QoZ Qoj Q1S.
Import Qaj Qai QbG QaZ QDF QuS QIK.
Import QbQ QmL Qabk QxN QP2 QbE Qjy.
Import Qdu Qld Qaey QaeP Qex Qdi QiV.
Import QLE QPt Qu9 QPg QlI Qc6.
Import Qya Qnb Qsm QAd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import QC2 QPt Qya QaL QZ Qxm Qbj Qa5 QbG Qcz Qaa QwM.
Theorem Ylyi input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev rd cp hp ew base sp cap fp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start Qcz.finish_body fin ->
(forall a,parent_watch parent prev a ->YdS(w2n a)(globals fin)) ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YG child ->YG parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Yge fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\
w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yab fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin YdO ds ->
memory ds=memory fin ->YD ds parent ->
(arm=Yji \/ arm=YkE) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin YrJ s ->
eval s(Ykx 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yht,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin YdO ds ->memory ds=memory fin ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yht,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
Ypb fin child ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child) ->
(forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev)) ->
YKk fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(Ydvf fin t rv Run)as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:YKk fin mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
split.
+ intros a A;pose proof(proj1(YaSG parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite <-Gsn in Oa.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Ev).
destruct(Yafz input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC
(Yac _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_ & KeepMid & _).
rewrite(KeepMid a ltac:(lia)ltac:(right;lia)),Msn;reflexivity.
+ exists ew;rewrite(Ya3o sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(YawZ sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(Yheu fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu & (ew' & Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma Yd15 input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start Qcz.finish_body fin ->
YDX fin child rec parent prev ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->YKk fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38)Run.
exact(Ylyi input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem Yfee input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start Qcz.finish_body fin ->mapped fin ->
YD fin child ->YG child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
Yj fin rec 0=panSem.Word parent ->Yj fin rec 8=panSem.Word prev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdS(w2n(rec+n2w 8)%w)(globals fin) ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(YetF fin t rv rec parent Cur P0 Run)
as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt & Hr & Hp).
assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylc(strlit "rec")Yco eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylc(strlit "parent")Yco eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL & FcH & FcA).
assert(Mid:Yj mid rec 8=panSem.Word prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':YdS(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Act).
destruct(Yafz input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo
(conj FcL(conj FcH FcA))(Yac _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_ & KeepMid & _).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply Yq;lia).
unfold Yj;rewrite(KeepMid(rec+n2w 8)%w ltac:(lia)ltac:(left;lia)),Msn;exact P8.
- pose proof(YawZ sn mid NK Pre)as ->.
unfold Yj;rewrite Msn;exact P8. }
destruct(YgUw mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev & Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem Ylx9 input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->YbM(dec_clock x)y j ->lower<=clock y ->
YG parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
Yj(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->YdS(w2n(rec+n2w 8)%w)(globals(dec_clock x)) ->
(forall mid ep en r z,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl(dec_clock x) ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
YDX en child rec parent prev /\YaVq en /\
(forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16 /\Yj mid parent 232=Yj en parent 232 /\Yj mid parent 8=Yj en parent 8)) ->
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\Ybd y /\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)) /\YD y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)) /\
exists en z rv,evaluate(Yh guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z /\
YDX en child rec parent prev /\(forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16 /\Yj mid parent 232=Yj en parent 232 /\Yj mid parent 8=Yj en parent 8) /\
(forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Ycc x)by exact(Yn _ _ _ _ _ _ H(Ycf head x Pre)).
destruct(YeF x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Yoc y)by(destruct(YeF y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(YaqA(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & Out).
assert(Ven:reached QG.entry_call start Qcz.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv & z & FRun & Fz & Cz)|(exn & z & Raised & _ & Ck)];
[|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_ & Room & _);
exact(YcQv en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF & _ & Cr8).
destruct(Yd15 input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz & (ew & Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))
by(destruct EF as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cu & _);exact Cu).
destruct(YcQm en z rec rv(proj1 Men)CurEn FRun)as(Fz3 & Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(Yay0 input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(Yay0 input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48))).
{ change(FLOOKUP(globals(Yl y))(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)));rewrite Fz4;unfold Y8;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56))).
{ change(FLOOKUP(globals(Yl y))(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)));rewrite Fz3;unfold Y8;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a)
by(intros a Ha;exact(Yay0 input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:Yj en rec 8=panSem.Word prev).
{ assert(H8:w2n Yy<=w2n(rec+n2w 8)%w)by(rewrite Yq by lia;change(w2n Yy)with scratchStart;lia).
unfold Yj;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:YdS(w2n(rec+n2w 8)%w)(globals en)).
{ unfold YdS;rewrite(YafU _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(YafU _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EvEn & _ & _ & G0en & FcEn & _).
destruct(Yfee input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz & Cuz).
assert(R5:YD y parent)by(unfold YD;change(FLOOKUP(globals(Yl y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(Yl y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(YaSG parent prev a FrP Gp A))as Up.
change(memory(Yl y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(Yay0 input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n Yy)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(Yl y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End Qccc.

Module QbT1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import asm.
Import alignment.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import ffi.
Import QG QT QN QQ Qap QY QaE.
Import QJ Qaf Qaa Qbj Qa5 Qac QU.
Import QbG Qcz Qld Qjq Qaj Qai QwM.
Import Qa3 QdX Qad Qae Qamm QmL QbV.
Import Qdd QbK Qo9 QuU Qba5 Qxm.
Import Qnb Qsm QAd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import Qxm Qaa Qld Qap.
Theorem YcDL input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,Yf1 start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Qcz.finish_body fin ->
evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
YD fin child ->YG child ->
forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(YaWY _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(YaVp input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(YSe fin sn child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
assert(NR:YBQ mid child).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YawZ sn mid Other Run)].
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(Yafz input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
(Yac _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp & a & b & _ & (Ac & St & A20 & S52 & AR & SR & Ap1 & Ap2 & Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YaSm _ _ _ AR)(conj(YaSm _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L & _);lia.
Qed.
Theorem YdcG input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r(child parent prev:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,Yf1 start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Qcz.finish_body fin ->
evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
YD fin child ->YG child ->YG parent ->w2n child+280<=w2n parent ->Yge fin parent ->
Yqx fin parent prev ->
forall sn mid,lreach(Yh guestFn_finish_child)fin Yco sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\
Yj mid parent 16=Yj fin parent 16 /\Yj mid parent 232=Yj fin parent 232 /\Yj mid parent 8=Yj fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|
exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
pose proof(Yac _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(YaWY _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Frame;exact(YN _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base & sp & cap & fp & top & C8 & C16 & C232 & Le & Cap & Lb & Fit & Tp & Fpt & Lfp & Ord & Top).
pose proof Fp as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(YcQb i I)as Small.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YawZ sn mid Other Run);unfold Yj;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(QwM.frame_offset parent i Fp Small).
assert(O:YdS(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n Yy<=w2n(parent+n2w i)%w)by(change(w2n Yy)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Ch;exact Ev).
destruct(Yafz input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
Visit Frame Child Kind Run Lmid)as(_ & Keep & _).
unfold Yj;rewrite(Keep(parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(YfK2 sn mid(w2n parent)Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]])Run)
as(fp' & sp' & Fp' & Sp' & Ord').
pose proof Fp' as Fm;rewrite(Yek2 sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as <-.
destruct Ord' as(O1 & O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(YbOM fin mid parent prev Fields Room)|].
split;[exact(YgaA input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End QbT1.

Module QaIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QaE QJ QT Qap QZ QQ Qa3.
Import Qaa QaV QY Qab Qac QG QbF.
Import QbK Qad Qae QbA Qow Qjq QaQ.
Import Qa1 QdX Qdd Qbj Qcy Qa5 Qep.
Import Qoc QqQ Qcz Qo9 QBc QwM Qm5.
Import Qaj Qai QbG QcK QaZ Qkc Qbh.
Import QIK QbQ QmL Qabk QxN QP2 QbE.
Import Qjy Qdu Qld QbS Qky Qdi QiV.
Import QlI Qc6 QGv Qah7 Qb8.
Import Qp2 QyZ Qvk Qpf Qex QdA.
Import Qarw QPy QoJ Qnb Qsm QAd.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qccc QC2 QbT1 Qya QaL QZ Qxm Qbj Qa5 QbG Qcz Qaa QwM.
Theorem YaLy input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->YbM(dec_clock x)y j ->lower<=clock y ->
YbL start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) ->
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) ->
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl(dec_clock x) ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
(((forall ds a,lreach(Yh guestFn_finish_child)en YdO ds ->memory ds=memory en ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(Yh guestFn_finish_child)en YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev)))))) ->
exists child rec parent prev rest root stack fp,
Yaw x child rec /\nested_frames root stack((child,rec)::(parent,prev)::rest) /\
spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack /\parked_banks(memory x)((parent,prev)::rest)=true /\
Yab x child /\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true /\
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\Ybd y /\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)) /\YD y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\YtW y parent prev /\Yge y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Ycc x)by exact(Yn _ _ _ _ _ _ H(Ycf head x Pre)).
destruct(YeF x On)as(w & G & Pos & Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Yoc y)by(destruct(YeF y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(YaqA(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & _).
assert(Ven:reached QG.entry_call start Qcz.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
destruct(YYR input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
pose proof Ex as((Act0 & Cur0 & _ & _) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YD in *;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YWs start en rec(proj1 M)Ven CurEn)as(kd & G16 & Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_ & FrH & _).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)
by(apply Hi;rewrite Yq by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as <-;reflexivity. }
destruct(Yal7 x child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & Ord & Ev & Cr & Mr & R8 & G0 & Fc & Fp & Gap & Gp & Sc & PlP & B & S & C & Rm & Lim & Stop & End & PBp & Fpl & Rlo' & Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->Ypb en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYR input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YcDM input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YD;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->
forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
evaluate(Yco,sn)=(None,mid) ->Ypb mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYR input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YcDL input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YD;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:YdS(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_ & _ & _ & (b9 & sp9 & c9 & fp9 & top9 & _ & _ & _ & _ & _ & _ & _ & T9 & F9 & _ & Fo9 & _)) & (bb9 & cc9 & top8 & _ & _ & T8 & Le8 & _) & _).
rewrite T9 in T8;injection T8 as <-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->
evaluate(Qcz.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(Yh guestFn_finish_child)en Yco sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Yco,sn)=(None,mid) ->
Yge mid parent /\Yqx mid parent prev /\(exists hp,Yo mid hp /\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16 /\Yj mid parent 232=Yj en parent 232 /\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(YYR input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YdcG input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YD;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(YaC1(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(Yaso(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybo x parent 144)as R144.
destruct(Ylx9 input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8
(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>
match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with
conj Mg(conj CMg IC)=>
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=YdcH input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(Yb9F en child rec parent prev EF Cr2)Cr8)end))as(W & E & R3 & R5 & R6 & Rsp & (en' & z' & rv' & FRun' & Fz' & EF' & Cr8' & Hi')).
destruct(YiKY en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0 & cap0 & S0 & C0 & Room0 & Hz).
pose proof EF' as(_ & _ & _ & _ & _ & sp1 & cap1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & C1 & _ & Lim1 & _).
rewrite C0 in C1;injection C1 as <-.
assert(HBy:exists sp',Yj y parent 16=panSem.Word sp' /\w2n sp'<=w2n(Y8(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold Yj;change(memory(Yl y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n Yy<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL & FpH & _);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yy)with scratchStart;lia. }
assert(Cx:Y8(memory x)parent 232=cap0).
{ unfold Y8;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite <-(Hi' _ H232);unfold Yj in C0;rewrite C0;reflexivity. }
rewrite Cx,Yq by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:YtW y parent prev).
{ exists base,cap,(Y8(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:Yge y parent).
{ destruct HBy as(sp' & S' & Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold YWP,YcRf in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_ & _) & ((Lo56 & Le56) & _)).
pose proof PlP as(b1 & s1 & c1 & f1 & t1 & B1 & _ & _ & _ & _ & Lb1 & _).
rewrite B in B1;injection B1 as <-.
assert(Cx:Y8(memory x)parent 232=cap)by(unfold Y8;unfold Yj in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(Y8(memory x)rec 56),(Y8(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QaIw.

Module QbHs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.


Import QJ QT Qap QQ Qa3 Qaa QaV.
Import QY Qac QG QbK Qad QbA Qow.
Import QaQ Qa1 Qbj Qcy Qa5 Qep Qoc.
Import QqQ Qcz Qo9 QwM Qm5 Qaj Qai.
Import QbG Qau QaZ QIK Qabk QxN QP2.
Import QbE Qjy Qdu Qld Qdi.
Import Qvk Qgw Qex QdA QOf Qt7.
Import Qnb Qsm QAd.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QaIw Qya QaL QZ Qxm Qbj Qa5 QbG Qcz Qaa QwM.
Theorem Yd13 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(lower+1) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->YbM(dec_clock x)y j ->lower+1<=clock y ->
YbL start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) /\
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached YU(dec_clock x)Ybv mid ->Yl mid=Yl(dec_clock x) ->
evaluate(Ygf,Ya2(dec_clock x))=(None,mid) ->evaluate(Qep.epilogue_call,mid)=(None,ep) ->
follows_route Yvv YU(dec_clock x)Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Ylz(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcz.finish_body en ->
reached QG.entry_call start Qcz.finish_body en ->Yl en=Yl ep ->
evaluate(Qcz.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->
(((forall ds a,lreach(Yh guestFn_finish_child)en YdO ds ->memory ds=memory en ->
evaluate(Yc0,ds)=(None,a) ->parent_fields ds a parent /\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(Yh guestFn_finish_child)en YdO ds ->
evaluate(Yc0,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Yc0 x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
Yiy(set_locals ls(dec_clock x))parent(Yym parent prev) /\Yuh x(Yym parent prev))))))) ->
Ycgb start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(YaLy input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:YdV x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(YkbA start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QbHs.

Module QPM.
Import Qnb QaIw QbHs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QzZ Qkh Qj2 Qho QdA QY Qgw Qia QaK Qdi Qa1 Qbj Qca Qak Qcc QbE Qa5 QaQ QiT Qai QaH QcO QJ Qlc QaLq Quk QN QG Qay Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

 
Definition YbRe {F}(x:state 64 F):=
exists child top tail p r,YaK x child top tail /\List.In(p,r)tail /\Yj x r 16=panSem.Word(n2w 2).

Lemma Yj7G input ctxt s0 k cut head x y j bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->YbM(dec_clock x)y j ->
(YbRe x ->YeG x y bs tx msg fence first) ->
YbL start y /\Ym4 bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(Yd13 input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(YaLy input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:YdV x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(YbRe x))as[Yes|No].
- exact(Yj8d bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs(Pass Yes)Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:YaK y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl & T);injection T as <- <- <-.
exact(Yo4 x y parent prev _ _ More(proj1(Ypi _ _ _ _ _ Sub))Obs). }
apply(YdLH bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite <-Tag;symmetry;apply Obs;exact(proj1(Ypi _ _ _ _ _ Sub) (p,r)I 16 ltac:(cbn;tauto)).
Qed.

Definition YgCi {F}(start head:state 64 F)cut bs tx msg fence first :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->YbM(dec_clock x)y j ->
(YbRe x ->YeG x y bs tx msg fence first) ->
YbL start y /\Ym4 bs tx msg fence first y.

Definition YgCT {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j ->YbRe x ->YeG x y bs tx msg fence first) /\
(~YbM(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
let a:=Ybj(Ya2(dec_clock x))pc in
~Yer a b ->List.In(w2n b)Yfi ->~Yl4 a(w2n b) ->
reached driver head Yz a ->
forall u,evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
YbL start y /\Ym4 bs tx msg fence first y).

Lemma Yj8L {F}(start head:state 64 F)cut bs tx msg fence first Live:
YgCi start head cut bs tx msg fence first ->
YgCT start head cut bs tx msg fence first Live ->
YdLW start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop & Dispatch).
destruct(classic(YbM(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc & b & Pc & Fetch & No & Writer & Bad & Site & u & Call & End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QPM.

Module QtC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qgj BBCall QaLk QvT Qkh QhC QY QaHw Qia QcW Qcc Qj9 QuX QbS Qlc Qbh Qjp.
Import Qnt QbDM QaR QaE.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition YeQ4 {F}(a u:state 64 F)bs tx msg fence first:=
forall ev rec tail child fresh m,
YaK a ev rec tail ->YaK u child fresh((ev,rec)::tail) ->
Yiq u fresh ev rec(n2w 2)m ->
exists key,Yj u m 32=panSem.Word key /\
w2n child+280<=w2n(m+n2w 32)%w /\Yb4 u bs tx msg fence first key.

 
Definition YeQY {F}(a u:state 64 F)bs tx msg fence first:=
forall key,YfLb a u key ->Yb4 u bs tx msg fence first key.

Lemma Yj8G {F}(a u:state 64 F)bs tx msg fence first:
YcjS a u ->YeQY a u bs tx msg fence first ->
YeQ4 a u bs tx msg fence first.
Proof.
intros(c & r & cm & key & Act & Cur & _ & _ & Slot & Addr & Above & Trace)Hold
ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E & R & _);unfold YD in Act.
rewrite E in Act;injection Act as <-.
rewrite R in Cur;injection Cur as <-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as <-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.

Lemma Yj8t(start a u:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec tail root stack:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
qbb a ev rec u \/YS7 start a a u ev rec tail lower /\YeQ4 a u bs tx msg fence first ->
YeG a u bs tx msg fence first ->
Ym4 bs tx msg fence first a ->Ym4 bs tx msg fence first u.
Proof.
intros C Nest[((Out & Obs) & _)|((Obs & _ & _ & child & fresh & kind & m & Et & Ct & _ & _ & _ & NZ & Link & _) & New)]Pass Keys.
- pose proof(proj1 Out)as(E & R & _).
exact(Yb6g bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(Ypi _ _ _ _ _ Nest))as Links.
pose proof(Yo4 a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaK u child fresh((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(Yj8c bs tx msg fence first a u ev rec tail root stack child fresh
C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_ & _ & T & Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as <-.
exact(New ev rec tail child fresh m C Next Link).
Qed.

Definition YbvV {F}(a u:state 64 F)(v:N):=
List.In v Ynv /\
((v=244 \/v=250) ->exists z,Yawu a z v /\u=set_locals(locals a)z) /\
(v=242 ->exists z,YanH a z /\u=set_locals(locals a)z) /\
(v=241 ->exists z,YanG a z /\u=set_locals(locals a)z) /\
((v=240 \/v=245) ->exists z,Y3J a z v /\u=set_locals(locals a)z).
End QtC.

Module Qgd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy QK7 Qkh Qj2 Qho QdA QuC QvU Qjf QaK Qdi Qa1 Qbj Qca Qak Qk4 QbE Qa5 QaQ QiT QaH QcO Qzr QJ Qlc QPM QN Qy9 Qay Qsq Qu4 Qju QkB.
Import QtC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma YwX v:List.In v Yfi ->
v<>86 /\v<>87 /\~List.In v YauJ /\v<>81 /\v<>82 /\v<>83 /\
v<>243 /\v<>253 /\~List.In v[55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(YauJ++[86;87;81;82;83;243;253;55;57;62;94;32])))Yfi=true)
by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v(YauJ++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite <-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.

Lemma YAn {F}(x y:state 64 F)j pc(b:word 8):
let a:=Ybj(Ya2 x)pc in
eval x(Ya7(strlit "ev")0)=Some pc ->eval a Yan=Some(ValWord(w2w b)) ->
~Yer a b ->List.In(w2n b)Yfi ->YqC x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(YwX _ Writer)as(J & Ji & Ar & LoadN & Wide & Narrow & _).
assert(Bad:Ypr(w2n b)=false).
{ destruct(Ypr _)eqn:E;[exfalso;apply No;left;exact(YaTp b E)|reflexivity]. }
assert(Code:forall v,v<256 ->eval a Yan=Some(ValWord(n2w v)) ->w2n b=v).
{ intros v Small Fv;unfold w2w in Fetch;rewrite Fv in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as B;change(dimword 8)with 256 in B.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
assert(Other:forall(c:word 8),eval a Yan=Some(ValWord(w2w c)) ->w2n b=w2n c).
{ intros c;apply Code;exact(w2n_lt c). }
split;[split;[split;[split|]|]|].
- right;split;[right;exists pc,b;tauto|].
intros(p & c & P & G & I);rewrite Pc in P;injection P as <-;apply Ar;now rewrite(Other c G).
- right;intros(p & P & G);rewrite Pc in P;injection P as <-;exact(LoadN(Code 81 ltac:(lia)G)).
- right;intros((p & P & G) & _);rewrite Pc in P;injection P as <-;exact(Narrow(Code 83 ltac:(lia)G)).
- right;intros((p & P & G) & _);rewrite Pc in P;injection P as <-;exact(Wide(Code 82 ltac:(lia)G)).
- right;intros(p & c & P & G & ev & E & Short);rewrite Pc in P;injection P as <-.
apply No;right;right;exists ev;split;[exact E|].
unfold w2w;rewrite(Other c G);exact Short.
Qed.

Import HostMemory.
Definition YMw {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/
(v=49 \/v=63) \/v=59 \/ (v=60 /\YdU a) \/ (List.In v YmA /\YdU a).
Definition Yp0(start:state 64 HostMemory.HostMemory)lower:=
dispatch_ready 71 YaD4 start lower /\
(forall byte,List.In byte YmA ->dispatch_ready byte YaPd start lower) /\
dispatch_ready 255 Yvt start lower /\
dispatch_ready 93 Yaic start lower /\
dispatch_ready 84(YZJ start)start lower /\
dispatch_ready 85(Ywo lower)start lower /\
YRS[60;59]start lower.

Definition YdLQ {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j ->YbRe x ->YeG x y bs tx msg fence first) /\
(~YbM(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
let a:=Ybj(Ya2(dec_clock x))pc in
~Yer a b ->List.In(w2n b)Yfi ->~Yl4 a(w2n b) ->
reached driver head Yz a ->
forall u,evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
((YMw a(w2n b) \/List.In(w2n b)Ynv) ->YeG a u bs tx msg fence first) /\
(~YMw a(w2n b) ->YbL start y ->
(YbvV a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YeQY a u bs tx msg fence first) /\
(~List.In(w2n b)Ynv ->Ym4 bs tx msg fence first y))).
End Qgd.

Module QbuH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import asm.
Import Qcak QY Qkw Qjf Qb8 QZ Qap QWz QaV QpV QQ QeV Qab QaCR Qb4C QN Qj3 Qajf Qaw Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YiVC {F} base0 off(s t:state 64 F)ev rec err:
mapped s ->YG ev ->YPq ev base0 off ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->
Yaw s ev rec ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->Yj t base0 off=Yj s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & _) & _).
destruct(Ybz9 s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
assert(Il:Yj last base0 off=Yj u base0 off).
{ destruct Cases as[->| ->].
- exact(YgRA base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:Y7 u)by(unfold Y7,YaL in *;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in *;rewrite Gl;exact Ar).
apply(proj2(YcDH u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj in Il|-*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YbJa ev base0 off _ Fr Loc);lia.
Qed.

Lemma YcnV {F} base0 off(s t o:state 64 F)ev rec r:
mapped s ->YG ev ->YPq ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->
evaluate(Ybm,s)=(r,t) ->Yaf r ->
(r=Some(panSem.Return(ValWord(n2w 1))) ->Yj t base0 off=Yj s base0 off) ->
Yj t base0 off=Yj s base0 off.
Proof.
intros M Fe Loc Gap((Sen & _) & _ & Aen)Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(YkFt base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(YiVC base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End QbuH.

Module QbeZ.
Import QaM.
Import QaCR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QaB QyJ Q8v QayA Qci Qxq QjN QY QT Qkw QU Qb8 Qap Qgx QCD QaV QBF QLv QFp QQu Qbr QatO Qj9 QpV QaM QQ QeV Qbp Qab QaCq QJ Qac Qag Qaj0 QVO QbuH QN Qk5 QRJ QcE.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YePz base off(e t:S)ev rec op r:
(op=241 \/op=242) ->mapped e ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall pre rr,evaluate(Yey op,e)=(rr,pre) ->YaU rr ->
rjbL e ev rec pre /\Yj pre base off=Yj e base off) ->
paid_ready e(Yaz op) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yh(Yaz op))e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->Yzd en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(Yey op,e)=(None,pre) ->
caller_path YbU tgt v(Yh(Yaz op))e ->
Yx pre=Yx v ->Yx en=Yx v ->YDt v en ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj e base off /\
(forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=Yh(Yaz op))in *.
assert(Cut:exists tgt reject pay,prefix_target YbU nil p=Some tgt /\
tgt=Seq(If YyF reject pay)QCD.after_started /\
QcE.falls_through(If YyF reject pay)=true /\
(reject=Yyd \/reject=YAF) /\(pay=cc_pay \/pay=Yum)).
{ unfold p;destruct Op as[->| ->].
- exists YQb,YAF,Yum;destruct call_cut as(C & Sh & Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YQc,Yyd,cc_pay;destruct cc_cut as(C & Sh & Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt & reject & pay & Cut0 & Sh & FT & Kr & Kp).
assert(PathCase:evaluate(Yey op,e)=(r,t) \/
exists u last,caller_path YbU tgt u p e /\reached p e tgt u /\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(YgP _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YCt _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaU r)by(destruct r;exact Fl ||contradiction).
destruct PathCase as[Early|(u & last & Path & Site & Bind)];[destruct(Prefix t r Early Flow)as((B & _) & Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre & Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:Yj u base off=Yj e base off)by(unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite <-K;unfold Yj;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If YyF reject pay,u)=(None,m) /\
evaluate(QCD.after_started,m)=(r,last)) \/
exists err,evaluate(If YyF reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaB _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_ & Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m & IfRun & TailRun)|(err & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:Yaw m ev rec ->Yj m base off=Yj u base off ->
Yj last base off=Yj u base off /\ (forall err,r=Some(Exception evm_tag err) ->Yaw t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(Yei last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
exact(proj1(YLp m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)). }
rewrite <-Same;destruct(YbI8 m ev rec base off Fe Gap St Loc)as(Cls & _ & Words & Apart & _).
exact(YatQ _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(Ygcw base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
* exact(proj1(proj1(YchM u m e ev rec Mu Fe Gap Q IfRun))).
* exact(proj1(proj1(Ychp u m e ev rec Mu Fe Gap Q IfRun))).
+ destruct(YbLI pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:Yj mid base off=Yj en base off).
{ apply(YcnV base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(Y1b _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:Yj m base off=Yj u base off).
{ unfold Yj in Keep|-*;now rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
* assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y0r m last _ Hs TailRun)as(v & ->).
split;[rewrite(QCD.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
* refine(Tail _ Km);apply(Yei mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)).
exact(proj1(proj2(YaJ3 en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ split;[exact(Ygcw base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(Yei last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
* exact(proj1(proj1(Ydmi u last e ev rec err Mu Fe Gap Q IfThrow))).
* exact(proj1(proj1(YdlC u last e ev rec err Mu Fe Gap Q IfThrow))).
+ assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl last=Yl mid).
{ destruct Kp as[->| ->];[exact(YbDP _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YboE _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en & mid & Inner & MGen & Throw & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(YcnV base off en mid e ev rec _(path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
* unfold Yj in Keep;now rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
* intros err0 _;apply(Yei mid t ev rec(f_equal(@Yx HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen & _) & _ & Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(stkbase & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(YbZP en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)).
Qed.

Definition Yj3T(e t:S)ev rec op r Op M Fe Gap :=
YePz ev 112 e t ev rec op r Op M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QbeZ.

Module Qbxr.
Import QaM Qxq Q8v.
Import QaCR QyJ QayA Qbr QpV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QeD Qcj QY QT QU QeO Qb8 QaK Qap QaWi Qgx QbQ Qaj QaV Qaof Qte QQ QbZ QeV Qbp Qab QaCq Qai QaH QJ Qac Qag QbeZ QaW9 QVO QiU Qaa QaG QN QG Qay QhH Qjh Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma Yc05 base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->paid_ready h(Yaz op)) ->
YPq ev base off ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre rr,evaluate(Yey op,h)=(rr,pre) ->YaU rr ->
rjbL h ev rec pre /\Yj pre base off=Yj a base off) ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall en mid,reached(Yh(Yaz op))h(Yh guestFn_generic_call)en ->
rjbL h ev rec en ->Yzd en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(Yey op,h)=(None,pre) ->
caller_path YbU tgt v(Yh(Yaz op))h ->
Yx pre=Yx v ->Yx en=Yx v ->YDt v en ->
Yj mid base off=Yj en base off) ->
Yj u base off=Yj a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
evaluate(Yh(Yaz op),h)=(r,t') ->Yaf r ->
Yj t' base off=Yj a base off /\
(forall err,r=Some(Exception evm_tag err) ->Yaw t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj h base off=Yj a base off)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite <-Slot.
refine(YePz base off h t' ev rec op r Test Mh Fe Gap Loc _(Ready h AtH En)Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(Yis Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(YbI8 a ev rec base off Fe Gap Sx Loc)as(_ & Hand & _).
destruct(YaQ YI Yz a)as(kk & W).
destruct(YgY a u(n2w op)kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(YaiW _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(Yj z base off=Yj a base off).
unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(YaiV _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep & St).
assert(Slot:Yj z base off=Yj a base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yei t' z ev rec MGz(St exn eq_refl))as Sz.
pose proof(YP _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.

Lemma Yj2X input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->paid_ready h(Yaz op)) ->
Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(Yc05 ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready(or_introl(conj eq_refl eq_refl))_ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(Ya7a input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(Yn _ _ _ _ _ _ AtH Inner)as At.
destruct(YcnY input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows)U P
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & _ & Parent & _).
exact Parent.
Qed.
End Qbxr.

Module Qk8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QbY6 QcLn Qcwh Qa8I QblW QsK.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH Qac Qb8 Qap.
Import QkB Qk4.
Import QbPC QaBq.
Import Qgj QbQ Qwz QuX Qcc QbS Qj9 Qau QsN QxF Qclh QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QaLk BBCall Qbu Qxq QxO Q5G Q2s.
Import QxA QaB4.
Import QsK Qbr4 QR9.
Import QbTW QbAe.
Import QbTY Qadc QyJ Qgx QaE Qhk.
Import QXQ Q3P Qaf6 QeD QY QfY.
Import QaeA QblV Qkh.

Import QlB.
 
Import Qjf Qv4 Qccb QbHr QaCq Qc6w QayA.
Import Qaa QbPD Qaw8 QdY QaM Qkg Qxi.

Definition YAs(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
Yak a bs pl rows n bo arr tx log builder msg fence first /\
Ybf a ev msg /\Ycx bs tx msg fence first x ev /\
(Yab a ev ->Y7(dec_clock x) ->
forall h pre,reached Yz a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(YaY a(n2w(w2n op))) ->
evaluate(before_mark YbU(Yh(Yaz(w2n op))),h)=(None,pre) ->
lower<=clock pre ->
YWS x pre ev bs tx msg fence first /\
Ybu pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).

Lemma Yg3C start lower:
YAs start lower ->YcAR start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.

Lemma Yk5G start lower:
mapped start ->YAs start lower ->YgzM start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mh.
refine(YWw h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold YD;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKb 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qk8.

Module QdF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhC QyJ QaE4 Q8v QR1 QeD Qr1 Qxq QY QT Qap QaE Qgx Qnl QaM QQ Qbp QJ Qag QbAg QmP QN QdY Qj3 Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YgAj {F}(h pre:state 64 F)ev root:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs /\Ybu pre bs pl rows n bo arr tx log builder root fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
exists pm addr,Yj h ev 112=panSem.Word pm /\YaaW ev(pm+n2w 32)%w /\
Yj h pm 32=panSem.Word addr /\Yj pre pm 32=panSem.Word addr /\
(YcL bs addr \/Yb4 pre bs tx root fence first addr).

Lemma Yjpx(h pre u en:S)ev op root tgt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
evaluate(Yey op,h)=(None,pre) ->
caller_path YbU tgt u(Yh(Yaz op))h ->
reached(Yh(Yaz op))h Ybm en ->
Yx pre=Yx u ->Yx en=Yx u ->YDt u en ->
YgAj h pre ev root ->YcfB en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Low & Tables & Log & Key).
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(YYh h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)
as(sender & recipient & From & To & Sender & Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D & _ & B & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,Ycv bs tx root fence first pre addr ->Ycv bs tx root fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx root fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(YbN _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+ rewrite D;exact(YbN _ _ _ _ Reach).
+ rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QdF1.

Module QaM3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QapH Qkm BBCopy Qaw8 QeD QdA Qkg QY Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN QNK Qc6 QbE Qa5 QQ QbZ QaQ QiT Qab Q3P QlB Qai QaH QJ QfY Qgd Qbxr Qxi Qaa QN Qk8 Qy9 QG Qay Qsc Qju QpW Qv4 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Import QT QU Qac QyJ QayA Qbr QpV Qgx QaCq QeD QaCR QaW9 Qbp QUk QaK.
Import QhC QdY Qnl.
Import QbV QjR Qao Qcj Qjh QaG Qte.
Definition YgA3 {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YJ site f args ->
Ybr2 h op ev rec root 32 site f args.
Definition YgAM {F}(a:state 64 F) (op:N)root:=
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre rr,evaluate(Yey op,h)=(rr,pre) ->YaU rr ->
Yj pre root 32=Yj a root 32).
Import QaWi QbAg.
Import QdF1.
Definition YePI {F}(a:state 64 F) (op:N)ev lower root:=
forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) -> lower<=clock pre ->
YgAj h pre ev root.

Definition Yj4t {F}(a:state 64 F) (op:N)ev lower root:=
YgAM a op root /\YePI a op ev lower root.

Lemma Yj4j input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Yahh a msg ->YgA3 a op ev rec msg ->YgAM a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(YgAL msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow
(or_intror(YaJP a msg Root))
(fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.

Lemma YgCK input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->YAs start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->
forall base off,((base=ev /\off=112) \/
(off=32 /\Yahh a base /\Yj4t a(w2n op)ev lower base)) ->
Yj u base off=Yj a base off.
Proof.
intros D start U P AWH(_ & _ & _ & _ & _ & _ & Lookup)GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(YaWT _ _(YanS _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ & Carry).
destruct(YaRz a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yiw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycd a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:Ycx bs tx msg fence first a ev)by exact(YfS bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(YaY a(n2w(w2n op))) ->paid_ready h(Yaz(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(YA3 _ _ _ _ _ Path)as(w & RunW & L).
rewrite Prefix in RunW;injection RunW as <-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells & Reg) & Tables & Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YWw h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YD;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKb 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(Ycd a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Yk7 bs tx msg fence first x pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> & Root & Pre & Success)].
- exact(Yj2X input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(Yc05 base 32 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready(or_intror(YaJP a base Root))_ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(Ya7a input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow))
(Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(Yn _ _ _ _ _ _ AtH Inner)as Path.
pose proof(Yn _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(YA3 _ _ _ _ _ CutPath)as(w & RunW & L).
unfold Yey in Prefix;rewrite Prefix in RunW;injection RunW as <-.
lia. }
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec
D Visit(path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien))Fr Gap(proj1(proj1 Ien))
(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Path Body Call))Call)
base Rows(Yjpx h pre v en ev(w2n op)base tgt Lop
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))Fr Ev Prefix CutPath Inner Data MGen Args
(Success h AtH En pre Prefix Time))).
Qed.
End QaM3.

Module QaN9.
Import QUe.
Import QdY Qhk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QeD Qcj QT Qb8 Qan QaK Qap Qgx QbQ Qaj Qte QQ Qab Q3P Qb4F Qai QJ Qac QaM3 Qaa QaG QN QG Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ykza input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall pre,evaluate(Yey op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
YePI a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(YaxO input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables & Journal & Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n YF)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QaN9.

Module QdF2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QR9 Qxq Qcj QY QT Qpd QU QSQ Qb8 QaK Qap QCX Qgx QaV Qte QsK QQ Qab QbTV Q2s Qai Qao QJ Qac Qag Qb4E Qaa QN QG Qam QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yj3S input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey op)e P ->
YJ site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(Yey op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->
Yj fin msg 32=Yj v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YrB a u e v fin YbU _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:YanZ site=true).
{ unfold YanZ;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity. }
destruct(YbZS _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.

assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Yaai input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)
as(key & _ & _ & Ien & Addr & Target).
set(en:=set_locals ls(dec_clock x))in *.
refine(Yc4s input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_ & <-).
destruct Entry as(vals & Av & L & _).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _;reflexivity|discriminate L].
Qed.
End QdF2.

Module QaOa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7M QyJ QeD QR9 Qxq Qcj QY QT Qpd Qkb Qm7 QSQ Qb8 QaK QZ Qap QbV QCX Qgx QbQ QaV QvG Qte QpV QsK QQ QbZ QjR Qab QcLe Qaez Q5G Qai Qaf Qao QJ Qac Qag QdF2 Qb4E Qaa QaG QN QkW QG Qam QS2 Qjh Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Yj2l input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(Yey 241)e P ->
YJ site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(Yey 241)e site x ->rjbL e ev rec x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Yj fin msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
destruct(YrB a u e x fin YbU _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgN YbU _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yaxe input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVs
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(YalZ _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfh z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YVW 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
destruct(YeK x ev rec(proj1(proj1 Live)))as(sp & Spen & SpLo & SpRec).
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yd90 input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _ Order(proj1 Range)(proj2 Range)
Arg Ien Spen(proj1 Fe)ltac:(lia))as(_ & (Keep & _) & _).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma Yj2d input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh(Yaz op))e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yab a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->
YJ site f args ->
forall x p ls rt r z,reached(Yey op)e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YUB f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+ exact(Yj4B input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+ exact(Yj3S input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(Yj2l input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QaOa.

Module QbAk.
Import Qbr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QY QT Qb8 Qap QbV QbQ QCD QaV Q4k QWa QpV QaM QQ QjR Qbp Qab QoB Qao QJ Qbv Qag QaCR QVO QkZ QN QG Qk5 Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YdOu base off(start e t:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall pre rr,evaluate(YdN(Yh f0),e)=(rr,pre) ->
YaU rr ->launch_cell e ev rec base off pre) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh f0,e)=(r,t) ->Yaf r ->
(forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->YlW en ->
evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(YdN(Yh f0),e)=(None,pre) ->
Yx pre=Yx en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre & Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite <-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(Yafs op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
destruct(Prefix pre en Pre Data)as(Ien & Slot).
rewrite <-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+ unfold Yj;now rewrite(f_equal(@memory 64 _) (One Success):memory t=memory mid).
+ pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(YaJ3 en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_ & Bm).
assert(Sp:Yaw post ev rec)by exact(Yei mid post ev rec(f_equal(@Yx HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(YbI8 post ev rec base off Fe Gap Sp Loc)as(Cls & _ & Words & Apart & _).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Fp:memory post=memory mid).
exact(YatQ _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(Yacn op _ e t err Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & Inner & Qg & Throw & End)].
+ exact(proj2(PrefixCells t _ Early eq_refl)).
+ destruct(Prefix pre en Pre Data)as(Ien & Slot).
rewrite <-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold Yj;now rewrite(f_equal(@memory 64 _)End:memory t=memory mid).
Qed.

Theorem YgJJ base off(start e t:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(launch_cell e ev rec base off)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh f0,e)=(r,t) ->Yaf r ->
(forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->YlW en ->
evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(YdOu base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(YknN base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
Qed.
End QbAk.

Module QbHt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QY QT QU QaHw QeO Qb8 QaK Qap QbV QbQ QaV QWa QpV QQ QjR Qbp QaH QoB QaaR Qao QJ Qbv Qac Qag QbuG QaCR QbAk QVO QkZ QiU Qaa QN QG Qay Qet QhH Qaw.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YkmZ base off(start s t:S)ev rec op:
(op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w op)) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->YPq ev base off ->
Yaw s ev rec ->Yab s ev ->Y7 s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(YaY s(n2w op)) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(YaY s(n2w op)) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(launch_cell e ev rec base off)site f args) ->
evaluate(Yz,s)=(None,t) ->
(forall h en mid flag,reached Yz s(Yh guestFn_generic_call)en ->
quiet_path s en ->Yx h=Yx s ->rjbL h ev rec en ->YlW en ->
evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(Yis Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YeD3 op Op)as(f0 & Kind & Fb).
assert(Tr:forall h,Yl h=Yl(YaY s(n2w op)) ->
Yx h=Yx s /\mapped h /\Yaw h ev rec /\Yab h ev /\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yei s h ev rec MGh Sx)|split;[exact(Yej s h ev MGh Bf)|]]]].
unfold Y7,YaL in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(YbI8 s ev rec base off Fe Gap Sx Loc)as(_ & Hand & _).
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w op)k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(YbVj _ s _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YgJJ base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(Yn _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(YbDw _ s _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YgJJ base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(Yn _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(YcqS start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yei t' z ev rec MGz St)as Sz.
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
Qed.
End QbHt.

Module QbHu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcj QY QT Qpd Qadb QSQ Qb8 QaK QZ Qap QbV QZh Qte QWa QsK QQ QjR Qai Qao QJ Qbv Qac QkZ QaG QN QG Qy8 QKi Qjh QblW Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma Ykot input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yi7 op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
let P:=fun v=>YfD v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->YrM(Yn0 op)z P) ->
Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(Ya5M e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At(Ix & Ptr)Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(Yaq0 a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(YdN(Yh f0))e site x1 ->
QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->YabY rec(set_locals ls1(dec_clock x1)))
by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+ exact(YalJ input ctxt s0 k lower a u e e ev rec Yhe(Yh f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+ rewrite <-Ptr;unfold Yj.
apply(Yd4C _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YfSs input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz & Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End QbHu.

Module QaM4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcj QY QT Qpd Qadb QSQ Qb8 QaK QZ Qap QbV QZh Qte QWa QsK QQ QjR Qai Qao QJ Qbv Qac QkZ QaG QN QG Qy8 QKi Qjh QblW Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QpV QaV QaCR QUk QaR QbHt QbHu QbuH Qab QbQ Qaj QaWi Qask QbZ Qbp Qet Qaa.

Definition YgJ0 {F}(a:state 64 F)ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Yz a(Yh f0)e ->Yl e=Yl a ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
forall x p ls rt r z,reached(YdN(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yj z msg 32=Yj x msg 32.

Lemma YgJN base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
((base=ev /\off=112) \/
(base=msg /\off=32 /\Yahh a msg /\
(exists owns,YZ a bs tx msg fence first owns) /\YgJ0 a ev rec msg)) ->
Yj u base off=Yj a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YbqT input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YalJ input ctxt s0 k lower a u e e ev rec Yhe(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yaq0 a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:YPq ev base off).
{ destruct Mode as[Ptr|(-> & -> & Root & _)];[left;exact Ptr|right;exact(YaJP a msg Root)]. }
refine(YkmZ base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> & _ & _ & Writer)].
2:{ intros x p ls rt r z At(Ix & Slot)Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(Ykot input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YcnV base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(YcnY input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P
(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Run))Run)
as(child & cr & cm & _ & _ & _ & _ & _ & _ & _ & RootKeep & Parent & _).
destruct Mode as[(-> & ->)|(-> & -> & _ & (owns & R) & _)].
- exact Parent.
- exact(RootKeep Quiet a(proj1 Ma)Site Path bs tx msg fence first owns R).
Qed.

Lemma YkmM input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(YgJN ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2(or_introl(conj eq_refl eq_refl))).
Qed.
End QaM4.

Module QaL1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanJ Qcj QY QT Qpd QU Qadb QSQ Qawv Qb8 QcK QaK QZ Qap QaE QaV QsK Qkl QQ QjR Qamd Qab Qbq Qao QJ Qac QbW QkZ QaG QnA QN Qaq Qar Qy8 Qam QKi QbTl QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.


Import alignment.
Lemma Yg55 {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v:
mapped y ->YD y ev ->YG ev ->
Yjt y bs pl rows n bo arr tx log builder msg fence first ev ->
Ya y(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,y)=(Some(panSem.Return v),z) ->
Yj z msg 32=Yj y msg 32.
Proof.
intros Mx Act Fr(a & b & RM & (fl & Rows) & Links)Key Run.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).

pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(Yj y msg 152=Word(Yv peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya6 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low & Span & Top).
assert(Away:Yat(fun c len=>c=fence /\len=w2n first-w2n fence)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(YcFe y z ev hp a addr v fence(w2n first-w2n fence)Mx Act
(conj(Yca y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
Low Span Top(proj1(YeZ _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem YkoB(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yi7 op=f0 ->
mapped e ->Yl e=Yl(YaY s(n2w op)) ->
YG ev ->Yaw s ev rec ->Y7 s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdN(Yh f0))e(Yn0 op)z ->
YrM(Yn0 op)z P) ->
forall site x args p ls rt,reached(YdN(Yh f0))e site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(Yaq0 s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)
as(_ & _ & _ & addr & _ & _ & _ & _ & _ & Addr & _).
subst f0.
pose proof(YaZ7 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(YclH op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(YbqS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y60 _ _ _ Here eq_refl))as(Px & Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Ynw x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_ & _ & (Ev & _) & _ & Root).
exact(Yg55(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y0x(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Import QbQ Qet QpV Qte QaM4 Qai QG Qaj QbZ Qask Qaa.
Definition YgJE {F}(a:state 64 F)ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Yz a(Yh f0)e ->Yl e=Yl a ->
forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YJ site f args ->
forall x p ls rt r z,reached(YdN(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yj z msg 32=Yj x msg 32.

Lemma Ykn9 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
YgJE a ev rec msg ->YgJ0 a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args(YUB f Wm Ne Nw)Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(YkoB a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QaL1.

Module QaMp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QyJ QanJ Qcj QY QT Qpd QSQ Qb8 QaK Qap QbV QCX Qgx Qaj QaV Qte QsK QQ QjR Qamd Qab Q5G QaB4 Qb4z Qai Qao QJ Qac Qag QaW9 QaM3 QaL1 Qaa QaG QN QG Qy8 Qam QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Theorem YiUB(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(YaY s(n2w op)) ->
YG ev ->Yaw s ev rec ->Y7 s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
let P:=fun u=>YfD u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrM(Yey op)e P ->
forall site x args p ls rt,reached(Yey op)e site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YaZ7 s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YaVF op Op)as(Cut & Only & Scan & _).
destruct(Yaqs wcall wcx(Ygx op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y60 _ _ _ Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
specialize(Kz Scan).
assert(Code:YrM(YJN op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Ycva op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(YcuS op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y60 _ _ _ Here eq_refl))as(Px & Kx).
destruct(YePr s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)
as(_ & _ & _ & addr & _ & _ & _ & _ & _ & Addr & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Ynw x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
as(_ & _ & (Ev & _) & _ & Root).
exact(Yg55(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y0x(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.

Definition YgAw {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->
Ybr2 h op ev rec root 32 site f args.
Lemma Yj4X input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
YgAw a op ev rec msg ->YgA3 a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))as Me.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor & Order & Ix & Handles).
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(YiUB a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QaMp.

Module QcLv.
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
Import QaaU QGP QQ QJ QN Qad Qaw.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

 
Lemma Ykfw {F}(s t:state 64 F)ret q:
mapped s ->evaluate(Yiu,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Y7 z /\(exists hp,Yo z hp /\w2n q+8<=w2n hp) /\memory z q=memory s q) ->
memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y7 z /\(exists hp,Yo z hp /\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(YZ4 s t ret P M Run _(fun x H=>proj1 H)_ Code))).
- intros x y G _ _ H;unfold P,Y7,YaL,Yo in *.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y(hp & stop & [H T Al[Lo Hi]_ _ _ _ Keep] & Keys & _)
((p & fp & sp & (Ptr & Fp & Sp) & L & _ & A & B & C & _ & Align) & (v & V & Fit) & Eq).
unfold Yo in H,V;rewrite H in Ptr,V;injection Ptr as <-;injection V as <-.
split.
+ exists stop,fp,sp;split.
* unfold YaL;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
* change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+ split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
Qed.
End QcLv.

Module QaMq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QayT Qcj QY QT Qpd QU Qkb QGP Qax Qb8 QaK QZ Qap QCX QbQ Qaj Qhk QaE9 Qask QaV Qte QaCQ Qag0 QpV QsK QQ QbZ Qab Qai Qan0 Qao QJ Qac Qag QbDd QcLv QaL1 QkZ Qaa QaG QN QG Qy8 Qam QKi QS2 Qjh Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QbV QjR Qbu Qxq Qgx Qa25 Q5G QaMp QaW9.
Lemma Yggu mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\Yi7 op=f0 /\mark=Yhe) \/
((op=241 \/op=242) /\Yaz op=f0 /\mark=YbU)) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->
YJ site(strlit "calculate_delegation_cost")args ->
QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor & Order & Ix & Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.


assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(YaE(YalO op)outside_price)(functions guestAst)=true /\
excludes_site(YalO op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op & <- & ->)|(Op & <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed & Scan).
pose proof(YaT _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(Ygx op)]).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[YalO]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
assert(Price:YlM x ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
Ya x(Ygx op)(ev+n2w 240)%w).
{ destruct Kind as[(Op & <- & ->)|(Op & <- & ->)].
- exact(Yby0 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(Yaxf op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(YgN mark _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YMU x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in *.
pose proof Enter as(vs0 & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YaQr en z ex(proj1 Mx)Run). }
refine(Ykfw en z rv(msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya4 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs & Args & Look & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig /\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws & Arg & Look & _).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in *.
pose proof(Yh2 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm & Cache & Idx).
pose proof(YdO2 input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body)as(Keep & _).
pose proof(Yb1q input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(Ynw x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(Yh2 x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)
as(Arena & _ & _ & _ & _ & _ & (hp & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Top & _) & _).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.

Definition YgJH {F}(a:state 64 F)ev rec msg:=
forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Yz a(Yh f0)e ->Yl e=Yl a ->
forall site args,YJ site(strlit "ext_code_of")args ->
forall x p ls rt r z,reached(YdN(Yh f0))e site x ->rjbL e ev rec x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->Yj z msg 32=Yj x msg 32.

Lemma YknP input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
YgJH a ev rec msg ->YgJE a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(Yggu Yhe input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low(or_introl(conj Op2(conj Lf eq_refl)))Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.

Definition YgA1 {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->YJ site f args ->
Ybr2 h op ev rec root 32 site f args.
Lemma Yj36 input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
YgA1 a op ev rec msg ->YgAw a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(Yggu YbU input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low(or_intror(conj Op(conj eq_refl eq_refl)))Me En Fr Gap Ex Arena Layout Links W1 W2
site x args p ls rt r z At Here Invo Run Flow).
Qed.
End QaMq.

Module QaOb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcj QT Qm7 Qadb Qb8 QaK Qap QCX QbQ Qaj Qask Qte QsK QQ Qab Qai QJ Qac Qag QbDd QaMq QkZ Qaa QaG QN QG Qam QKi QS2 Qjh Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QY QWe QaV Q2s Q5G QaW9 Qgx Qxq QyJ QbV QjR Qao QpV.
Lemma YfWS input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YN4(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key & Floor & Order & (R & C & Idx) & Addr & Lookup).
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(YgLC input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yhw(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma Ykm7 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yan=Some(ValWord(n2w op)) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Yab a ev ->Y7 a ->
Yak a bs pl rows n bo arr tx log builder msg fence first ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
YgJH a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2
e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf);subst f0.
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YrB a u e x z Yhe _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YfWS input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YajE input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first
site(strlit "ext_code_of")args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.

Definition Ygzj {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached Yz a(Yh(Yaz op))h ->
Yl h=Yl(YaY a(n2w op)) ->
forall site f args,(Ydv YhZ f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YJ site f args ->
Ybr2 h op ev rec root 32 site f args.
Lemma Yj3c input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YG ev ->w2n rec+104<=w2n ev ->Yaw a ev rec ->Y7 a ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->Ybf a ev msg ->
YbW a msg 152 ->YbW a msg 160 ->
Ygzj a op ev rec msg ->YgA1 a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(YPA input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YrB a u e x z YbU _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz & Rp).
destruct Lay as(Floor & Order & Ind & Handles).
assert(J:YlM e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ypj a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(YsK a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YfWS input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(Yaai input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first
site(strlit "ext_code_of")args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
End QaOb.

Module QaUJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qi7 QbeR Qba7 QK8 QJ3 QbOS QT QU Qan Qhk QbZ Qv3 Qai QJ QfY QaKP Qnu Qaa Qbf QaG QN Qaq QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YaoD sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,Yabm s bs tx key ->Ya s(strlit "addr")key ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Ykz s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:YdQ s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Yog s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(YfL s bs tx key(proj2(proj2 Ix))L)as(Tx & Bl).
exact(YaWC sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time(proj1 Ix)Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t /\Ykz s t bs tx msg fence first sel).
{ refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(fun u=>G u /\Ykz s u bs tx msg fence first sel)
D Visit(reached_root _ _)(conj(proj1 Ix)(YnN s s _ _ _ _ _ sel eq_refl))_ _ _ _ Run).
- intros u v E(R & A);split.
+ exact(Ycd u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+ exact(YhT s u v _ _ _ _ _ sel A(YnN u v _ _ _ _ _ sel E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R & A)Fr;split.
+ exact(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ refine(YhT s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(YsX u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0 & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Fit ptr len I)as(_ & _ & Bound).
apply Keep;unfold YA in Cell;lia.
- intros en last v At Fr Ad(R & A)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(Ynf s en tx 8 20 key Fr TxKey)as Ty.
pose proof(Ynf s en bs 72 20 key Fr BlockKey)as By.
split.
+ exact(proj1(YdEL input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)).
+ exact(YhT s en last _ _ _ _ _ sel A
(Yb87 sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)). }
exact(proj2 Pair).
Qed.
End QaUJ.

Module Qcwl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qa1V QeD QajX QQC Qel Qfq Qb8 QaK Qap QTN QFC Qaj Qhk QhE QvG QQ QbZ Qbp Qab QFb QXQ Q8P Qai QJ Qag QaKP QUk QW4 Qaa QN QkW QacP QG Qk5 Qae.
Import QaUJ Qaq QaR Qan QK8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yc8I input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
forall addr,Yls ev rec addr ->Yen ev rec addr ->
cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,Yahh a root_msg /\addr=(root_msg+n2w 32)%w) \/
(w2n YF<=w2n bs /\exists owns ptr len,YZ a bs tx msg fence first owns /\
owns ptr len /\w2n msg+176<=w2n ptr /\YA ptr len addr)) ->
memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(Ycz a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(YTS Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(YfS bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(YaD3 Yz a h t ev cm target r
(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(YZZ stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid & Fee & Eq)Arg Q Get.
pose proof(Yal4 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Yaa1 a h en ev(YQL a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom & B & Keys & Words).
pose proof(YEf ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_ & Live & _ & Reads).
pose proof(proj2(YAN h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfh a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YvE bs tx msg fence first en target
(Yk7 bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YFw true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yav7 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeK en ev rec(proj1 Q))as(sp & Sp & Bound & Cap).
pose proof(Ya4 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YHS input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Get _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YIs en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg & RootRecord & EqAddr)|(Sponge & owns & ptr & len & R & O & Big & Cell)]].
+ exact(YMg en z ev rec addr _ Fr Gap Above Q Stack High).
+ subst addr.
destruct(Yky4 a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)
as(Sponge & p & rs & count & b0 & ar & lg & tag & f0 & j & RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(YaJP a root_msg RootRecord).
pose proof(YEf ev bs p rs count b0 ar tx lg tag root_msg f0 j a en
(conj A RootIx)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_ & Actual).
destruct(YeXA input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j
D Hit U P Get ltac:(lia)Sponge target Query Arg Actual)as(_ & Kept & _).
exact(YVx z ev rec _ _ LowWord Stack(eq_trans Kept(proj2(proj2 Q)))).
+ pose proof(Ycua a en bs tx msg fence first owns R Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
destruct(YaoD(fun _ _=>True)input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re)as(_ & Keep).
destruct R as(hp & _ & _ & _ & _ & _ & HeapTop & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Fit ptr len O)as(_ & _ & Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YA in Cell;change(w2n Yy)with scratchStart in HeapTop;lia).
exact(YVx z ev rec addr _ LowWord Stack(eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End Qcwl.

Module QatD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QeD QY Qb8 QaK QZ Qap Qhk Qbp Qai QJ QUk Qcwl QVO QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yg3Y input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->YG ev ->w2n rec+104<=w2n ev ->
YdG a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Yj u ev 112=Yj a ev 112 /\forall root_msg,Yahh a root_msg ->Yj u root_msg 32=Yj a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(Yc8I input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(Y4A a ev rec Fr Gap St)as(Clear & Hand & LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(YaJP a root_msg RootRecord).
destruct(YSY a ev rec _ Fr Gap St LowWord)as(Clear & Hand & LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End QatD.

Module QaPs.
Import Qnb QaIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhq QdA Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ Qai QaH QJ QN QG Qay QY QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

 
Lemma Yeh4 input ctxt s0 k cut head x y j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
cut+1<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->YbM(dec_clock x)y j ->
exists child rec parent prev rest,
YaK x child rec((parent,prev)::rest) /\YD y parent /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\
YdV x y parent prev /\Yj y parent 112=Yj x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(YaLy input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:YdV x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QaPs.

Module Qc6H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qh1 QdP QY QT QaK Qdu QiV Qa1 Qbj Qca Qak Qnf QQ Qr8 Qd9 Qaf Qao QJ QY9 QSU QN Qa3 QQK QkS Qbh Q6b.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma Yef6 {F} (s t:state 64 F)p:
allcalls(strlit "op_dispatch")p=[] ->lreach p s Yz t ->False.
Proof.
intros Absent At.
pose proof(Yfo _ _ _ _ _ _ At
(conj eq_refl eq_refl:YJ Yz(strlit "op_dispatch")[Yan]))as Here.
now rewrite Absent in Here.
Qed.

Local Lemma YeV4 {F}(s t:state 64 F)g tail:
lreach(If g Ybuu tail)s Yz t ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s Yz t.
Proof.
intro At;destruct(Yar0 _ _ _ _ _ _ At)as[(Impossible & _)|(w & Guard & Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(Yef6 s t Ybuu eq_refl Branch).
Qed.

Local Lemma YivF {F}(s t:state 64 F):
lreach Yz s Yz t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_ & ->)|(p & u & Edge & Rest)];[reflexivity|].
unfold Yz in Edge;inversion Edge;subst.
exfalso;exact(Yef6 _ _ Yve eq_refl Rest).
Qed.

Theorem Yiv9 {F}(s caller:state 64 F):
lreach YU s Yz caller ->
memory caller=memory s /\globals caller=globals s /\
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq Ygf Ybv))s Yz caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible & _)|(value & V & Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as <-.
set(ready:=Ya2 s)in *.
change(lreach(Seq Ygf Ybv)ready Yz caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible & _)|[Selection|(next & _ & Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(Yef6 next caller Ybv ltac:(vm_compute;reflexivity)Finish). }
destruct(YeV4 ready caller _ _ Selection)as(Done & RunGuard).
destruct(YeV4 ready caller _ _ RunGuard)as(Running & PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible & _)|(pc & _ & Test)];[discriminate Impossible|].
destruct(YeV4 _ _ _ _ Test)as(_ & ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible & _)|(err & _ & Call)];[discriminate Impossible|].
pose proof(YivF _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(YgO ready ev rec=1);unfold YgO.
rewrite(YdxV ready false _ rec 32 Cur Done),(YdxV ready true _ ev 104 Ev Running);reflexivity.
Qed.

Lemma YhVf {F}(s:state 64 F)n:
Yfv s n ->n<=Ybzh ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=1) ->
exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 64=panSem.Word gas /\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(Ybis s n Potential)as(ev & rec & tail & Ev & Cur & _ & Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=YG7 s(ev,rec)+Ygp s tail)in Rank.
unfold YG7 in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(Yj s ev 64)as[gas]eqn:Gas.
unfold Ybh in Rank;rewrite Gas in Rank;unfold Ybzh in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End Qc6H.

Module QaR5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qho QdA Qc6H Qga QcK QaK Qdi Qa1 Qbj Qca Qak QaE QbE Qa5 QaQ QaH QJ Qac Qlc Quk QZP QSU QN Qay Qbh QmK Q6b.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition Y6c {F}(x:state 64 F):=
(exists n,Yfv x n /\n<=Ybzh) /\
(forall ev,YD x ev ->Ydp x ev).

Lemma Ycvv {F}(x a:state 64 F):
Y6c x ->Yl a=Yl x ->
(forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YgO x ev rec=1) ->
YdU a /\(forall ev,YD a ev ->YJA(memory a)ev=true) /\
forall op,~YaXI a op.
Proof.
intros((n & P & Bound) & Al)Frame Ready.
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
destruct(YhVf x n P Bound Ready)as(ev & g & Ev & Gas & Cap).
rewrite Ybo in Gas;injection Gas as <-.
destruct(Al ev Ev)as(len & Len & Multiple).
rewrite Ybo in Len;injection Len as <-.
assert(Unique:forall e,YD a e ->e=ev).
{ intros e A;unfold YD in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold YxD;apply andb_true_iff;split.
+ now apply N.eqb_eq.
+ now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(Ydxi x ev(Al ev Ev)Cap).
- intros op(e & A & Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.

Lemma YgCD {F}(x y:state 64 F)j:
evaluate(YU,dec_clock x)=(None,y) ->
source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->Y6c x ->
YdU x /\forall op,~YaXI x op.
Proof.
intros Run W NC Meter.
destruct(YHh _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(Ycvv x x Meter eq_refl Ready)as(C & _ & Safe).
exact(conj C Safe).
Qed.

Definition YdLM {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
~YbM(dec_clock x)y j ->
forall pc(op:word 8),eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w op)) ->
reached driver head Yz(Ybj(Ya2(dec_clock x))pc) ->
(List.In(w2n op)Yaa5 \/w2n op=60 \/List.In(w2n op)YmA) ->
Y6c x.

Lemma Yj8l {F}(start head:state 64 F)cut bs tx msg fence first Live:
YdLM start head cut bs tx msg fence first Live ->
YdLW start head cut bs tx msg fence first Live ->
YdLC start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbM(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc & b & Pc & Fetch & No & Writer & Bad & Site & u & Call & End)];[contradiction|].
destruct Writer as[In|(Range & Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(YgCD x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site(or_introl Range)))(w2n b)Failure).
Qed.
End QaR5.

Module Qcls.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc4 QaA Qbx QaYQ Qbt6 QbM Qas QdU QiI QY QdI QdJ QZ QdL QQ Qni QcU QmF Qbf QaG QN Qaq Qar QanY Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YeQI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
mapped s ->Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YbH bs tx log bo arr floor ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YNi bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M((hp & old & fresh & warm & L) & Cat)Sub(Before & After & Arr & End & Low)Keys Dom Byte W.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,YNi bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:YcS s hp(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y(Sub b len B)Seg). }
assert(Lay:Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(YeaC s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(Ycfz s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al
(conj(N.le_refl _)Max)ltac:(apply Keys;cbn;tauto)ltac:(apply Keys;cbn;tauto)Dom Byte Keep)
as(_ & _ & _ & _ & _ & _ & _ & _ & BG1 & TG1 & Block1 & Tx1 & Warm1 & _).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj
(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h & parts & records & zones & os & fs & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway).
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
assert(Full:forall r,List.In r(old++fresh) ->Ybb s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:YcF t hp dir parts records zones).
{ refine(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)ltac:(apply Keys;cbn;tauto)_).
intros b len Piece a C.
pose proof(YmL _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir _ _ _ floor Lists Floor b len Piece).
unfold YA in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))by(apply Keys;cbn;tauto).
split;[exact(Yki s t hp hp _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(Yanz s t hp hp r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Keep;[right|];
assert(i+8<=72)by(cbn in Off;lia);
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(Yanz s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(Yc1 s hp index b len Ready Seg).
unfold YA in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End Qcls.

Module Qccd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaA QQB QaYQ Qas QdI QaK QQ Qab QcO QJ Qcls Qub QcU QN QG Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Theorem YeQL start a b:
mapped start ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 64)) ->evaluate(Yz,a)=(None,b) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbH bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo((Reg & Links) & ev & rec & Fr & Small & Gap & Stack).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(w2n hp<=scratchStart)in Max.
destruct(Yauy start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia)Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[split|exists ev,rec;auto].
- exact(YeQI a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(path_mapped _ _ _ _ M Site)Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(YgCz a b bs tx msg fence first hp hp owns hp 0(w2n bs+72)
(proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte(N.le_refl _) (or_intror _)_ Links).
+ unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ apply Sub;left;left;right;right;right;right;right;auto.
+ intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End Qccd.

Module Qcce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qa6Z QjJ QaK QQ Qab QcO QJ Qub Qni Qa6N QcU QN Qih QG Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Lemma Yj7C a b:
mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall k,List.In k Yie ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
memaddrs b=memaddrs a ->be b=be a ->
(forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->
G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W(Reg & Links).
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & _).
change(w2n hp<=scratchStart)in Max.
split.
- refine(Yc45 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)
M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(YMx a b bs tx msg fence first hp hp owns hp 0(w2n pl)
(proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte Low(or_intror Prefix)_ Links).
+ unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros x Lw Hi _;apply W;lia.
Qed.
End Driver.

Theorem YeQJ input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)a b op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
YjQ op ->eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->
Yho start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
let L:=fun s=>(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s) /\Yce s in
L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L(Reg & Stack).
destruct(YazI input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St & Keys & _ & _ & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(conj(Yj7C bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b
(path_mapped _ _ _ _ M Site)Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End Qcce.

Module Qccf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import Qni.
Import QaA Qf8 Qbx Qht QbM Qas QdU Qah QbSF QdI QdJ QaK Qba Qawa QGB QdL QQ Qab QcO QJ Qub QcU QakC QpP QOr Qbf QaG QN Qaq QG Qaz Qby QeY Qad Qahp QcC.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YeQ0 input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->Yce s ->Yce t /\
(forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
let Live:=fun u=>(Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u) /\Yce u in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End(_ & _ & _ & TxEnd & Low)Live((Reg & Links) & Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G & Cat).
pose proof G as(hp & old & fresh & warm & L).
change(YFq s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(YMx s t bs tx msg fence first hp hp owns(YE bs)64(w2n bs)
G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,YcS s hp owns items ->
forall a,YhQ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r & b & len & R & Seg & C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(Yat9 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YS in Far.
destruct Ready as(Base & _ & Str & Ready0).
pose proof(Ycu s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YyX s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(YbEl s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yae false)ltac:(cbn;tauto))Dom Byte _ _).
+ intros a[C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs Dir Floors b len Piece a C.
pose proof(YmL _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(Yc1 s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.

Theorem YeRj input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
let Live:=fun u=>(Ybr u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes /\Yau u) /\Yce u in
Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(YeQ0 input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes
D M0 Site _ Call Sub End Geo State).
intros hp H Max(ev & rec & Fr & Small & Gap & Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G & _) & _) & _).
destruct G as(h & old & fresh & warm & L).
change(YFq s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr & _ & HeapMax & BL & TL & MF & Fst & Limit & Bs & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Geo as(_ & _ & _ & TxEnd & Low).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlI;lia).
destruct(YJf input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1 & Keys & W).

split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold YRg;lia|lia].
Qed.
End Qccf.

Module QY2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.

Import QaA Qkh QjJ Qas QX0 QdI QaK QQ QcO QJ Qccd Qcce Qccf QcU QN Qih QG Qaz QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P := ((Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes /\Yau s) /\Yce s).

 
Lemma YeRd(s t:state 64 F):
Live s owns ->
(forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
Live s wide ->Live t wide) ->
YeG s t bs tx msg fence first.
Proof.
intros(((Tables & Packet) & Links) & Stack)Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(Yp6 s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide(fun _ _ I=>or_introl I)
(conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.

Theorem YeRe input ctxt s0 k a b(op:word 8)
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->
(YjQ op \/w2n op=64 \/w2n op=92) ->
Yho start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbH bs tx log bo arr floor ->
(Ybr a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau a) /\
Yce a ->
YeG a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(YeRd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(YeQJ input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op
D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto)Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YeQL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call
(fun p len H=>Incl p len(Sub p len H))Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(YeRj input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes
D M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))End Geo Init).
Qed.
End QY2.

Module Q0g.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QgD QY QT QU QeO QzF QaK Qap QaV8 QaV QQ QHr Qbp QaH Qcf QJ Qac Qag QnF Qni QcU Qic QiU QN QbWO Qank Qay QBl QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Variables ev rec:word 64.
Let observe:=fun s=>G s /\Ya0 s ev rec.
Lemma Yb6k s t:Yl t=Yl s ->observe s ->observe t.
Proof.
intros Frame((R & Links) & St);split;[split|].
- exact(YfV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(Yb8 s t Frame Links).
- exact(YhF s t ev rec(f_equal(@Yx F)Frame)St).
Qed.
Local Abbreviation keep:=(YadO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem YgCs s t op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->observe z) ->
evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply Yb6k with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz)).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply Yb6k with(s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R)Su).
Qed.

Theorem Yj7z s t current target:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->
eval s Yan=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target ->
(forall x u v,reached Yz s(Yh guestFn_get_account)x ->
Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(Yis Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaY s(n2w 71))in *.
eapply YgCs;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YbnL as(cost & Route).
pose proof(YdVY Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(YeL0 en fin(n2w 71)YbkL(Yh guestFn_op_selfbalance)r observe
(Yb6k)
(ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YbkL(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YbPA _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_ & St);exact(proj1 St).
- intros x y E;now apply Yb6k.
- intros stmt x y o0 fuel Check Mx(R & St)Run0 Flow0.
destruct(Ysx stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1 & Keys & Low0).
pose proof(proj1(proj1 R))as(hp & os & fs & warm & Ptr0 & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom & _ & Byte & _).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low0 p(N.le_trans _ _ _ B Max))R)St1).
- eapply Yb6k with(s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Q0g.

Module QblX.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaK QaV Qbr QQ Qbp QaH QcO Qcf QJ QaW Qac Q0g QcU QiU QN QbWO Qay QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

Definition Ycvu(s:state 64 F)(byte:word 8)lower:=
let entry:=YaY s(w2w byte)in
forall steps dest fn args ret,YfR(w2w byte)dispatcher=Some(steps,Some(Seq(panLang.Call dest fn args)(panLang.Return ret))) ->
reached Yz s(panLang.Call dest fn args)entry ->
forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->YaU res ->lower<=clock z ->L entry ->L z.

Lemma YbLU s t:Yl t=Yl s ->L s ->L t.
Proof.
intros Same(Reg & ev & rec & Fr & Small & Gap & Stack).
destruct(Yb6k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same(conj Reg Stack))as(G0 & S0).
split;[exact G0|exists ev,rec;auto].
Qed.

Lemma Yj8f s(byte:word 8)lower cost p r z:
let en:=YaY s(w2w byte)in
Ycvu s byte lower ->YfR(w2w byte)dispatcher=Some(cost,Some p) ->
YfRe p=true ->reached Yz s p en ->
evaluate(p,en)=(r,z) ->Yaf r ->lower<=clock z ->L en ->L z.
Proof.
intros en Leaf R Check Here Exec Flow Cut Start.
destruct p;try discriminate Check.
- destruct p1;try discriminate Check;destruct p2;try discriminate Check.
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec;rewrite fix_clock_evaluate in Exec.
lazymatch type of Exec with context[evaluate(?q,en)]=>set(call:=q)in * end.
assert(At:reached Yz s call en)by(eapply reached_child;[exact Here|constructor]).
destruct(evaluate(call,en))as[[x|]u]eqn:E in Exec.
+ injection Exec as <- <-;exact(Leaf _ _ _ _ _ R At _ _ E Flow Cut Start).
+ assert(T:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
apply(YbLU u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _)in Exec;[destruct(_<=?_)in Exec|];injection Exec as _ <-;reflexivity.
- apply(YbLU en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _ <-;reflexivity.
Qed.

Theorem Yb6j s t(byte:word 8)lower:
eval s Yan=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->Ycvu s byte lower ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time(Reg & ev & rec & Fr & Small & Gap & Stack).
set(en:=YaY s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))YyO)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold Ye3b in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(YfR(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(YkK _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_ & Route & _).
pose proof(Yis Yz s s t _(proj1 M) (reached_root _ _)Fetch Call)as At.
assert(Here:reached Yz s p en)by exact(YdVY _ _ en(w2w byte)eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:Yaf r).
{ destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(w2w byte)k(proj1 M)Fetch Call W)as(y & j & J & [(rv & Ret & _)|(exn & h & Throw & _)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as -> _;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as -> _;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(YaN _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(Yb6k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl(conj Reg Stack))as(G0 & S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(Yj8f s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz & next & cursor & Record & Low & Fits & Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->Yaf o ->G y /\Ya0 y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as <- <-;exact(conj Gz Sz). }
destruct(YgCs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t(w2w byte)
Fetch M Record Low Fits Own Room Transfer Call)as(End & S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End QblX.

Module Qnh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh Qj2 Qho QjJ QdA QY QaK Qdi Qa1 Qbj Qca Qak QaE Qqr QbE Qa5 QQ QaQ QiT Qab QaH QcO QJ Qag QnF Qlc QPM Quk QY2 QblX Qgd Qlv QcU QN Qay Qbh QcC.
Import QtC Qgj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Definition YgCJ {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j ->YbRe x ->YeG x y bs tx msg fence first) /\
(~YbM(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
let a:=Ybj(Ya2(dec_clock x))pc in
~Yer a b ->List.In(w2n b)Yfi ->~Yl4 a(w2n b) ->
reached driver head Yz a ->
forall u,evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
(~YMw a(w2n b) ->
YbL start y ->
(YbvV a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YeQY a u bs tx msg fence first) /\
(~List.In(w2n b)Ynv ->Ym4 bs tx msg fence first y))).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\Yau s.
Let L:=fun s=>G s /\Yce s.

 
Definition Y6b(a:state 64 F) (op:word 8)lower:=
forall wide:word 64->N->Prop,(wide=owns \/YMw a(w2n op) \/
List.In(w2n op)Ynv) ->
(forall p len,owns p len ->wide p len) ->
Ycvu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.

Definition YzG(s:state 64 F)lower:=forall a u(op:word 8),
reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
w2n op=71 ->YmD owns a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
L a ->YeG a u bs tx msg fence first.

 
Definition Yj8M(s:state 64 F)lower:=
forall a b(op:word 8),reached driver s Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->~Yer a op ->
List.In(w2n op)Yfi ->evaluate(Yz,a)=(None,b) ->
lower<=clock b ->Ydx L s a(lower+1) ->L a ->
(YMw a(w2n op) \/List.In(w2n op)Ynv) ->
YeG a b bs tx msg fence first.

Lemma YgCS(s:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->YmD owns s ->
YzG s lower ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
List.In(w2n op)Yfi ->Y6b a op lower) ->
Yj8M s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71 /\YmD owns a))as[(Byte & Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(YwX _ Writer)as(_ & _ & Ar & _).
assert(Info:~YjQ op /\w2n op<>64 /\w2n op<>74).
{ unfold YjQ;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr & Hash & Ne).
assert(Operands:forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(YbAE a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:Yx a<>Yx s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YD a ev ->YD s ev)by(unfold YD;now rewrite Gl).
pose proof Live as(_ & ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybh,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold Yj in *;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash(or_introl Writer)Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(YeRd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(Yb6j bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch
(path_mapped _ _ _ _ M At) (Incl packet bytes Owned)Room(Leaf wide(or_intror Light)Incl)E Time Init).
Qed.

Lemma Yj74(start s:state 64 F)lower(I:state 64 F->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall ev,YD s ev ->Ybh s ev 16=0) ->YmD owns s ->
YzG s lower ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->~YjQ op ->w2n op<>64 ->YGH(w2n op) ->~(w2n op=71 /\YmD owns a) ->
(forall ev,YD a ev ->Ytd(w2w op)<=Ybh a ev 16 /\(Ybh a ev 16=0 ->w2n op=71)) ->
Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Ydx L s a(lower+1) ->L a ->
List.In(w2n op)Yfi ->Y6b a op lower) ->
YgCJ start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x /\I x) ->
YdLQ start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x /\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop & Other).
destruct Lx as(Lx & _).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(YbLU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl(proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:Ydx L s a(lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(YgCS s lower M Owned Room EmptyHead TargetHead Balance Dispatch
a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.

Lemma YlB {F}(Live:state 64 F->Prop)s a lower:
Ydx Live s a(lower+1) ->Ydx Live s a lower.
Proof.
intros(x & Past & On & Time & Eq & Hist).
exists x;exact(conj Past(conj On(conj(N.le_trans _ _ _(N.le_add_r _ _)Time)(conj Eq Hist)))).
Qed.
End Qnh.

Module QdF3.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QhC QY Qa9 QmF QaG QTL QaR QN Qar QaO Qad.
Open Scope N_scope.

 
Lemma Ykyq {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:
YZ s bs tx msg fence first owns ->
Yb4 s other_bs other_tx msg f lo key ->
Yb4 s bs tx msg fence first key.
Proof.
intros(hp & _ & _ & _ & P & _ & _ & _ & Lower & Middle & Upper & End & B & T & _)
(Al & Floor & X & (h & os & fs & ws & H & A & Max & Fit & _ & _ & _ & _ & Bs & Ts & Rest) & Held).
rewrite B in Bs;injection Bs as <-.
rewrite T in Ts;injection Ts as <-.
unfold Yo in H,P;rewrite H in P;injection P as <-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End QdF3.

Module QaFk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qkh Qj2 Qho QdA QaK Qdi Qa1 Qbj Qca Qak QbE Qa5 QaQ QiT QaH QcO QJ Qlc QaR5 QPM QtC Qnh Qgd QN Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import QbDM QdF3 Qald QaR Qcc QcW QY Qac Qb9 QaE.

Definition YeQQ {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->
(YbM(dec_clock x)y j ->YbRe x ->YeG x y bs tx msg fence first) /\
(~YbM(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
let a:=Ybj(Ya2(dec_clock x))pc in
~Yer a b ->List.In(w2n b)Yfi ->~Yl4 a(w2n b) ->
reached driver head Yz a ->
forall u,evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
YbL start y ->
(w2n b=240 \/w2n b=245) ->YbvV a u(w2n b) ->YaQP a u msg).

Lemma Yb0A {F}(a:state 64 F)v:
List.In v Yfi ->~YMw a v ->~List.In v Ynv ->
(v=60 \/List.In v YmA) /\~YdU a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v YmA).
{ unfold YMw in Heavy;unfold Yfi in In;unfold Ynv in Outside.
unfold YmA;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold YMw;tauto].
Qed.

Lemma Yj7O {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):
(forall y,Live y ->exists owns,YZ y bs tx msg fence first owns) ->
YdLM start head cut bs tx msg fence first Live ->
YeQQ start head cut bs tx msg fence first Live ->
YgCJ start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop & New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns & Rt).
assert(Ru:YZ u bs tx msg fence first owns)
by exact(Ya1 y u bs tx msg fence first ltac:(rewrite End;reflexivity)owns Rt).
destruct(Trace msg Contract)as(b0 & tx0 & f & lo & K).
exact(Ykyq u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(Yb0A a _ Writer Heavy Outside)as(Range & Fail).
exfalso;apply Fail;exact(proj1(YgCD x y j Run W NC
(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QaFk.

Module Qp8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgj BBCopy Qho QY Qbwf Qc6H QaK Qa1 Qbj Qca QaE QaZ QbE Qa5 QaQ QJ Qac QiS QaR5 Quk QN Qa3 QG Qbh QmK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma Yj7X {F}(s t:state 64 F):
follows_route dispatch_edges YU s Yz t ->
lreach YU s Yz t.
Proof.
intros R.
assert(L:lreach YU s YU s)by constructor.
do 7(
let q:=fresh "q" in let u:=fresh "u" in
destruct R as(q & u & D & Edge & R);injection D as <-;
destruct(YaGf _ _ _ _ Edge)as[Step|(f & args & ls & rt & Bad & _)];
[pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_ & ->);exact L.
Qed.

Lemma YFs {F}(start a x:state 64 F):
code start=Yi ->reached QG.entry_call start Yz a ->
Yl a=Yl x ->Y6c x ->
YdU a /\forall ev,YD a ev ->YJA(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(Ye9 _ _ _ _ start a dispatch_iteration_route Code Site)as(iter & _ & Route).
destruct(Yiv9 iter a(Yj7X _ _ Route))as(Mem & Gl & Flag).
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YgO x ev rec=1).
{ unfold YgO,Ybh,Yj;rewrite <-M,<-G,Mem,Gl;exact Flag. }
destruct(Ycvv x a Meter Frame Run)as(C & S & _).
exact(conj C S).
Qed.

Definition YjL {F}(head:state 64 F)lower(Live:state 64 F->Prop):=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
lower+1<=clock x ->live_history Live head x ->
forall a(op:word 8),Yl a=Yl x ->
reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
(List.In(w2n op)Yaa5 \/w2n op=60 \/List.In(w2n op)YmA) ->Y6c x.

Lemma Yj8o {F}(start head:state 64 F)lower bs tx msg fence first Live:
YjL head lower Live ->
YdLM start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (Ybj(Ya2(dec_clock x))pc)op eq_refl Site Fetch Range).
Qed.
End Qp8.

Module Qccg.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import BBCall QaLk BBCopy QvT QdA QaCr QaHw Qb8 QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ QuX QbE Qa5 QaQ QbS QiT Qai QaH Qcb9 QJ QbPG QN Qy9 QG Qay Qaw.
Import QbDM.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Definition YfKo(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,Yawu a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YanH a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YanG a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y3J a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y7(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yaw a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yab a ev ->
forall z,YbM5 a z ev rec(w2n op) ->u=set_locals(locals a)z ->
Yc6r a u ev rec ->YkNK a u ev rec ->YS7 start a a u ev rec tail lower /\YcjS a u.

Theorem YjRm input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YfKo start lower ->YfLi start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(YkOj input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End Qccg.

Module QbdE.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import BBCall QaLk BBCopy QvT Qbup QbYA QdA Qccg QaCr Qb4D QaHw Qb8 QaK Qdi Qa1 Qbj Qca Qak Qcc QbQ Qaj Qj9 QbE Qa5 QQ QaQ QbS QiT Qab Qai QaH Qcb9 QBe QJ QxF QbY7 QbPG QN Qy9 QG Qay Qaw.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Theorem YhP0 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YfKo start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(YkL0 a u ev rec Ma Fr Gap Open)as Resume.
destruct(YdpL false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)
as(_ & _ & Capture & Obs & (caller & V & Q & Fits & Fields) & Address & child & cr & msg & Act & C & Fc & G & L & Link & B).
split;[|exact Address].
refine(conj Obs(conj(YdMF caller u ev rec tail root stack Nest(proj1(proj1 Q))Fits(fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End QbdE.

Module Qcch.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qfm QaRa Qkm Qhq QvT QaRT Qku Qa5Q Qb2 QwD QU Qkq Qb7 Qdh QaN Qej QeP QcB QkF Qai Qkx Qe6 Qfg Qeo QJ Qxd Qi1 QcY QN Qxj Qx5 QG QwP QnM Qms Qam Qbnl.
Import QFJ Qbxp QbV Qao QT Qac QtF QaV7 QsN QZh QpV Qbv QaK QKi QaHw Qaj QjR QkZ QQ Qab QvZ Qayz QaB0 QaCP QZr QYT.
Import QbY6 QcLn Qcwh Qa8I QblW QsK.
Import Qclj.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QuH Qaup QNK Qgf QiD Qte QaG Qcj Qjh QaQ QbE Qa5 Qbj Qa1 QdA QaH Qay Qca Qy9 Qdi BBCopy Qak QiT Qb8 Qap.
Import ListNotations.


Import QpW Qadb QSQ QapH Qc6 Qpd.

Import Qask.

Import Qfm BBCall QaLk Qhq BBCopy QvT Qku Qb2 QdA QwD Qkq QaHw QvU QaK Qdi Qa1 Qbj Qca Qak QeP Qazr QbE QcB Qa5 QaQ QiT QkF Qai QaH Qkx Qe6 Qfg Qeo Qxd Qi1 QcY Qxj Qx5 Qy9 QG Qay QwP QnM Qxs Qu4 Qju QbAj Qms QFJ Qv4 Qaw.
Import Qab QQ Qaj QN QJ Qbp2 QaSH QaEH Qac Qb8 Qap.
Import QkB Qk4.
Import QbPC QaBq.
Import Qgj QbQ Qwz QuX Qcc QbS Qj9 Qau QsN QxF Qclh QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ykkj input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdgB start lower ->Ymi start lower ->YgAu start lower ->YbME start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold Ynv in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w(w2n op))) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YbqT input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YalJ input ctxt s0 k lower a u e e ev rec Yhe(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yaq0 a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->
reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w(w2n op))) ->
forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yi7 op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' & Op2 & Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y5H input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YfSr input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0 & Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YhnE _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0
(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yaq0 a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(YiwO start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)
as[Ok|(z & (en & mid & Reach & ReturnG & Quiet & Origin & Operand & Live & Fits & End) & Exit)].
- left;exact Ok.
- right.
pose proof(Ya4 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(Yf3c(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live)Fits
(proj2(proj1 Live))(or_introl Quiet)ReturnG(N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End)ltac:(intuition congruence)Ex(fun _=>conj Quiet(conj Origin Operand))ltac:(intro Contra;contradiction)).
Qed.
End Qcch.

Module Qa7e.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY QaEg QaLS QaLT QaH2 QaNX QaNY QaNZ QaLV QHw QaN0 QaMm QaKg QaIt QayS QaE7 QaN1 QaN2 Qax4 Quj QaA9 QaFF QeD QAs QGm QaJi Qiw QcA QY QT Qa2 Qke Qan QaK QZ Qf7 QaE QbQ Qaj Qcu QaV Qp1 QaM QQ Qa6 QbS Qab Qai Qao QJ QaW Qac QbA QjA Qaa QN Qaq QdY Qa3 QG.
Import SourceSemantics Parameters.
Import QaKk QuH Qaup Qj9 Qjf Qaj QG.
Import Qk4 QbKj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.

Theorem YitM input ctxt s0 k s t ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yvt s ev rec ->Yab s ev ->Yj t ev 112=Yj s ev 112.
Proof.
intros D start U P Site Fetch Run Time
(root & stack & tail & l & bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & B & Loc & Init & Journal & Log & Apart)Pb.
pose proof(proj1 Init)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k s D Site)as(block & Hb & Floor).
rewrite Bs in Hb;injection Hb as <-.
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(YgM6 input ctxt s0 k Yz s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root Yz s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YIK input ctxt s0 k Yz s h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(Ybmm input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yav9 input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log
(fun h' mid H E Path=>YYt input ctxt s0 k Yz s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2 & _ & _ & _ & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
Qed.
End Qa7e.

Module Qa7f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QiD QjY QaE Q2D Qeg Qgf QlB.
Import Qb8 QVG QaK Qap QbQ Qaj QuH Qaup QRc QMB Qj9 QbAh QQ QbZ Qbp Qab Qai QJ Qaa QN QZO QEZ QG.
Import QW4 QVO Qfq QY Qac.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YfmD input ctxt s0 k lower(a u:S)ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->
eval a Yan=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YPZ a ev rec ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op Yz4)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(Y4A a ev rec Fr Gap St)as(_ & Hand & _).
pose proof(Ycz a ev rec St)as Floor0.
refine(YTS Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Yna h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YQD h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\Yj t ev 112=Yj h ev 112).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(YceH input ctxt s0 k _ YCA h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- exact(YceH input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(YPj input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(Yfb input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(Yesc input ctxt s0 k _ YBq size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack & Obs) & Buf) & Slot).
destruct(Y4A t ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite <-Slot.
Qed.
End Qa7f.

Module Qwo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QapH Qkm BBCopy QdA QuC QvU QaJl Qjf Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN Qc6 QRc Qaz5 Qk4 QaSH QaVv QaNz QaBq Qazr QbE Qa5 QQ QaQ QiT Qab Qai QaH QJ Qgd QN QacP Qy9 QG Qay Qsq Qsc Qju Qaw.
Import Qgj Qa7e QW4 QatD Qa7f QY Qj9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma Ycvs input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
YMw a(w2n op) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->qbb a ev rec u /\
(~List.In(w2n op)YmA ->Yj u ev 112=Yj a ev 112).
Proof.
intros D start U P Warm(Self & Log & Destr & Transient & Storage & Writes & Core)
head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u /\Yj u ev 112=Yj a ev 112) ->
qbb a ev rec u /\(~List.In(w2n b)YmA ->Yj u ev 112=Yj a ev 112))
by(intros(Q & Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E & Buf)|(I & Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)
as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & Ix & T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(Yg3Y input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(YbkK input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(Ycre input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(YitM input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YlCA input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap
(YccY input ctxt s0 k a ev rec D Site Tab)). }
exact(YhjI input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap
(YccY input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(YaqT input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(YaqS input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & aa & ak & Linked & _).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YcCD input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak
D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(YIg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yqp bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)
as(e & r & aa & ak & _ & _ & _ & (Act & _) & L).
pose proof Ex as((Act2 & _) & _).
unfold YD in Act,Act2;rewrite Act2 in Act;injection Act as <-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yhdq input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap
(Yat1 input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(YceA _ _ _ Warm(YanS _ _ _ Core)Acc
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(YfmD input ctxt s0 k lower a u ev rec(w2n b)D U P Site
ltac:(tauto)Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YdDJ input ctxt s0 k lower a u ev rec(w2n b)D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(Ya36[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl))
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YfmD input ctxt s0 k lower a u ev rec 59 D U P Site
(or_intror(or_intror eq_refl))Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YeFn input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(Ya36[60;59]_ _ 60 Warm Core(or_introl eq_refl)
head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YeFf input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l & Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(YdDP _ a u ev rec l(w2n b)M Site Range Fetch(path_mapped _ _ _ _ M Site)
Fr Gap Ex Logs Pb Arena Buf Body).
Qed.

Lemma YgCy input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
YMw a(w2n op) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->Ydo a u ev rec /\Yab u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(Ycvs input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End Qwo.

Module QvQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qmp Qkm BBCopy QtF QbdE Qccg QaCr Qau Qb8 QaK Qa1 Qbj Q37 Qca Qaj Qc6 QQ QaQ QbS QiT Qkv QbPD Qai QcL Qcch Qaf Qao QJ Qlc QaLq QPM Qgd Qwo Qaa QN Qk8 QG Qsc Qju Qwz QxA Qv4 Qaw.
Import QtC Qcc.
Import Qj9 QuX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Lemma YbvW input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YRS[60;59]start lower ->
YAs start lower ->YzN start lower ->YbME start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YaWT _ _(YanS _ _ _ Core))as Calls.
exact(Ykkj input ctxt s0 k lower D U P(YdNk _ _(Ydoy _ _ Calls))Head
(Ykkh input ctxt s0 k lower D U P Calls Head(Yg3C _ _ Paid)
(Yk5G _ _ M Paid)
(Ykka input ctxt s0 k lower D U P Head Cr
(YjRm input ctxt s0 k lower D U P
(YhP0 input ctxt s0 k lower D U P))))).
Qed.

Import Qgj Qdi QbE Qy9 Qa5 Qay QaH QiT Qak QbQ Qap QdA.

Definition payment_rejected(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
Y7(dec_clock x) ->List.In(w2n op)Ynv ->~YbvV a u(w2n op) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->
YG ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.

Lemma Yj8w input ctxt s0 k head lower bs tx msg fence first Live:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->Ymi start lower ->Yp0 start lower ->
YbME start lower ->YbCG start lower /\payment_rejected start lower ->YdLQ start head lower bs tx msg fence first Live ->
YgCT start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch(Dispatch & Reject)Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop & Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass & Other).
pose proof(YAn(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[I _];contradiction).
pose proof(Yn _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:Y7 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl
(Yn _ _ _ _ _ _ At(Ycf head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y7L(w2n fp)(globals(Ybj(Ya2(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(Ya2(dec_clock x))pc)p s ->
YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start s p lower M(Yad _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Ybd4 _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(YMw a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New & Outside).
destruct(classic(List.In(w2n b)Ynv))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qj9.qbb a ev rec u \/QuX.YS7 start a a u ev rec tail lower /\
YeQ4 a u bs tx msg fence first).
{ destruct(classic(YbvV a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(Yei x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\YdU(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YMw;do 7 right;left;exact(conj(eq_sym Q)C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yei x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published & Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_ & _ & Tag & _).
destruct(proj1(Kind fresh(proj1(proj2 Cu)))Tag)as(Create & Address).
exact(Yj8G a u bs tx msg fence first Address(New Create)
parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(Yaxi u(Yjq(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yj8t start a u lower bs tx msg fence first ev rec tail root stack
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest Step Pass
(Yaxi x a bs tx msg fence first eq_refl Keys)). }
pose proof(YgCy input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out & Obs) & _).
pose proof(proj1 Out)as(Et & Ct & _);pose proof(proj1 Entry)as(E & Cur & _).
refine(Yaxi u(Yjq(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yb6g bs tx msg fence first a u ev rec tail root stack
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest Et Ct Obs Pass
(Yaxi x a bs tx msg fence first eq_refl Keys)).
Qed.
End QvQ.

Module Qot.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QY Qcc Qlc Qnl QhC Qbh QcW.
Open Scope N_scope.
Definition Yl5 {F} bs tx msg fence first(s:state 64 F)ev :=
exists pm addr,Yj s ev 112=panSem.Word pm /\Yj s pm 32=panSem.Word addr /\
(YcL bs addr \/Yb4 s bs tx msg fence first addr) /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

 
Definition Ysu {F}(s:state 64 F)ev rec tail :=
(Yj s rec 16=panSem.Word(n2w 2) /\Yj s ev 112=Yj s rec 40) \/
exists(p:word 64)r m pm,List.In(p,r)tail /\Yj s r 16=panSem.Word(n2w 2) /\
Yj s r 40=panSem.Word m /\Yj s ev 112=panSem.Word pm /\
w2n ev+280<=w2n(pm+n2w 32)%w /\Yj s pm 32=Yj s m 32.

Lemma YtE {F}(s:state 64 F)bs tx msg fence first ev rec tail:
YaK s ev rec tail ->Ym4 bs tx msg fence first s ->
Ysu s ev rec tail ->Yl5 bs tx msg fence first s ev.
Proof.
intros C Keys[ (Tag & Pointer) | (p & r & m & pm & I & Tag & Slot & Pointer & Gap & Same) ].
- assert(M:exists m,Yj s rec 40=panSem.Word m).
{ destruct C as(_ & _ & Chain).
inversion Chain as[? ? Root|? ? parent prev kind m rest NZ Link More];subst.
- rewrite Root in Tag;discriminate Tag.
- exists m;exact(proj2(proj2(proj2 Link))). }
destruct M as(m & Slot).
destruct(Keys ev rec tail C ev rec(or_introl eq_refl)Tag m Slot)as(key & Addr & Gap & K).
exists m,key;exact(conj(eq_trans Pointer Slot)(conj Addr(conj(or_intror K)(or_intror Gap)))).
- destruct(Keys ev rec tail C p r(or_intror I)Tag m Slot)as(key & Addr & _ & K).
exists pm,key;exact(conj Pointer(conj(eq_trans Same Addr)(conj(or_intror K)(or_intror Gap)))).
Qed.
End Qot.

Module Qc6I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU QeO Qb8 QsG QMD QBL QyP QaK QZ Qap QaV Qsg Qbr QQ Qbp QaH Qag QVO Qj6 QN Qay Qk5 QNL QFV QhH.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.

Definition YaK5 {F}(origin x:state 64 F)ev rec:=Yaw x ev rec /\Yj x ev 112=Yj origin ev 112.
Lemma Ye81 {F}(origin x y:state 64 F)ev rec:
Yx y=Yx x ->YaK5 origin x ev rec ->YaK5 origin y ev rec.
Proof.
intros D(S & K);split;[exact(Yei x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.

Lemma YfdT {F}(s t:state 64 F)ev rec op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Yz,s)=(None,t) ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->YaK5 s z ev rec) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(Y4A s ev rec Fr Gap St)as(Cls & Hand & Live).
set(a:=(ev+n2w 112)%w)in *;unfold Yj;fold a.
set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Lemma Yhhh {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yaw s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yaw t ev rec /\Yj t ev 112=Yj s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(YbzV s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev & R & Empty & Placed) & Bank & Record).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(YaEC s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem YlwZ {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yaw s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yaw t ev rec /\Yj t ev 112=Yj s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yaw x ev rec /\Yj x ev 112=Yj s ev 112).
refine(Yd0G ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S & K);split;[exact(Yei x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x(S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S & Words)E Good.
destruct S as(St & Bk & R);split;[exact(YXv stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(Y4A x ev rec Fx Gap(conj St(conj Bk R)))as(Cls & _ & _ & Apart & _);
exact(eq_trans(YatQ stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Good)Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj(S & W)E.
destruct(Yhhh x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.

Lemma YlwM {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->YG ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YaK5 origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaU r ->
YaK5 origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(Ye81 origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L & W).
destruct(Yhhh en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(eq_trans K W)).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yzt(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Theorem YlwD {F} exchange(s t:state 64 F)ev rec:
eval s Yan=Some(ValWord(n2w(YJL exchange))) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YJL exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YaK5 s z ev rec).
{ intros z r Run Good;destruct(YaVl exchange)as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>YaK5 s x ev rec)r Route Look eq_refl M
(fun x y=>Ye81 s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:YaK5 s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange;
[refine(YcZB ev rec(fun x=>YaK5 s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|
refine(YcZC ev rec(fun x=>YaK5 s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];
first[exact(fun x(w:YaK5 s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>Ye81 s x y ev rec)
|exact(fun x y a b i j sp r=>YlwM s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St & Bk & R) & W)E Fw;split;
[exact(YXv stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(Y4A x ev rec Fx Gap(conj St(conj Bk R)))as(Cls & _ & _ & Apart & _);
exact(eq_trans(YatQ stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Fw)W)). }
exact(YfdT s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.

Theorem YlwY {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
w2n rec+104<=w2n ev ->Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(YfdT s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YlwZ b(YaY s(n2w b))z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End Qc6I.

Module QdF4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT Qah QU QZY QZL Qfq Qb8 QsG QaK QZ Qap QHm QHg QlM QE6 QGN QXb QaV Qa0 Qbr QQ Qbc Qbp QIS Qag QVO Qc6I QN Qk5 Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YlwQ {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yaw s ev rec ->evaluate(YOc,s)=(r,t) ->Yaf r ->
YaK5 s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOC s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)(w2n nbytes) /\evaluate(YPi,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YaOF x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YaOE x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yaw u ev rec).
{ apply(Ya30 s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaU r)by(destruct r;exact Good ||exact Logic.I).
destruct(Y4A u ev rec Fr Gap Lu)as(Cls & _ & _ & Apart & _).
pose proof(YatQ YPi u z ev rec 2 r _ immediate_tail_checked Mu Fr Gap Lu Apart Cls Tail Flow)as Cells.
split.
- exact(proj1(YfVo s t ev rec hp nbytes r M Fr Low Gap Hp Hi Arg Size Live Run Good)).
- unfold Yj;rewrite(f_equal fst(eq_trans End Last):memory t=memory z),Cells.
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Fr as(_ & HiEv & _);change(w2n ev+280<=2965299200)in HiEv.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YlwO {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yaw s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->YaK5 s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack & Bank & Packet)Run Good;rewrite(YaBF s nbytes Arg)in Run.
destruct(Y4A s ev rec Fr Gap(conj Stack(conj Bank Packet)))as(Cls & _ & _ & Apart & _).
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(YXv(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+ exact(YatQ _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Good).
- pose proof(YXv(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(YatQ _ s u ev rec 1 _ _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))Apart Cls E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(YlwQ u t ev rec hp nbytes r(YP _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
exact(eq_trans After Before).
Qed.
Theorem YlwP {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yaw s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YaK5 s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YasF b Range)as L.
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
destruct(YlwO en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(Yei u t ev rec End Next)|unfold Yj;rewrite(f_equal fst End:memory t=memory u);exact Keep].
Qed.

Theorem YlwN {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Yaw s ev rec ->evaluate(Yz,s)=(None,t) ->
Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Low Gap Hp Hi Live Call.
apply(YfdT s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YlwP b(YaY s(n2w b))z ev rec hp r Range eq_refl M Fr Low Gap Hp Hi Live Run Good).
Qed.
End QdF4.

Module QaGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QI4 QL4 QY Qel Qjf QeJ QaK QZ QaE QRg Qsg QhE QQ QbS Qbp Qx9 QcO QJ QN QG Qk5 Qr9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.



Import Qb8 QsG Qap Qa1 QaH Qay QeO QhH Qac Qca Qer Qd6 QaV.

Import QVO QdF4 Qc6I QLW Qae QctK Q8x Qfq Qkf.
Local Opaque YvU YcE.

Theorem Ycwm input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail(op:word 8)hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
Yer a op ->eval a Yan=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->Yaw a ev rec ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(Yz,a)=(None,out) ->
Ydo a out ev rec /\Yj out ev 112=Yj a ev 112.
Proof.
intros D start Site Price Fetch M N Sx Hp Hi Call.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
pose proof(Ycz a ev rec Sx)as Low.
assert(B:Ypr(w2n op)=true ->Ydo a out ev rec)
by(intro Test;exact(YaVk a out ev rec hp _ Test Fetch M Fe Low Gap Hp Hi Sx Call)).
destruct Price as[[Check|[Push|[Swap|[LoadOp|[Jump|[ex E]]]]]]|Short].
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;right;exact Check|].
exact(Ylwz a out ev rec _ _ Check Fetch M Fe Gap Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Push|].
exact(YlwN a out ev rec hp _ Push Fetch M Fe Low Gap Hp Hi Sx Call).
- split;[apply B;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;rewrite !N.leb_le;exact Swap|].
exact(YlwY a out ev rec _ Swap Fetch M Fe Gap Sx Call).
- exact(Yhhd input ctxt s0 k a out root stack ev rec tail op D Site(or_introl LoadOp)Fetch M N Sx Call).
- exact(Yhhd input ctxt s0 k a out root stack ev rec tail op D Site(or_intror Jump)Fetch M N Sx Call).
- split;[apply B;rewrite E;destruct ex;reflexivity|].
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite E in Fetch.
exact(YlwD ex a out ev rec Fetch M Fe Gap Sx Call).
- split;[|exact(proj1(proj2(Ye7S a out ev rec op Short Fetch M Fe Gap Sx Call)))].
destruct Short as[E|(other & Active & Test)].
+ exact(YaqZ a out ev rec op E Fetch M Fe Gap Sx Call).
+ unfold YD in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as <-.
exact(YatK a out ev rec op M Fe Gap Sx Test Fetch Call).
Qed.
End QaGB.

Module QaMr.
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
Import alignment.
Import SourceSemantics Parameters.
Import QbT Qdp Qaq QhC QaR QTL Qbf Qar Q2w Qad.
Open Scope N_scope.

Lemma YeOa(owns:word 64->N->Prop)key:
aligned 3 key ->Yb5 20 owns key ->
forall j,j=0 \/j=8 \/j=16 ->
exists b n,owns b n /\w2n b<=w2n key+j /\w2n key+j+8<=w2n b+n.
Proof.
intros Al(Size & Cover)j J.
apply aligned_w2n in Al;change(w2n key mod 8=0)in Al.
assert(Small:j<20)by lia.
destruct(Cover _(ex_intro _ j(conj Small eq_refl)))as(b & n & O & Fit).
unfold YA in Fit;rewrite(Ynn key 20 j Size Small)in Fit.
exists b,n;split;[exact O|lia].
Qed.

 
Lemma Y31 {F}(s:state 64 F)bs tx msg fence first owns key:
YZ s bs tx msg fence first owns ->
aligned 3 key ->w2n msg+176<=w2n key ->Yb5 20 owns key ->
Yb4 s bs tx msg fence first key.
Proof.
intros R Al Floor Cover.
destruct(YeOa owns key Al Cover 0(or_introl eq_refl))as(b0 & n0 & O0 & L0 & H0).
destruct(YeOa owns key Al Cover 8(or_intror(or_introl eq_refl)))as(b1 & n1 & O1 & L1 & H1).
destruct(YeOa owns key Al Cover 16(or_intror(or_intror eq_refl)))as(b2 & n2 & O2 & L2 & H2).
split;[exact Al|split;[exact Floor|]].
exists(fun b len=>owns b len \/b=key /\len=24);split;[|right;auto].
apply(Ya82 s bs tx msg fence first owns(fun b len=>b=key /\len=24)R).
- intros hp old fresh warm P Bl Tx Wa G r I b n c k(-> & ->)Seg.
destruct(proj1 G r I)as((Base & _ & Wide & Contents) & Away).
pose proof(Ycu s hp _ _ _ _ Contents Base Wide c k Seg)as(_ & Size & _).
pose proof(Away b0 n0 c k O0 Seg)as A0.
pose proof(Away b1 n1 c k O1 Seg)as A1.
pose proof(Away b2 n2 c k O2 Seg)as A2.
clear -A0 A1 A2 L0 L1 L2 H0 H1 H2 Size;unfold YS in *;lia.
- intros b len(-> & ->).
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds b0 n0 O0)as(B & _).
pose proof(Bounds b2 n2 O2)as(_ & _ & T).
split;[lia|split;[reflexivity|intros hp P]].
unfold Yo in H,P;rewrite H in P;injection P as <-;lia.
Qed.
End QaMr.

Module QkL.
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
Import alignment.
Import SourceSemantics Parameters.
Import QaMr Qot Qdp QaR Qnl QY Qap QZ.
Open Scope N_scope.

Definition YiM {F}(head:state 64 F)msg owns:=
forall key,Yj head msg 32=panSem.Word key ->Yb5 20 owns key.

 
Definition Ycyb {F}(head x:state 64 F)bs msg ev:=
exists pm key,Yj x ev 112=panSem.Word pm /\Yj x pm 32=panSem.Word key /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w) /\
(YcL bs key \/
Yj head msg 32=panSem.Word key /\aligned 3 key /\w2n msg+176<=w2n key).

Lemma YtR {F}(head x:state 64 F)bs tx msg fence first ev owns:
YiM head msg owns ->
YZ x bs tx msg fence first owns ->
Ycyb head x bs msg ev ->
Yl5 bs tx msg fence first x ev.
Proof.
intros Root R(pm & key & Link & Field & Place & Origin).
exists pm,key;refine(conj Link(conj Field(conj _ Place))).
destruct Origin as[Sep|(At & Al & Low)];[now left|right].
exact(Y31 x bs tx msg fence first owns key R Al Low(Root key At)).
Qed.

Lemma YkyF {F}(head x:state 64 F)bs msg ev pm parent:
YG parent ->
Yj x ev 112=panSem.Word pm ->
Yj x pm 32=panSem.Word(parent+n2w 240)%w ->
w2n ev+280<=w2n(pm+n2w 32)%w ->
Ycyb head x bs msg ev.
Proof.
intros(Low & High & _)Link Key Upper.
exists pm,(parent+n2w 240)%w;refine(conj Link(conj Key(conj(or_intror Upper)(or_introl _)))).
right;change(w2n parent+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(2952790016<=w2n parent)in Low.
change(2952790016<=w2n parent+240 /\w2n parent+240+20<=18446744073709551616);lia.
Qed.
End QkL.

Module QahZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QaW0 QY Qgw Qia QZ QbS Qlc Qot QkL Qjp QnQ.
Open Scope N_scope.
Local Opaque evaluate.

Section Frames.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

 
Definition Ybao(s:S) (frames:list(word 64*word 64)) :=
forall prefix p r rest,frames=List.app prefix((p,r)::rest) ->
Ycyb head s bs msg p \/ Ysu s p r rest.

Lemma YaLv s p r rest:
Ybao s((p,r)::rest) <->
(Ycyb head s bs msg p \/ Ysu s p r rest) /\Ybao s rest.
Proof.
split.
- intro All;split;[exact(All nil p r rest eq_refl)|].
intros pre q u xs E;apply(All((p,r)::pre));cbn;now rewrite <-E.
- intros(H & T) [|a pre]q u xs E;cbn in E.
+ injection E as <- <- <-;exact H.
+ injection E as _ E;exact(T pre q u xs E).
Qed.

Lemma Yhhb(s t:S)ev rec tail root stack tx fence first:
nested_frames root stack((ev,rec)::tail) ->YdV s t ev rec ->
Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YakC bs tx msg fence first s p r) ->
Ybao s((ev,rec)::tail) ->Ybao t((ev,rec)::tail).
Proof.
intros N Obs Active Root Keys Old pre p r rest E.
pose proof(proj1(Ypi _ _ _ _ _ N))as Links.
assert(Keep:forall q u,List.In(q,u)((ev,rec)::tail) ->
forall i,List.In i YaWI ->Yj t u i=Yj s u i)
by(intros q u I i W;exact(Obs _(Links(q,u)I i W))).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a).
{ intros a A;apply Obs;split;[now right|intro Eq].
pose proof(YbKv _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in A;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia. }
assert(Above:forall q u,List.In(q,u)((ev,rec)::tail) ->w2n ev<=w2n q).
{ intros q u[Eq|I];[injection Eq as <- <-;lia|].
pose proof(proj1(Ylf _ _ _ _ _ N q u I)).
pose proof(YbKv _ _ _ N q u(or_intror I));lia. }
assert(I:List.In(p,r)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now left).
pose proof(Above p r I)as Low.
assert(Field:Yj t p 112=Yj s p 112).
{ destruct I as[Eq|J];[injection Eq as <- <-;exact Active|].
destruct(Ylf _ _ _ _ _ N p r J)as(B & _ & Roof & _).
pose proof(YbKv _ _ _ N p r(or_intror J)).
change scratchEnd with 2965299200 in Roof.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old pre p r rest E)as[(pm & k & A & B & Place & Src)|[(Tag & Ptr)|(q & u & m & pm & J & Tag & Slot & Ptr & Gap & Same)]].
- left;exists pm,k;rewrite Field;refine(conj A(conj _(conj Place Src))).
destruct Place as[->|G];[now rewrite Root|].
unfold Yj;rewrite High by lia;exact B.
- right;left;rewrite Field, (Keep p r I)by(cbn;tauto).
rewrite(Keep p r I 40)by(cbn;tauto);auto.
- assert(J0:List.In(q,u)((ev,rec)::tail))by(rewrite E;apply List.in_or_app;right;now right).
destruct(Keys q u J0 Tag m Slot)as(k & _ & Bound & _).
pose proof(Above q u J0).
right;right;exists q,u,m,pm.
rewrite Field, (Keep q u J0 16), (Keep q u J0 40)by(cbn;tauto).
refine(conj J(conj Tag(conj Slot(conj Ptr(conj Gap _))))).
unfold Yj;rewrite !High by lia;exact Same.
Qed.

Lemma YlwF(s:S)ev rec tail child top cm pm:
Ybao s((ev,rec)::tail) ->
Yj s child 112=panSem.Word cm ->
Yj s ev 112=panSem.Word pm ->
Yj s cm 32=Yj s pm 32 ->
w2n child+280<=w2n(cm+n2w 32)%w ->
Ybao s((child,top)::(ev,rec)::tail).
Proof.
intros Frames Link Parent Copy High.
apply YaLv;split;[|exact Frames].
destruct(proj1(proj1(YaLv s ev rec tail)Frames))as
[(p & k & A & B & _ & Src)|[(Tag & Ptr)|(q & r & m & p & I & Tag & Slot & Ptr & _ & Same)]].
- rewrite Parent in A;injection A as <-.
left;exists cm,k;exact(conj Link(conj(eq_trans Copy B)(conj(or_intror High)Src))).
- right;right;exists ev,rec,pm,cm.
exact(conj(or_introl eq_refl)(conj Tag(conj(eq_trans(eq_sym Ptr)Parent)(conj Link(conj High Copy))))).
- rewrite Parent in Ptr;injection Ptr as <-.
right;right;exists q,r,m,cm.
exact(conj(or_intror I)(conj Tag(conj Slot(conj Link(conj High(eq_trans Copy Same)))))).
Qed.
End Frames.
End QahZ.

Module Qlr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY Qgw Qcc QaE QbS Qlc Qot QahZ QkL QcY Qbh.
Open Scope N_scope.
Local Opaque evaluate.

Import alignment.

Section Stack.
Context {F:Type}(head:state 64 F)(bs msg:word 64).
Local Abbreviation S:=(state 64 F).

Definition Yob(s:S):=forall ev rec tail,YaK s ev rec tail ->
Ybao head bs msg s((ev,rec)::tail).

Lemma Yd1T:
YmQ head ->
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->
(exists key,Yj head msg 32=panSem.Word key /\aligned 3 key=true /\w2n msg+176<=w2n key) ->
Yob head.
Proof.
intros(e & r & E & R & Tag)Pointer(key & Cell & A & Floor)ev rec tail(X & Y & Ch).
rewrite E in X;injection X as <-;rewrite R in Y;injection Y as <-.
pose proof(Ylb _ e r _ Ch _(spill_root head e r Tag))as Eq.
injection Eq as ->.
apply YaLv;split.
- left;exists msg,key;exact(conj(Pointer e E)(conj Cell(conj(or_introl eq_refl)(or_intror(conj Cell(conj A Floor)))))).
- intros[|i pre]p q rest Bad;discriminate Bad.
Qed.

Lemma YtT(s:S)ev rec tail:
Yob s ->YaK s ev rec tail ->~Ysu s ev rec tail ->
Ycyb head s bs msg ev.
Proof.
intros Old Chain Miss.
destruct(proj1(proj1(YaLv head bs msg s ev rec tail)(Old ev rec tail Chain)))as[Result|Bad];tauto.
Qed.

Lemma Yd1S(s:S)ev rec tail:
YaK s ev rec tail ->Ybao head bs msg s((ev,rec)::tail) ->Yob s.
Proof.
intros(A & B & Chain)Good e r fs(E & R & Other).
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Chain _ Other)as Eq;injection Eq as <-;exact Good.
Qed.

Lemma Yhhi(s t:S)ev rec tail root stack tx fence first:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YdV s t ev rec ->Yj t ev 112=Yj s ev 112 ->
Yj t msg 32=Yj s msg 32 ->
Ym4 bs tx msg fence first s ->Yob s ->
Ybao head bs msg t((ev,rec)::tail).
Proof.
intros C N O A M Keys Old.
exact(Yhhb head bs msg s t ev rec tail root stack tx fence first N O A M
(Keys ev rec tail C)(Old ev rec tail C)).
Qed.

Lemma YlwX(s t:S)child top ev rec tail root stack tx fence first:
YaK s child top((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->
YaK t ev rec tail ->YdV s t ev rec ->
Yj t ev 112=Yj s ev 112 ->Yj t msg 32=Yj s msg 32 ->
Ym4 bs tx msg fence first s ->Yob s ->Yob t.
Proof.
intros C N Ct O A M Keys Old.
apply(Yd1S t ev rec tail Ct).
exact(Yhhb head bs msg s t ev rec tail root stack tx fence first N O A M
(fun p r I=>Keys child top _ C p r(or_intror I))
(proj2(proj1(YaLv head bs msg s child top _)(Old child top _ C)))).
Qed.
End Stack.
End Qlr.

Module QaNB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QzZ QaVm QIQ Q0F QciY QFO QaIQ QdA QY QU Qgw Qia QZ Qcc QaE QbS QJ Qlc Qot QahZ QkL Qlr Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate.

Section Switch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).
Local Abbreviation T:=(Yob head bs msg).
Local Abbreviation Keys:=(Ym4 bs tx msg fence first).









Lemma YlwV(start s t:S)child top parent prev tail:
YbL start s ->YaK s child top((parent,prev)::tail) ->
YD t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
YdV s t parent prev ->Yj t parent 112=Yj s parent 112 ->
Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev & r & fs & root & stack & Ex & N & Spill & _)Chain.
pose proof(proj1 Ex)as(E & R & _).
pose proof Chain as(A & B & Ch).
unfold YD in E;rewrite A in E;injection E as <-.
rewrite B in R;injection R as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.

intros Act Cur Obs Ptr Cell Old Targets.
refine(YlwX head bs msg s t child top parent prev tail root stack0 tx fence first Chain Sub _ Obs Ptr Cell Old Targets).
split;[exact Act|split;[exact Cur|]].
inversion Ch as[|? ? a b k m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(rest & L);injection L as <- <- <-.
exact(Yo4 s t parent prev _ _ More(proj1(Ypi _ _ _ _ _ Sub))Obs).
Qed.

Lemma Yd1P(start s t:S):
YbL start s ->
(forall ev rec,YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\YdV s t ev rec /\Yj t ev 112=Yj s ev 112) ->
Yj t msg 32=Yj s msg 32 ->Keys s ->T s ->T t.
Proof.
intros(ev & rec & tail & root & stack & ((Act & Cur & _) & _) & Nest & Ch & _)Same Cell Old Targets.
destruct(Same ev rec Act Cur)as(A & C & Obs & Ptr).
apply(Yd1S head bs msg t ev rec tail).
- exact(conj A(conj C(Yo4 s t ev rec _ _ Ch(proj1(Ypi _ _ _ _ _ Nest))Obs))).
- exact(Yhhi head bs msg s t ev rec tail root stack tx fence first
(conj Act(conj Cur Ch))Nest Obs Ptr Cell Old Targets).
Qed.
End Switch.
End QaNB.

Module QaG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdA QY Qfq Qb8 QaK QZ Qdi Qa1 Qbj Qca QaE Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab QaH QcO Qor QJ Qac Qag QaFU Qlc QaGB Qlr QaNB Qaa QaR QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Import Qak QiT Qo3.

Definition Ydcw {F}(x y u:state 64 F)j pc:=
~YbM(dec_clock x)y j /\
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
y=Yjq(dec_clock x)u pc.

Section Driver.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Yob head bs msg).

Definition YcDB :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->T x ->
T y /\Yj y msg 32=Yj x msg 32.

Definition YlwU :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->T x ->
(YbM(dec_clock x)y j \/
(exists pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
Ydcw x y u j pc /\reached driver head Yz a /\
reached QG.entry_call start Yz a /\
eval a Yan=Some(ValWord(w2w op)) /\ ~Yer a op /\
evaluate(Yz,a)=(None,u) /\ Yl y=Yl u)) ->T y /\Yj y msg 32=Yj x msg 32.
End Driver.

Theorem YlwG input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->
YlwU start head cut bs tx msg fence first Live ->
YcDB start head cut bs tx msg fence first Live.
Proof.
intros D start M At Heap Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct(classic(YbM(dec_clock x)y j))as[Clean|NC];[apply Rest;now left|].
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
destruct(Qcy.YeF x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Ynt _ _ _(proj1 Mi)Run W)as[Finish|(pc & u & byte & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w Guard NZ Cl))as LocalBody.
pose proof(YlC _ head(dec_clock x)y j pc(proj1 Mi)LocalBody Run W NC Pc)as Here.
pose proof(Yn _ _ _ _ _ _ At Here)as Site.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(classic(Yer a byte))as[Test|No].
2:{ assert(Path:Ydcw x y u j pc).
{ split;[exact NC|split;[exact Pc|]].
destruct(YbhF(dec_clock x)y(proj1 Mi)Run)as[(mid & fin & Sel & Done & Fm & FinRun & ->)|(q & v & Q & E & Y)].
- exfalso;apply NC.
destruct(YaQ YI Ybv mid)as(j' & J').
apply(YDe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';exact(conj Sel(conj Done(conj Fm(conj FinRun(conj J'(conj eq_refl(or_introl eq_refl))))))).
- rewrite Pc in Q;injection Q as <-;fold a in E;rewrite Call in E;injection E as <-;exact Y. }
apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj No(conj Call End)))). }
destruct(Heap x Lx)as(owns & hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & Msg & Bound & _).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl LiveX)as Entry.
destruct(Ycwm input ctxt s0 k a u root stack ev rec tail byte hp D Site Test Fetch Mi Nest Entry H Hi Call)
as((EndStack & Obs) & Ptr).
destruct(YEK a u ev rec hp byte Test Fetch Mi Fr(Ycz a ev rec Entry)
Gap(proj1 Entry)H Hi Call)as(_ & _ & Keep).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
refine(Yd1P head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold YD in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(Yei u y ev rec(f_equal(@Yx _)End)EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaG6.

Module QaG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQB Qatb Qata Qadj QGu QuN QZS Q1l QY Qah Qel Qjf Qfq Qb8 QaK QZ Qap Qnz Qawa QGB QhE QQ Qbp Qab QJ QaAr QVO QaR QN QG Qk5 Qaz Qby QeY QQQ Qahp.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Import SourceSemantics.
Import ListNotations.
Import HostMemory.

Lemma YjAm {F}(s:state 64 F)ev rec a:
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n a+8<=scratchStart ->
Yls ev rec a /\Yen ev rec a /\cellP s ev rec a(memory s a).
Proof.
intros Fr Gap L Small.
pose proof(Ycz s ev rec L)as Low.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(A:forall i,i<=232 ->a<>(ev+n2w i)%w).
{ intros i I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split;[left;exact Small|intros i I;apply A;cbn in I;lia]|split].
- split;[intros i I;apply A;cbn in I;lia|].
intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact L|split;[|reflexivity]].
intros bank c B C;destruct(proj2(proj2(proj2(proj1 L))))as(base & h & cap & fp & top & B' & _ & _ & _ & _ & Fit & _).
rewrite B in B';injection B' as <-;left;lia.
Qed.

Lemma YcDz input ctxt s0 k s t ev rec(op:word 8)bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(w2w op)) ->YakB op ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YZ s bs tx msg fence first owns ->w2n(YE bs)+64<=w2n tx ->
evaluate(Yz,s)=(None,t) ->
Ydo s t ev rec /\Yj t ev 112=Yj s ev 112 /\Yj t msg 32=Yj s msg 32.
Proof.
intros D start M0 Site Fetch Byte Fr Gap Live
(hp & old & fresh & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & Bs & _)End Call.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
change(w2n hp<=scratchStart)in Max.
pose proof(Ycz s ev rec Live)as Small.
pose proof(proj1 Live)as Stack.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
set(addr:=(ev+n2w 112)%w).
assert(High:scratchStart<=w2n addr)by(unfold addr;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y4A s ev rec Fr Gap Live)as(Class & Hand & Cell).
set(key:=(msg+n2w 32)%w).
assert(Off:w2n key=w2n msg+32)by(unfold key;apply Yq;pose proof(w2n_lt hp);lia).
destruct(YjAm s ev rec key Fr Gap Live ltac:(lia))as(Ck & Hk & Lk).
change(eval s Yan=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Byte as[Ar|[B64|B92]].
- destruct(Y3B input ctxt s0 k s D Site)as(q & ws & B & W & Digits).
rewrite Bs in B;injection B as <-.
destruct Ar as[A|A].
+ assert(C:Yavl(w2w op)=true /\YYo(w2w op)=true).
{ change(Yavl(n2w(w2n op))=true /\YYo(n2w(w2n op))=true).
destruct A as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;split;reflexivity. }
split;[exact(YRA input ctxt s0 k s t ev rec _ D Site(proj2 C)Fetch M Fr Gap Live Call)|split].
* exact(YcHG input ctxt s0 k s t ev rec addr ws _ D Site(proj1 C)Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
* exact(YcHG input ctxt s0 k s t ev rec key ws _ D Site(proj1 C)Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
+ destruct(YcfO _ A)as(C & Pr).
split;[exact(YRA input ctxt s0 k s t ev rec _ D Site Pr Fetch M Fr Gap Live Call)|split].
* exact(Ybbs input ctxt s0 k s t ev rec addr ws _ D Site C Fetch Fr Gap Class Hand W ltac:(lia)Cell Call).
* exact(Ybbs input ctxt s0 k s t ev rec key ws _ D Site C Fetch Fr Gap Ck Hk W ltac:(lia)Lk Call).
- rewrite B64 in Fetch.
split;[exact(YRA input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call)|split].
+ exact(YaTf start s t ev rec addr bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Class Hand Bs ltac:(lia)ltac:(right;lia)Cell Call).
+ exact(YaTf start s t ev rec key bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Ck Hk Bs ltac:(lia)ltac:(right;lia)Lk Call).
- rewrite B92 in Fetch.
split;[exact(Yapw input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Call)|split].
+ exact(YbAc input ctxt s0 k s t ev rec addr D Site Fetch M Fr Gap Class Hand High Cell Call).
+ destruct(YJf input ctxt s0 k s D Site)as(bs0 & kb & A & B & Key & Before).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)ProofBatch0084.Qahp.tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1 & Keys & W).
apply(W key);[unfold YRg;lia|lia].
Qed.
End QaG7.

Module QaOc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdA QY Qfq Qb8 QaK QZ Qdi Qa1 Qbj Qca QaE Qc6 QbE Qa5 QQ QaQ QbS Qcy Qab QaH QcO Qor QJ Qac Qag QaFU Qlc QaGB Qlr QaNB Qaa QaR QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Import QaG6 QaG7 QaAr Qjf Qap Qaj Qb9 Qaz.
Section Driver.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Context(start head:S)(cut:N)(bs tx msg fence first:word 64)(Live:S->Prop).
Local Abbreviation T:=(Yob head bs msg).

Definition YcDw(other:S->word 8->Prop) :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->T x ->
(YbM(dec_clock x)y j \/
(exists pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
Ydcw x y u j pc /\reached driver head Yz a /\
reached QG.entry_call start Yz a /\
eval a Yan=Some(ValWord(w2w op)) /\ other a op /\
evaluate(Yz,a)=(None,u) /\ Yl y=Yl u)) ->T y /\Yj y msg 32=Yj x msg 32.
End Driver.


Definition Ydhm {F}(a:state 64 F)(op:word 8):=
~Yer a op /\ ~YakB op.

Theorem YlwR input ctxt s0 k head cut bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n tx ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->
YcDw start head cut bs tx msg fence first Live Ydhm ->
YcDB start head cut bs tx msg fence first Live.
Proof.
intros D start At Bound Heap Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YlwG input ctxt s0 k head cut bs tx msg fence first Live D M At Heap _).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(classic(YakB byte))as[Test|Other].
2:{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj(conj No Other)(conj Call End)))). }
destruct(Heap x Lx)as(owns & Rt).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl LiveX)as Entry.
destruct(YcDz input ctxt s0 k a u ev rec byte bs tx msg fence first owns D M Site Fetch Test Fr Gap Entry(Ya1 x a bs tx msg fence first eq_refl owns Rt)Bound Call)
as((EndStack & Obs) & Ptr & Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(Yd1P head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold YD in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(Yei u y ev rec(f_equal(@Yx _)End)EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.
End QaOc.

Module QdF5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY Qgw Qia Qcc Qj9 QuX QbS Qlc QahZ QkL Qlr Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate.

Section Published.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(head:S)(bs tx msg fence first:word 64).

 
Definition child_address(t:S)ev child fresh :=
(Yj t fresh 16=panSem.Word(n2w 2) /\Yj t child 112=Yj t fresh 40) \/
exists cm,Yj t child 112=panSem.Word cm /\w2n child+280<=w2n(cm+n2w 32)%w /\
(Yj t cm 32=panSem.Word(ev+n2w 240)%w \/
exists pm,Yj t ev 112=panSem.Word pm /\Yj t cm 32=Yj t pm 32).

Lemma Ykj2(start a u:S)lower ev rec tail root stack:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
qbb a ev rec u \/ YS7 start a a u ev rec tail lower ->
Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->
(forall child fresh,YaK u child fresh((ev,rec)::tail) ->child_address u ev child fresh) ->
Ym4 bs tx msg fence first a ->Yob head bs msg a ->Yob head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
pose proof(proj1(Ypi _ _ _ _ _ N))as Links.
assert(More:YdV a u ev rec ->Ybao head bs msg u((ev,rec)::tail)).
{ intro Obs;exact(Yhhi head bs msg a u ev rec tail root stack tx fence first C N Obs Ptr Root Keys Targets). }
destruct Cases as[((Out & Obs) & _)|(Obs & _ & _ & child & fresh & kind & m & Et & Ct & _ & _ & _ & NZ & Link & _)].
- pose proof(proj1 Out)as(E & R & _).
apply(Yd1S head bs msg u ev rec tail);[|exact(More Obs)].
exact(conj E(conj R(Yo4 a u ev rec _ _(proj2(proj2 C))Links Obs))).
- pose proof(Yo4 a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaK u child fresh((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
apply(Yd1S head bs msg u child fresh _ Next).
destruct(Address child fresh Next)as[Tag|(cm & Site & Gap & [Mask|(pm & Parent & Copy)])].
+ apply YaLv;split;[right;now left|exact(More Obs)].
+ apply YaLv;split;[left|exact(More Obs)].
exact(YkyF head u bs msg child cm ev(proj1(proj1(YaJ _ _ _ N)))Site Mask Gap).
+ exact(YlwF head bs msg u ev rec tail child fresh cm pm(More Obs)Site Parent Copy Gap).
Qed.
End Published.
End QdF5.

Module QaPt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QY Qgw Qia Qcc Qj9 QuX QbS Qlc QahZ QkL Qlr Qbh Qjp.
Open Scope N_scope.
Local Opaque evaluate.

Import QaE4 QaW0 QU Qot QZ QaK Qj3 QJ QN Qag Qclj QbDM QaE QdF5 QdA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YhUi {F}(a en:state 64 F)ev :=
exists sender recipient,Ya en(strlit "caller")sender /\Ya en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/
exists pm,Yj a ev 112=panSem.Word pm /\Yj a pm 32=panSem.Word recipient).

Import QaR Qae Qap.
Lemma YkUy(head:S)bs tx msg fence first ev:
(exists owns,YZ head bs tx msg fence first owns) ->
Qap.YG ev ->YaaW ev(msg+n2w 32)%w.
Proof.
intros(owns & hp & old & fresh & warm & _ & _ & Max & _ & _ & _ & Size & Room & _)
(Floor & Limit & _).
change(w2n Yy)with 2952790016 in Max.
change(scratchStart)with 2952790016 in Floor.
change(scratchEnd)with 2965299200 in Limit.
assert(Off:forall p:word 64,w2n p<=2965299200 ->forall i,i<=32 ->
w2n(p+n2w i)%w=w2n p+i).
{ intros p Hi i Le;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- left;rewrite Off by lia;lia.
Qed.

Lemma Ykkz(head a u:S)bs tx msg fence first ev rec tail root stack child fresh op:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
YdV a u ev rec ->Yj u ev 112=Yj a ev 112 ->
Yj u msg 32=Yj a msg 32 ->Ym4 bs tx msg fence first a ->
Yob head bs msg a ->YD u child ->
YgH4 a u op ->(exists owns,YZ a bs tx msg fence first owns) ->child_address u ev child fresh.
Proof.
intros C N Obs Ptr Root Old Targets Active
(en & mid & ch & cm & At & Run & Exit & Act & Link & Above & Args & Supply) (owns & Rt).
unfold YD in Act;rewrite Active in Act;injection Act as <-.
assert(Bound:forall pm,Yj a ev 112=panSem.Word pm ->pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
{ intros pm Parent;destruct(proj1(proj1(YaLv head bs msg a ev rec tail)(Targets ev rec tail C)))as
[(q & key & Eq & _ & Place & _)|Saved].
- rewrite Parent in Eq;injection Eq as <-;exact Place.
- destruct(YtE a bs tx msg fence first ev rec tail C Old Saved)as(q & key & Eq & _ & _ & Place).
rewrite Parent in Eq;injection Eq as <-;exact Place. }
assert(Keep:forall z:S,YdV a z ev rec ->
forall pm,Yj a ev 112=panSem.Word pm ->
(Yj a ev 112=panSem.Word msg ->Yj z msg 32=Yj a msg 32) ->
Yj z pm 32=Yj a pm 32).
{ intros z Watch pm Parent Low.
destruct(Bound pm Parent)as[->|High];[exact(Low Parent)|].
apply Watch;split;[now right|intro Eq].
pose proof(YbKv _ _ _ N ev rec(or_introl eq_refl)).
rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YkUy a bs tx msg fence first ev(ex_intro _ owns Rt) (proj1(proj1(YaJ _ _ _ N))))as Safe.
destruct(Supply ev rec(proj1 C)(proj1(proj2 C)))as(Watch & ParentSlot & Quiet & Paid).
assert(Actual:YhUi a en ev).
{ destruct(classic(op=244 \/op=250))as[Q|Other].
2:{ destruct(Paid Other)as(sender & recipient & Caller & To & Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|(pm & Parent & Read)];[now left|right].
exists pm;split;[exact Parent|apply Read].
destruct(Bound pm Parent)as[->|High];[exact Safe|].
split;[intro Eq|right;lia].
pose proof(proj1(proj1(YaJ _ _ _ N)))as(_ & Limit & _).
change(w2n ev+280<=2965299200)in Limit.
rewrite Eq in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Quiet Q)as(Preserved & pm & Parent & sender & recipient & Caller & To & Kind).
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right].
exists pm;split;[exact Parent|].
rewrite <-(Keep en Watch pm Parent(fun _=>eq_trans(eq_sym(Preserved bs tx msg fence first owns Rt))Root));exact Inherited. }
destruct Actual as(sender & recipient & Caller & To & Kind).
pose proof(proj2(Args sender recipient Caller To))as Field.
right;exists cm;refine(conj Link(conj Above _)).
destruct Kind as[->|(pm & Parent & Same)];[now left|right].
exists pm;split;[exact(eq_trans Ptr Parent)|].
symmetry;rewrite Field,<-Same.
exact(Keep u Obs pm Parent(fun _=>Root)).
Qed.

 
Lemma Ykj3(head start a u:S)bs tx msg fence first lower ev rec tail root stack op:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
qbb a ev rec u \/ YS7 start a a u ev rec tail lower /\Yc2T a u op ->
Yj u ev 112=Yj a ev 112 ->Yj u msg 32=Yj a msg 32 ->
(exists owns,YZ a bs tx msg fence first owns) ->
Ym4 bs tx msg fence first a ->Yob head bs msg a ->Yob head bs msg u.
Proof.
intros C N Cases Ptr Root Address Keys Targets.
refine(Ykj2 head bs tx msg fence first start a u lower ev rec tail root stack C N _ Ptr Root _ Keys Targets).
- destruct Cases as[LocalCase|(New & _)];auto.
- intros child fresh Next.
destruct Cases as[((Ex & Obs) & _)|(New & Kind)].
+ destruct Next as(A & B & Ch).
destruct(proj1 Ex)as(Act & Cur & _).
unfold YD in Act;rewrite A in Act;injection Act as ->.
rewrite B in Cur;injection Cur as ->.
pose proof(Yo4 a u ev rec _ _(proj2(proj2 C))
(proj1(Ypi _ _ _ _ _ N))Obs)as Old.
pose proof(Ylb _ _ _ _ Old _ Ch)as E.
apply(f_equal(@List.length _))in E;cbn in E;lia.
+ specialize(Kind fresh(proj1(proj2 Next))).
destruct(classic(Yj u fresh 16=panSem.Word(n2w 2)))as[Tag|Other].
2:{ assert(NC:~(op=240 \/op=245))by(intro Cr;exact(Other(proj1(proj2 Kind)Cr))).
exact(Ykkz head a u bs tx msg fence first ev rec tail root stack child fresh op
C N(proj1 New)Ptr Root Keys Targets(proj1 Next) (proj2(proj2 Kind)NC)Address). }
destruct(proj1 Kind Tag)as(_ & ch & cr & m & key & Act & Cur & _ & Link & Slot & _).
destruct Next as(A & B & _);unfold YD in Act.
rewrite A in Act;injection Act as <-.
rewrite B in Cur;injection Cur as <-.
left;exact(conj Tag(eq_trans Link(eq_sym Slot))).
Qed.
End QaPt.

Module QaG8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qj2 QY Qon Qau Qjf Qfq Qb8 Qan QaK QZ Qap QbQ Qrs Qqd QQ Qru QoI QdS QjM Qab QJ Qbxn QVO QaR QN QG QmK QoT Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YcDx input ctxt s0 k a u v ev rec bs tx msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz a ->
Yl4 a v ->eval a Yan=Some(ValWord(n2w v)) ->
evaluate(Yz,a)=(None,u) ->Y7 a ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YZ a bs tx msg fence first owns ->w2n YF<=w2n bs ->
Ydo a u ev rec /\Yj u ev 112=Yj a ev 112 /\Yj u msg 32=Yj a msg 32.
Proof.
intros D start M Site Test Fetch Body Arena L Buf Fr Gap
(hp & old & fresh & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _)S.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(Ycz a ev rec L)as Lo.
pose proof(YQB start a M(Yad guestAst _ s0 D)Site)as ReadyK.
split;[exact(proj1(YeQ3 input ctxt s0 k a u v ev rec D M Site Test Fetch Body Ma Arena L Buf Fr Gap))|split].
2:{ destruct(Yadz input ctxt s0 k a u v ev rec hp D Site Test ReadyK Ma Arena L Buf Fetch Fr Lo Gap Ptr Max Body)
as(_ & _ & Keep).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Y4A a ev rec Fr Gap L)as(C & H & P).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
set(x:=(ev+n2w 112)%w)in *.
assert(O:w2n x=w2n ev+112)by(unfold x;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n rec<=w2n x)by lia.
assert(N32:x<>(ev+n2w 32)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N40:x<>(ev+n2w 40)%w)by(intro E;apply(f_equal w2n)in E;rewrite O,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia).
pose proof(proj1(proj1 L))as E.
destruct Test as[->|[(Copy & Ready)|[->|[(rev & ->)|(Store & Check)]]]].
- exact(Ycqt input ctxt s0 k a u ev rec x D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P ReadyK Body).
- destruct(Yub a ev Buf Arena(Ready ev E))as(Lc & Gc & Gc2 & Alc & Rfc).
destruct Copy as[->|[->|[->| ->]]].
+ exact(Ybc1 input ctxt s0 k a u true ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ exact(Ybc1 input ctxt s0 k a u false ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc P Body).
+ exact(Ycxj input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
+ exact(Ycsq input ctxt s0 k a u ev rec x _ _ D Site Fetch Ma Fr Gap Lo C H R N32 N40 Buf Arena P Lc Gc Gc2 Alc Rfc Body).
- exact(Yb3V a u ev rec x Fetch Ma Fr Gap C H R N32 N40 Buf Arena P Body).
- refine(Yb5i input ctxt s0 k a u rev ev rec x D Site Fetch Ma Fr Gap C H R N32 N40 _ Buf Arena P Body).
intros i I;unfold Ylg;cbn[YO9 List.In]in I;lia.
- destruct(YaTS a ev rec Fr(proj1 L)Buf(Check ev E))as(cur & gas & Len & Gas & Cap & Align & Roof).
destruct Store as[->| ->].
+ exact(YcFv a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
+ exact(Ychc a u ev rec x cur gas Fetch Ma Fr Gap C H R N32 N40 Buf Arena Len Gas Cap Align Roof P Body).
Qed.
End QaG8.

Module QaP4.
Import QaG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qj2 Qb9 QY Qau Qjf Qb8 Qan QaK Qa1 Qbj Qap Qca QaE QbQ Qaj Qc6 QQ QaQ QbS Qai QcL QJ Qac Qag QaFU QaOc QaG8 Qlr QaNB Qaa QaR QN QG Qaz Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YlwB input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop)
(before after:S->word 8->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start cut ->
YB QG.entry_call start cut ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->
(forall x a u ev rec op owns,Live x ->Yl a=Yl x ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->before a op ->~after a op ->
evaluate(Yz,a)=(None,u) ->Y7 a ->
Yaw a ev rec ->Yab a ev ->YG ev ->w2n rec+104<=w2n ev ->
YZ a bs tx msg fence first owns ->
Ydo a u ev rec /\Yj u ev 112=Yj a ev 112 /\Yj u msg 32=Yj a msg 32) ->
YcDw start head cut bs tx msg fence first Live after ->
YcDw start head cut bs tx msg fence first Live before.
Proof.
intros D start At U P Heap Step Rest.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(classic(after a byte))as[Test|Other].
{ apply Rest;right;exists pc,u,byte;split;[exact Path|split;[exact Here|]];exact(conj Site(conj Fetch(conj Test(conj Call End)))). }
destruct(Heap x Lx)as(owns & Rt).
pose proof Bank as(ev & rec & tail & root & stack & LiveX & Nest & _ & _ & _ & Buf & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl LiveX)as Entry.
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(Arena:Y7 a)by exact(YlZ start x Ycc cut M(Yad _ _ _ D)U P eq_refl Visit ltac:(lia)).
destruct(Step x a u ev rec byte owns Lx eq_refl Site Fetch No Other Call Arena Entry Buf Fr Gap
(Ya1 x a bs tx msg fence first eq_refl owns Rt))
as((EndStack & Obs) & Ptr & Msg).
pose proof(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u)as Mem.
split;[|unfold Yj;rewrite Mem;exact Msg].
refine(Yd1P head bs tx msg fence first start x y Bank _ _ Keys Targets).
- intros child r Ac Cur;pose proof(proj1 LiveX)as(E & C & _).
unfold YD in Ac,E;rewrite E in Ac;injection Ac as <-;rewrite C in Cur;injection Cur as <-.
pose proof(proj1(Yei u y ev rec(f_equal(@Yx _)End)EndStack))as(A & R & _).
refine(conj A(conj R(conj _ _))).
+ intros addr Watch;rewrite Mem;exact(Obs addr Watch).
+ unfold Yj;rewrite Mem;exact Ptr.
- unfold Yj;rewrite Mem;exact Msg.
Qed.

Definition Yd9x {F}(a:state 64 F)(op:word 8):=
Ydhm a op /\ ~Yl4 a(w2n op).

Theorem YlwL input ctxt s0 k head cut bs tx msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start cut ->
YB QG.entry_call start cut ->
w2n(YE bs)+64<=w2n tx ->w2n YF<=w2n bs ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->
YcDw start head cut bs tx msg fence first Live Yd9x ->
YcDB start head cut bs tx msg fence first Live.
Proof.
intros D start At U P Bound Low Heap Rest.
refine(YlwR input ctxt s0 k head cut bs tx msg fence first Live D At Bound Heap _).
refine(YlwB input ctxt s0 k head cut bs tx msg fence first Live Ydhm Yd9x D At U P Heap _ Rest).
intros x a u ev rec op owns Lx Same Site Fetch Prev After Call Arena Entry Buf Fr Gap Rt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
refine(YcDx input ctxt s0 k a u(w2n op)ev rec bs tx msg fence first owns D M Site _ Fetch Call Arena Entry Buf Fr Gap Rt Low).
apply NNPP;intro Miss;apply After;exact(conj Prev Miss).
Qed.
End QaP4.

Module Qavf.
Import QaG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qho QjJ Qan Qa1 Qca QaE QaQ Qai QJ QaFU Qp8 Quk QaOc QaP4 Qlr QaR QN QG Qaz QmK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Definition Ya0O {F}(a:state 64 F)(op:word 8):=
Ydhm a op /\ List.In(w2n op)Yfi.

Lemma YccH {F}(a:state 64 F)(op:word 8):
Yd9x a op ->
(List.In(w2n op)Yaa5 ->YdU a /\forall ev,YD a ev ->YJA(memory a)ev=true) ->
Ya0O a op.
Proof.
intros(Prev & No)Ranges;split;[exact Prev|].
destruct Prev as(P & Other).
assert(N:~YjQ op)by(intro Ar;apply Other;now left).
assert(B:w2n op<>64)by(intro H;apply Other;right;now left).
assert(T:w2n op<>92)by(intro H;apply Other;right;now right).
destruct(Yabd a op N B T P)as[Yes|[R|[LoadOp|[K|[Ret|Rev]]]]];[exact Yes| | | | |];exfalso;apply No.
- destruct(Ranges R)as(C & St).
assert(Which:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ unfold Yaa5 in R;cbn[List.In]in R;intuition congruence. }
destruct Which as[Copy|Store];[right;left;auto|right;right;right;right;auto].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev.
Qed.

Theorem Ylw2 input ctxt s0 k head lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
w2n(YE bs)+64<=w2n tx ->w2n YF<=w2n bs ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns) ->
YjL head lower Live ->
YcDw start head(lower+1)bs tx msg fence first(payment_history Live head)Ya0O ->
YcDB start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros D start At U P Bound Low Heap Meter Rest.
refine(YlwL input ctxt s0 k head(lower+1)bs tx msg fence first(payment_history Live head)
D At U P Bound Low(fun x H=>Heap x(proj1 H))_).
intros x y j Past On Run Next Lx Ly Time W Bank Keys Targets Case.
specialize(Rest x y j Past On Run Next Lx Ly Time W Bank Keys Targets).
destruct Case as[Clean|(pc & u & byte & Path & Here & Site & Fetch & No & Call & End)].
{ apply Rest;now left. }
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
apply Rest;right;exists pc,u,byte;split;[exact Path|];refine(conj Here(conj Site(conj Fetch(conj _(conj Call End))))).
apply(YccH a byte No);intro Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YFs start a x(evaluate_decls_functions _ guestAst s0 D)Site eq_refl
(Meter x Past On ltac:(lia) (proj2 Lx)a byte eq_refl Here Fetch(or_introl Range))).
Qed.
End Qavf.

Module QaOd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QapH QvZ Qkm BBCopy QdA QY Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QbQ QaN QNK Qc6 QbE Qa5 QaQ QiT Qai QaH QJ Qgd QaM4 QN Qy9 QG Qay Qsc Qju QpW QxA Qv4 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma Yj8v input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=244 \/w2n op=250) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH(_ & _ & _ & _ & _ & _ & Core)
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
pose proof(YdNk _ _(Ydoy _ _(YaWT _ _(YanS _ _ _ Core))))as B.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaH _ _ _ _(Ycf head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Mh & Seed & Fin & Oth & _).
pose proof(YIg bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YUj x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM & Links & W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop
bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(YlL input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YJR(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
exact(YkmM input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
Qed.
End QaOd.

Module QaOe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkm BBCopy Qac QdA QY Qb8 QaK Qdi Qa1 Qbj Qap Qca Qak QaE QbQ Qaj QaN QNK Qc6 QbE Qa5 QQ QbZ QaQ QiT Qab Qai QaH QJ Qaa QN Qy9 QG Qay Qaw.
Import QaCr Qc6A QzO Qmp QIz Qald QbeY QAZ Qamf QbPG QbY7 Qb4D Qv7 Qj9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma Yj7Q input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->YzN start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<=clock y ->
YbL start x ->source_work YI YU(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
YqC(dec_clock x)y j ->~YbM(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\YdU(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->
evaluate(Yz,a)=(None,u) ->y=Yjq(dec_clock x)u pc ->
eval a Yan=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yaw a ev rec ->Yab a ev ->YG ev ->
w2n rec+104<=w2n ev ->Y7 a ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yan=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(YaGn input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
refine(Yigk input ctxt s0 k lower a u(w2n op)ev rec D U P Site Body Low Lop Fa Fr Gap Ex _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea)as((_ & Tail) & Context & Both).
split;[exact Context|].
intros(_ & h & last & w & mid & AtH & Ih & Final & Rlast & Sc & (Iw & Slot) & Call & End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e ev 112=Yj a ev 112)by(unfold Yj;now rewrite Mem).
rewrite Ptr.
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,YaQP a u anchor ->Yu0 w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YdH7 anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Start:YdSS true None a u ev rec).
{ exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Yes;exact(eq_trans Slot Ptr)|].
refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YdSO true None input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YdSC true None a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(YdpL true None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)eq_refl).
Qed.
End QaOe.

Module QaL2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QiD QY QT QlJ QRi Qfq Qb8 Qan QaK QZ Qap QaE QbQ Qaj QuH QGB Qsb QaE8 QQ QbZ Qab QJ QUk QW4 Qaa QN QG Qaz Qby Qa9U Qac Qsq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yhde input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
w2n msg<=w2n watch ->w2n watch+8<=scratchStart ->Ywo lower s ev rec ->
(forall h,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->
Yd0k s h ev rec lower watch) ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e & rr & aa & ak & _ & _ & _ & (E0 & _) & L)Low Below Memory Extra.
pose proof St as((A0 & _) & _).
unfold YD in E0,A0;rewrite A0 in E0;injection E0 as <-.
pose proof(Yat1 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left & Right).
destruct(YSY s ev rec _ Fr Gap St Below)as(_ & Hand & _).
refine(Yb9O Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _)Fetch Ms Fr Gap(Ycz s ev rec St)Hand _ Run).
intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:Ycb3 s ev rec watch h).
{ split;[exact(YgC s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
rewrite(f_equal memory E:memory h=memory s);reflexivity. }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b & Hb & Sk).
rewrite(YDW s u _(proj1 Ms)Path),Bs in Hb;injection Hb as <-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
destruct(Yhdr s h z ev rec kb bs lower r watch(or_intror Below)
ltac:(lia)ltac:(lia) (Extra h At E)Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)Live Body Flow ltac:(lia))
as(((Stack & Obs) & Bz) & Slot).
exact(YVx z ev rec _ _ Below Stack Slot).
Qed.

Theorem Yloi input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->YlD bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n bs ->Ywo lower s ev rec ->YfbE lower s ev rec msg ->
Yj t msg 32=Yj s msg 32.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap(e & rr & aa & ak & _ & _ & _ & (E0 & _) & L)Sponge Memory Cells.
pose proof St as((A0 & _) & _).
unfold YD in E0,A0;rewrite A0 in E0;injection E0 as <-.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(YaJP s msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 L)Sponge). }
pose proof(YloN input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Cells)as Extra.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & First & _).
refine(Yhde input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first(msg+n2w 32)%w
D Site Fetch Run Time St Buf Fr Gap _ _ Below Memory Extra).
- exists ev,rec,aa,ak. split;[exact Fr|].
split;[exact(Ycz s ev rec St)|].
exact(conj Gap(conj(proj1 St)L)).
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import QdN Qalx QeX QjA Qaq.

Theorem Yloh input ctxt s0 k(s t:S)ev rec tail lower bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->eval s Yan=Some(ValWord(n2w 85)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->
Yaw s ev rec ->Yab s ev ->
YG ev ->w2n rec+104<=w2n ev ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->Ywo lower s ev rec ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yef s p base len ->
forall watch,YA base len watch ->YdZ9 lower s ev rec watch ->
memory t watch=memory s watch.
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap L(X & Rt & All)Memory p r In base len Seg watch Cell Calls.
destruct(All p r In base len Seg)as(Own & Floor).
assert(Pw:packet_word s bs tx msg fence first watch)by(exists X,base,len;exact(conj Rt(conj Own(conj Floor Cell)))).
refine(Yhde input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first watch
D Site Fetch Run Time St Buf Fr Gap _ _ _ Memory
(YloC input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first a b watch
D Site St Fr L Pw Calls)).
- exists ev,rec,a,b. split;[exact Fr|].
split;[exact(Ycz s ev rec St)|exact(conj Gap(conj(proj1 St)L))].
- unfold YA in Cell;lia.
- destruct Rt as(top & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as End.
change(w2n top<=scratchStart)in Bound;unfold YA in Cell;lia.
Qed.
End QaL2.

Module QuO.
Import Qnb.
Import Qarv.
Import Qmz QaKM QaAs QjA QeX.
Import QauL QaLr QV4 QiS.
Import QcC.
Import QaN7 QaN8.
Import QaN9.
Import QaOa.
Import QaMp.
Import QUk.
Import QaOb QaMq QaL1 QaM4 QpW QvZ.
Import QW4 QatD QuC.
Import QaG5 Qb9 Qab.
Import QaE4 QaR QZ Qae Qag Qj3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qgj Qkm Qhq BBCopy QdA QY QaPs Qau Qb8 QaK Qdi Qa1 Qbj Q37 Qca Qcc QaE Qaj Qc6 Qj9 QbE Qa5 QQ QaQ QbS Qkv Qai QcL QaH Qaf Qao QJ Qac QaFk Qp8 Qlc QaLq QtC Quk QvQ Qgd Qwo Qot QaOc QahZ QaG6 QkL Qlr QaNB QaPt Qavf Qaa QN QG Qay Qwz Qaw.
Import QaOd QaM3 Qk8 QaOe Qmp QUk QatD QdI QaG QaD Qan.
Import Qapf Qatd QeD Qao3 QavB QaL2 Qsq QaLZ Qaz5 QaKO QiD QlB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yg99(head x y:S)bs msg:
Yl y=Yl x ->Yob head bs msg x ->Yob head bs msg y.
Proof.
intros Frame Keep ev rec tail(A & B & Ch).
pose proof(f_equal(@memory _ _)Frame:memory y=memory x)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals y=globals x)in A,B.
pose proof(Yim y x _ _ _(eq_sym Mem)Ch)as Sp.
specialize(Keep ev rec tail(conj A(conj B Sp))).
unfold Ybao,Ycyb,Ysu,Yj;now rewrite Mem.
Qed.

Section Duties.
Context {F:Type}(start head:state 64 F)(cut:N)(bs tx msg fence first:word 64)(Live:state 64 F->Prop).

Definition YcDv rp rs rn ro ra rl rg :=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->
YbL start x ->Ym4 bs tx msg fence first x ->Yob head bs msg x ->
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
Ydcw x y u j pc ->reached driver head Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->Ya0O a op ->
evaluate(Yz,a)=(None,u) ->
forall ev rec tail,YaK x ev rec tail ->
(w2n op=85 ->YaLi a bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail)) /\
(Ycn a bs tx msg fence first((ev,rec)::tail) ->YcoT a msg((ev,rec)::tail)))).
End Duties.

Definition receipt_journal {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Yak a bs pl rows n bo arr tx log builder msg fence first /\
w2n YF<=w2n bs /\w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
YlD bs pl rows n bo arr tx log builder msg fence first a /\
Yqc a /\Yau a /\Ybt a log.

Theorem YlwC input ctxt s0 k head cut bs tx msg fence first Live rp rs rn ro ra rl rg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yf1 start(cut+1) ->YC QG.entry_call start(cut+1) ->
YB QG.entry_call start(cut+1) ->Yvc start cut ->
reached QG.entry_call start driver head ->Ymi start(cut+1) ->Yp0 start(cut+1) ->
YAs start(cut+1) ->YzN start(cut+1) ->YbME start(cut+1) ->payment_rejected start(cut+1) ->
YjL head cut Live ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut+1<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs rp rs rn ro ra tx rl rg msg fence first) ->
(forall x,Live x ->exists owns,YZ x bs tx msg fence first owns /\YiM head msg owns) ->
YcDv start head(cut+1)bs tx msg fence first(payment_history Live head)rp rs rn ro ra rl rg ->
YcWy start head(cut+1)bs rp rs rn ro ra tx rl rg msg fence first
(fun x=>payment_history Live head x /\Ym4 bs tx msg fence first x /\Yob head bs msg x) ->
YdQf start head(cut+1)bs tx msg fence first Live
(fun x=>Ym4 bs tx msg fence first x /\Yob head bs msg x) ->
YcDw start head(cut+1)bs tx msg fence first(payment_history(packet_live Live start bs tx msg fence first)head)Ya0O.
Proof.
intros D start Layout U P Res At Warm Sites Paid CreateFacts Launch Reject Meter RootAt Heap Edges LoadAt Steps
x y j Past On Run Next((Hx & Full & Stack & Own & Order) & Hpx) ((Hy & _) & Hpy)Cut W Bank Keys Targets Cases.
assert(Lx:payment_history Live head x)by exact(conj Hx(Yc0Q Live start bs tx msg fence first head x Hpx)).
assert(Ly:payment_history Live head y)by exact(conj Hy(Yc0Q Live start bs tx msg fence first head y Hpy)).
pose proof(Edges x y j Past On Run Next Lx Ly Cut W Bank Keys Targets)as Disp.
destruct Cases as[Step|(pc & u & b & Path & Here & Site & Fetch & WriterTest & Body & Frame)].
{ destruct(Yeh4 input ctxt s0 k cut head x y j D Layout U P Res At Past On Run Next Cut W Bank Step)
as(child & rec & parent & prev & rest & Chain & Active & Cur & Obs & Ptr).
split;[|exact(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))].
exact(YlwV head bs tx msg fence first start x y child rec parent prev rest Bank Chain Active Cur
Obs Ptr(proj1(proj1(Steps x y j Past On Run Next Hx(proj2 Lx)Hy Cut W(conj Keys Targets)Bank Full Stack Own Order)Step))Keys Targets). }
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof Path as(NC & Pc & End).
pose proof WriterTest as((No & _) & Writer).
pose proof(YAn(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(YwX _ Writer)as(_ & _ & _ & _ & _ & _ & N1 & N2 & Skip & NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YdU(dec_clock x)))by(intros[I _];contradiction).
set(lower:=cut+1)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:Y7 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(YlZ start x Ycc lower M(Yad _ _ _ D)U P eq_refl
(Yn _ _ _ _ _ _ At(Ycf head x Past))ltac:(lia)). }
pose proof Bank as(ev & rec & tail & root & stack & L & Nest & Spill & _ & _ & Buf & _).
pose proof(proj1 L)as(E & Cur & _).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
pose proof(Disp pc u b Path Here Fetch WriterTest Body ev rec tail Chain)as StoreCalls.
pose proof(Stack ev rec tail Chain ev rec(or_introl eq_refl))as Packet.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Yei x a ev rec eq_refl L)as Entry.
assert(TimeX:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk;unfold lower in *;lia).
destruct(RootAt x Past On TimeX(proj1 Lx)a eq_refl)as(Tables & FloorR & LeftJ & RightJ & ActWarm & IxLive & CallerLinks & Jname & Jcap).
destruct(Heap x(proj1 Lx))as(owns & RuntimeAtX & RootQuery).
assert(Watch:YMw a(w2n b) ->
qbb a ev rec u /\(~List.In(w2n b)YmA ->Yj u ev 112=Yj a ev 112)).
{ intro Light;exact(Ycvs input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Entry Buf Fr Gap Arena). }
assert(Classify:YMw a(w2n b) \/(~YMw a(w2n b) /\List.In(w2n b)Ynv)).
{ destruct(classic(YMw a(w2n b)))as[Light|Heavy];[now left|right;split;[exact Heavy|]].
destruct(classic(List.In(w2n b)Ynv))as[I|Not];[exact I|].
destruct(Yb0A a _ Writer Heavy Not)as(Range & Bad).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exfalso;apply Bad;apply(proj1(YFs start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror Range)))). }
assert(Fields:Yj u ev 112=Yj x ev 112 /\Yj u msg 32=Yj x msg 32).
{ destruct(classic(List.In(w2n b)YmA))as[InLog|Outside].
2:{ destruct(classic(w2n b=71))as[Self|NotSelf].
{ destruct(proj1 Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Self ev rec Entry Fr Gap)
as(bs0 & pl & rows & n & bo & arr & tx0 & lg & builder & msg0 & fence0 & first0 & Ix & T).
assert(Fa:eval a Yan=Some(ValWord(n2w 71)))by(rewrite Fetch;unfold w2w;now rewrite Self).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
destruct(Yg3Y input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0
D U P Site Fa Body Time Entry Fr Gap Ix T)as(Pointer & Field).
refine(conj Pointer(Field msg _));exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR). }
split.
2:{ destruct(classic(w2n b=93))as[Store|OtherStore].
2:{ destruct(N.eq_dec(w2n b)60)as[CopyOp|OtherCopy].
{ assert(Copy:YdU a).
{ exact(proj1(YFs start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_introl CopyOp))))). }
assert(Fa:eval a Yan=Some(ValWord(n2w 60)))by(rewrite Fetch;unfold w2w;now rewrite CopyOp).
exact(Yial input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Copy Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
destruct(N.eq_dec(w2n b)84)as[LoadOp|OtherLoad].
{ assert(Fa:eval a Yan=Some(ValWord(n2w 84)))by(rewrite Fetch;unfold w2w;now rewrite LoadOp).
destruct(Yir start x bs tx msg fence first Full Stack Own)as(Resv & _).
assert(Ra:Ycn a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resv ev rec tail Chain)as(reg & Rt & All).
exists reg;split;[exact(Ya1 x a bs tx msg fence first eq_refl reg Rt)|exact All]. }
destruct(LoadAt x Past On TimeX(conj Lx(conj Keys Targets))a u eq_refl Site Fa Body
ltac:(rewrite End in Cut;exact Cut)ev rec tail Chain Ra)as(Cache & _).
pose proof ActWarm as(e & r & aa & ak & _ & _ & _ & Link).
pose proof(proj1(proj1 Link))as Event;unfold YD in Event.
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord e))in Event.
rewrite E in Event;injection Event as <-.
destruct(YaDx input ctxt s0 k a ev rec bs rp rs rn ro ra tx rl rg msg fence first aa ak
D Site(proj2 Link)Cache)as(Head & CacheGap).
exact(YldU input ctxt s0 k lower a u ev rec bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body Entry Buf Fr Gap ActWarm FloorR U P ltac:(rewrite End in Cut;exact Cut)Head CacheGap). }
assert(Target:Yl5 bs tx msg fence first x ev).
{ destruct(classic(Ysu x ev rec tail))as[Saved|Missing].
- exact(YtE x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(YtR head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YtT head bs msg x ev rec tail Targets Chain Missing). }
pose proof(Yqp bs rp rs rn ro ra tx rl rg msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YUj x pc ev rec bs rp rs rn ro ra tx rl rg msg fence first Ax Entry)
as(_ & Links & W1 & W2).
pose proof(YlL input ctxt s0 k a bs rp rs rn ro ra tx rl rg msg fence first
D Site(Yiw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
destruct(N.eq_dec(w2n b)85)as[WriteOp|OtherWrite].
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yan=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(YdsB input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive
(YfS bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(YdZ5 input ctxt s0 k lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks
(YfS bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;rewrite End in Cut;exact Cut) (proj1(StoreCalls WriteOp))))as Duties.
exact(Yloi input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D Site Fa Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm FloorR Cells
(Yln9 input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (Ydyk input ctxt s0 k lower a ev rec msg D Site U P
ltac:(rewrite Body;rewrite End in Cut;exact Cut) (path_mapped _ _ _ _ M Site) (YdJl start lower a ev rec bs rp rs rn ro ra tx rl rg msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties)))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|NotQuiet].
{ assert(TimeU:lower<=clock u)by(rewrite End in Cut;exact Cut).
pose proof(Ykm7 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2)as External.
pose proof(YknP input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 External)as Priced.
pose proof(Ykn9 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 Priced)as Setup.
refine(YgJN msg 32 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body TimeU Quiet Fetch Fr Gap Entry Buf Arena Tables CallLayout Links W1 W2 _).
right;refine(conj eq_refl(conj eq_refl(conj _(conj _ Setup)))).
- exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR).
- exists owns;exact(Ya1 x a bs tx msg fence first eq_refl owns RuntimeAtX). }
destruct(classic(w2n b=241 \/w2n b=242))as[ValueCall|OtherPaid].
{ refine(YgCK input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch ValueCall ev rec Entry Buf Fr Gap Arena msg 32 _).
assert(Root:Yahh a msg)by(exists bs,rp,rs,rn,ro,ra,tx,rl,rg,fence,first;exact(conj Tables FloorR)).
assert(Success:YePI a(w2n b)ev lower msg).
{ refine(Ykza input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(YfS bs tx msg fence first x a ev eq_refl Target)Jname _).
intros h AtH En pre Prefix Time.
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch
ValueCall ev rec Entry Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & _ & _ & _ & Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buf Arena h pre AtH En Prefix Time))). }
assert(Writers:Ygzj a(w2n b)ev rec msg).
{ intros h AtH En.
exact(Yj2d input ctxt s0 k lower a u h(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site AtH Body ltac:(rewrite End in Cut;exact Cut)ValueCall
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))En Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(YfS bs tx msg fence first x a ev eq_refl Target)). }
right;refine(conj eq_refl(conj Root(conj _ Success))).
exact(Yj4j input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Buf Tables
(YfS bs tx msg fence first x a ev eq_refl Target)Root
(Yj4X input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(Yj36 input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2
(Yj3c input ctxt s0 k lower a u(w2n b)ev rec bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Body ltac:(rewrite End in Cut;exact Cut)ValueCall Fr Gap Entry Arena CallLayout Links W1 W2 Writers)))). }
destruct(N.eq_dec(w2n b)255)as[Suicide|OtherByte].
{ pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Suicide ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yan=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Suicide).
assert(Floors:YfPg a ev msg).
{ destruct Fields255 as(rt & stk & rest & l & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & c & d & Bal & _).
exact(Yj1e x a ev msg rec eq_refl Packet
(proj1(proj1(proj2(proj1(proj1(proj2 Bal))))))). }
exact(YitE input ctxt s0 k a u ev rec lower bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Fa Body ltac:(rewrite End in Cut;exact Cut)CallLayout Links
(YfS bs tx msg fence first x a ev eq_refl Target)Jname Fields255 Floors). }
destruct(classic(w2n b=49 \/w2n b=63 \/w2n b=59))as[Acc|OtherAcc].
2:{ assert(Creation:w2n b=240 \/w2n b=245).
{ clear - Classify OtherByte OtherAcc OtherPaid NotQuiet Outside NotSelf OtherStore OtherCopy OtherLoad OtherWrite.
unfold YMw,Ynv in Classify;cbn[List.In]in Classify;intuition congruence. }
exact(Yj7S input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Creation ev rec Entry Buf Fr Gap Arena
bs rp rs rn ro ra tx rl rg msg fence first ActWarm(proj1(proj2(proj2 CallLayout)))
(YfS bs tx msg fence first x a ev eq_refl Target)Links Jname FloorR). }
exact(Ykzx input ctxt s0 k lower a u ev rec(w2n b)bs rp rs rn ro ra tx rl rg msg fence first
D U P Site Acc Fetch Body ltac:(rewrite End in Cut;exact Cut)Entry Buf Fr Gap ActWarm IxLive FloorR). }
assert(Fa:eval a Yan=Some(ValWord(n2w 93)))by(rewrite Fetch;unfold w2w;now rewrite Store).
exact(YhjM input ctxt s0 k a u ev rec bs rp rs rn ro ra tx rl rg msg fence first(msg+n2w 32)%w
D Site Fa Body Entry Fr Gap Tables LeftJ RightJ Jname Jcap(or_intror eq_refl)). }
destruct Classify as[Light|(_ & LaunchOp)];[exact(proj2(Watch Light)Outside)|].
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
- exact(Yj8v input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Quiet ev rec Entry Buf Fr Gap Arena).
- destruct(classic(w2n b=241 \/w2n b=242))as[Two|Rest].
+ exact(YgCK input ctxt s0 k lower D U P Warm Sites Paid head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Two ev rec Entry Buf Fr Gap Arena ev 112(or_introl(conj eq_refl eq_refl))).
+ refine(Yj7Q input ctxt s0 k lower D U P Warm CreateFacts head x y j At Past On Run Next Cut Bank W
pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch _ ev rec Entry Buf Fr Gap Arena).
unfold Ynv in LaunchOp;cbn[List.In]in LaunchOp|-*;intuition congruence. }
assert(Copy:YdU a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(proj1(YFs start a x(proj1 M)Site eq_refl
(Meter x Past On ltac:(unfold lower in *;lia)(proj2 Lx)a b eq_refl Here Fetch(or_intror(or_intror InLog))))). }
pose proof(proj1(proj2 Sites))as Log.
destruct(Log _ InLog head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Entry Fr Gap Copy)as(l & Logs).
assert(Range:160<=w2n b<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
destruct(YjxW start a u ev rec l(w2n b)bs tx msg fence first owns M Site Range Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Buf Arena Copy Body
(Ya1 x a bs tx msg fence first eq_refl owns RuntimeAtX))as(Pointer & Field).
exact(conj Pointer(Field(Yc0S x a ev msg rec l eq_refl Packet Logs))). }
destruct Fields as(Ptr & Msg).
split;[|unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory y=memory u);exact Msg].
apply(Yg99 head u y bs msg Frame).
assert(LocalMove:qbb a ev rec u ->Yob head bs msg u).
{ intros((Out & Obs) & _).
refine(Yd1P head bs tx msg fence first start x u Bank _ Msg Keys Targets).
intros p r Ap Cr;unfold YD in Ap,E;rewrite E in Ap;injection Ap as <-.
rewrite Cur in Cr;injection Cr as <-;pose proof(proj1 Out)as(Et & Rt & _).
exact(conj Et(conj Rt(conj Obs Ptr))). }
destruct Classify as[Light|(Heavy & I)];[exact(LocalMove(proj1(Watch Light)))|].
destruct(classic(YbvV a u(w2n b)))as[Success|Not].
2:{ apply LocalMove;exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec Entry Buf Fr Gap). }
refine(Ykj3 head start a u bs tx msg fence first lower ev rec tail root stack(w2n b)
(conj E(conj Cur(Yim x a ev rec _ eq_refl Spill)))Nest _ Ptr Msg _
(Yaxi x a bs tx msg fence first eq_refl Keys)(Yg99 head x a bs msg eq_refl Targets)).
2:{ exact(ex_intro _ owns(Ya1 x a bs tx msg fence first eq_refl owns RuntimeAtX)). }
destruct Success as(_ & L44 & L42 & L41 & LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\YdU(dec_clock x))).
{ intros([Q|Q] & C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YMw;do 7 right;left;exact(conj(eq_sym Q)C). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y7L(w2n fp)(globals(Ybj(Ya2(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybj(Ya2(dec_clock x))pc)p s ->
YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Ya11 start s p lower M(Yad _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Ybd4 _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' & F2 & L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as <-;exact L2.
}
exact(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Entry Nest Buf).
Qed.
End QuO.

Module Qv0.
Import Qarv Qb9P QcH.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qh0 Qb9 QdA Qp7 QaK Qbj Qcc QbE Qa5 QaQ QJ Qac QgK Qlc QiS Quk QaKM QaGA QuO QaG6 Qlr Qapf QeX Qaa QaG QG QcX.
Open Scope N_scope.
Import ListNotations.

Section Storage.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64) (Live:state 64 F->Prop).

 
Definition YdfZ(a:state 64 F)frames(byte:N) :=
(exists ws item,YbR a bs ws item /\sourceBase<=w2n ws /\Yb7 a ws bs /\
(byte=85 ->exists floor kb address lo inner,write_guard a bs tx msg fence first frames address inner /\
Ybs a bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner)) \/
((byte=84 ->Ykh a bs pl rows n bo arr tx log builder msg fence first /\YdEy a frames) /\
(byte=85 ->YaLi a bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first frames) /\
(Ycn a bs tx msg fence first frames ->YcoT a msg frames))).

Definition YaQN :=
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<=clock x ->
Live x ->live_history Live head x ->Ym4 bs tx msg fence first x ->Yob head bs msg x ->
forall a u byte,Yl a=Yl x ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w byte)) ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->
forall ev rec tail,YaK x ev rec tail ->
((byte=84 /\Ycn a bs tx msg fence first((ev,rec)::tail)) \/
(byte=85 /\exists y j pc,Ydcw x y u j pc /\YbL start x /\
live_history Live head x /\Yal Yap y=true /\Live y)) ->
YdfZ a((ev,rec)::tail)byte.

Lemma Yflk:
reached QG.entry_call start driver head ->w2n bs<=w2n log ->
(forall x,Live x ->Yak x bs pl rows n bo arr tx log builder msg fence first) ->
YaQN ->
YcWy start head lower bs pl rows n bo arr tx log builder msg fence first
(fun x=>payment_history Live head x /\Ym4 bs tx msg fence first x /\Yob head bs msg x) /\
YcDv start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder.
Proof.
intros At Gap Tables Sites;split.
- intros x Past On Time((L & H) & Keys & Targets)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Sites x Past On Time L H Keys Targets a u 84 Eq Visit Fetch Call Low ev rec tail Chain
(or_introl(conj eq_refl R)))as[(ws & item & W & B & P & _)|(Read & _)].
+ refine(YeGi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P _ R).
exact(Ya1 x a bs tx msg fence first Eq _(Tables x L)).
+ exact(Read eq_refl).
- intros x y j Past On Run Next(L & H) (Ly & _)Cut Work Bank Keys Targets
pc u op a Path Here Fetch Writer Body ev rec tail Chain Byte.
assert(Fa:eval a Yan=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Bound:lower<=clock u)by(destruct Path as(_ & _ & End);rewrite End in Cut;exact Cut).
destruct(Sites x Past On ltac:(lia)L H Keys Targets a u 85 eq_refl
(Qaa.Yn _ _ _ _ _ _ At Here)Fa Body Bound ev rec tail Chain
(or_intror(conj eq_refl(ex_intro _ y(ex_intro _ j(ex_intro _ pc
(conj Path(conj Bank(conj H(conj Next Ly))))))))))as[(ws & item & W & B & P & Rows)|(_ & Store)].
+ destruct(Rows eq_refl)as(floor & kb & address & lo & inner & OK & Facts).
split;[exact(Yhdi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(write_guard a bs tx msg fence first((ev,rec)::tail))W B P Gap Facts OK)|].
intros ReservedAt w q(hp & _ & _ & _ & _ & Cache)p r I base len Rel d size Seg _.
pose proof(proj2(YeGi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P
(Ya1 x a bs tx msg fence first eq_refl _(Tables x L))ReservedAt))as Apart.
exact(Apart hp w q(cache_transfer a(Yl a)hp w q eq_refl eq_refl eq_refl Cache)
base len d size(ex_intro _ p(ex_intro _ r(conj I Rel)))Seg).
+ exact(Store eq_refl).
Qed.
End Storage.
End Qv0.

Module QdF6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QlV QcH QjB Qh0 Qf3 QbGt QNj Qb9P QuV Qp7 Qr3 QaD Qac QbW Qv0 QgK QcbZ Qarv Qapf QeX Qe0 Qaq Qar Qad.
Open Scope N_scope.
Import ListNotations.

Lemma YhtL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:
Ykh s bs pl rows n bo arr tx log builder msg fence first ->
(forall ws item,YaA s ws item ->forall c k,YV item c k ->YS log YH c k) ->
(Ycn s bs tx msg fence first frames ->YcoT s msg frames) ->
(byte=84 ->Ycn s bs tx msg fence first frames) ->
(byte=85 ->exists floor kb address lo,w2n log<=lo /\
(exists inner,Ybs s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner /\
(forall q,List.In q inner ->lo<=w2n(Yv q)) /\
write_guard s bs tx msg fence first frames address inner /\
forall ws item,YaA s ws item ->forall r,List.In r inner ->
forall b len c k,YV item b len ->YV r c k ->
lo<w2n b+len ->YS b len c k)) ->
YdfZ bs pl rows n bo arr tx log builder msg fence first s frames byte.
Proof.
intros Head Before High Read Write.
pose proof Head as(ws & item & Gaps & _ & Cache & _).
right;split;intro Byte.
- split;[exact Head|].
pose proof(High(Read Byte))as GapHigh.
destruct(Read Byte)as(owns & (hp & old & fresh & warm & _ & _ & _ & _ & TF & FM & _) & Above).
intros h w q Witness b len c k(p & r & I & Rel)Seg.
pose proof(proj2(Above p r I b len Rel))as Gap.
pose proof(cache_transfer(Yl s)s h w q eq_refl eq_refl eq_refl Witness)as W.
destruct W as(K & (_ & Sl) & _ & _ & B & V & Str & T).
pose proof Cache as(top & _ & _ & _ & _ & K' & (_ & Sl') & _ & _ & B' & V' & Str' & T').
rewrite K in K';injection K' as <-.
assert(E:q=item).
{ refine(Ya6 s h top q item
(conj B(conj V(conj Str(YJM _ _ _ _ _ _ T))))
(conj B'(conj V'(conj Str'(YJM _ _ _ _ _ _ T'))))_).
congruence. }
subst q;destruct(proj2(proj2(Gaps c k Seg)))as[New|Old].
+ exact(GapHigh w item Cache p r I b len Rel c k Seg New).
+ right;lia.
- split;[|exact High].
split;[exact Head|].
destruct(Write Byte)as(floor & kb & address & lo & Low & inner & Rows & Registered & OK & Clear).
exists ws,item,kb;split;[exact Cache|split].
+ exact(Before ws item Cache).
+ exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Ytj s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases(w2n b+len)lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.

 



 
End QdF6.

Module QZ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QcH Qax2 Qas QJB QuV Qp7 QatP Qr3 QaD Qaoq Qv0 QgK Qarv Q4w QdF6 QaGA QeX QjA QaG Qaq Qar Qad.
Open Scope N_scope.
Import ListNotations.

 



 
Definition Yb8w {F}(s:state 64 F)prior(region:word 64->N->Prop):=
forall hp q,Yo s hp ->Ybb s hp q ->
YfM prior(Yv q) ->
Yat region q.

Definition Yfa8 {F}(s:state 64 F) (frames:list(word 64*word 64))bs tx msg fence first lo b len:=
(Ycn s bs tx msg fence first frames /\exists p r,List.In(p,r)frames /\Yef s p b len) \/
(lo<w2n b+len /\exists ws item,YaA s ws item /\YV item b len).

Lemma Y7N {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo prior:
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YPF lo prior ->
exists inner,Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner /\
(forall q,List.In q inner ->YfM prior(Yv q)).
Proof.
intros(rn & all & N & Cap & Dir & T & Rt & O & Ext & Cv)Floor.
destruct(YgRw prior all)as(L & Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+ intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
split.
* refine(Ywe s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
* intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+ intros p R;destruct(Cv p R)as(q & J & Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.

Theorem Yd6Z {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first byte:
Ykh s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall ws item,YaA s ws item ->forall c k,YV item c k ->YS log YH c k) ->
(Ycn s bs tx msg fence first frames ->YcoT s msg frames) ->
(byte=84 ->Ycn s bs tx msg fence first frames) ->
(byte=85 ->exists address lo prior,w2n log<=lo /\
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\YPF lo prior /\
Yb8w s prior(Yfa8 s frames bs tx msg fence first lo)) ->
YdfZ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(YhtL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address & lo & prior & Low & Live & Floor & Gap).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner & Rows & Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _(Reg q I))|]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
assert(Clear:forall q,List.In q inner ->Yat(Yfa8 s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m(-> & ->)Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.

Lemma Yb8y {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf address msg fence first lo prior:
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YPF lo prior ->
Ycn s bs tx msg fence first frames ->
Yb8w s prior(Yfa8 s frames bs tx msg fence first lo) ->
YPB s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner & Rows & Reg).
refine(YgZI s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_ & (_ & _ & _ & _ & _ & (hp & o & f & a & Lay) & _ & Ext & _) & _).
destruct(Ext hp o f a Lay)as(Group & _).
intros q I b len c k Rel Seg.
exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)
b len c k(or_introl(conj R Rel))Seg).
Qed.
End QZ6.

Module QaTY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qma QzZ QaMW Qax2 QjA QY Qgw Qia QoU QZ Qf7 Qcc QaE QbS Qt3 Qcf Q3O QqV Qmz QGU QaR QN Qbh Qjp Qad QnQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Section Cleanup.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Definition pop_origin(u t:S)parent(hp:word 64):Prop:=
(forall b len,Yef t parent b len ->Yef u parent b len \/w2n hp<=w2n b) /\
exists l,Yj u parent 88=panSem.Word l /\Yj t parent 88=panSem.Word l /\
forall top,Yo t top ->Yauh u t l(w2n hp)top.



 
Definition YgEf(s t:S)ev bs tx msg fence first:=
forall owns,YZ s bs tx msg fence first owns ->
YLx s owns ->
exists more,YZ t bs tx msg fence first more /\
(forall b len,owns b len ->more b len) /\
(forall b len,YcJ t ev b len ->~YcJ s ev b len ->more b len).

Lemma Ykbv(s t:S)child top ev rec tail root stack bs tx msg fence first hp stop:
YaK s child top((ev,rec)::tail) ->
nested_frames root stack((child,top)::(ev,rec)::tail) ->
YtC s child top((ev,rec)::tail) ->
YrE s msg ->Yrv s bs tx msg fence first ->YtQ s ->
Yo s hp ->Yo t stop ->Ya0 t ev rec ->YdV s t ev rec ->
pop_origin s t ev hp ->YgEf s t ev bs tx msg fence first ->
YrE t msg /\Yrv t bs tx msg fence first /\YtQ t.
Proof.
intros Current Nested(_ & All & _)Floor(owns & Reg & Seg)Old Ptr Stop(Et & Ct & _)Obs Origin Move.
destruct(Move owns Reg Seg)as(more & New & Sub & Add).
destruct Reg as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Room & Limit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Advance:forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b).
{ destruct Origin as(Del & v & Pre & Post & Vec).
intros b len[I|(l & cap & Slot & Data & Size & Small & Low & Eq)].
- destruct(Del b len I);[left;now left|now right].
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec stop Stop b cap Data Size Small)as[(D & C)|(Above & _)];[|now right].
left;right;exists v,cap;auto 8. }
destruct Origin as(_ & l & Slot & End & Vec).
destruct(Old child top _ Current)as(_ & (Big & Prior & Before) & _).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest & Eq);injection Eq as <- <- <-;exact Rest. }
assert(Full:YxP s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(Yo4 s t ev rec _ _ C
(proj1(Ypi _ _ _ _ _ N))Obs)as Sp.
assert(High:YoX s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Only:forall e q rest,YaK t e q rest ->e=ev /\q=rec /\rest=tail).
{ intros e q rest(E & R & Chain).
unfold YD in Et,E;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(Ylb t ev rec _ Sp _ Chain)as Eq;injection Eq as <-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcJ t p b len ->YcJ s p b len).
{ intros p r I;destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(YZX s t ev p r High Fr Above(Full p r I)). }
split.
- intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
+ injection Pair as <- <-;destruct(Advance b len Item)as[A|Fresh];[|lia].
exact(Floor child top _ Current ev rec(or_intror(or_introl eq_refl))b len A).
+ exact(Floor child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item)).
- split.
+ exists more;split;[exact New|].
intros e q rest Next p r I b len Item.
destruct(Only _ _ _ Next)as(-> & -> & ->).
destruct I as[Pair|I].
* injection Pair as <- <-;destruct(classic(YcJ s ev b len))as[A|Fresh].
-- exact(Sub b len(Seg child top _ Current ev rec(or_intror(or_introl eq_refl))b len A)).
-- exact(Add b len Item Fresh).
* exact(Sub b len(Seg child top _ Current p r(or_intror(or_intror I))b len(Back p r I b len Item))).
+ intros e q rest Next;destruct(Only _ _ _ Next)as(-> & -> & ->).
split.
* intros v d V D Cap;rewrite End in V;injection V as <-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Vec stop Stop d 1 D Cap Small)as[(D0 & C0)|(_ & _ & Size & _)];[exact(Big l d Slot D0 C0)|lia].
* split.
-- refine(YdKC s t tail Prior _ Back).
intros p r I;destruct(Ylf _ _ _ _ _ N p r I)as(Above & Fr).
exact(Yeaz s t ev p r High Fr Above(Full p r I)).
-- intros b len Item p r I a n W.
specialize(Back p r I a n W).
destruct(Advance b len Item)as[A|Fresh];[exact(Before b len A p r I a n Back)|].
pose proof(Bounds a n(Seg child top _ Current p r(or_intror(or_intror I))a n Back));lia.
Qed.
End Cleanup.
End QaTY.

Module QbuI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qa9Q QbeO Qb9 QbTA Qba6 Q9E QY QU Qm5 QZ Qap Qf7 Qm4 QQd QQ QTV QaTY QeX QjA QN QaxV Qad.
Import QqM QoU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Definition YadR {F}(x y:state 64 F)ev:=
Yj y ev 136=Yj x ev 136 /\Yj y ev 88=Yj x ev 88 /\
(forall tab,Yj y ev 136=panSem.Word tab ->forall i,i<=80 ->Yj y tab i=Yj x tab i) /\
(forall l,Yj y ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yj y l i=Yj x l i).

Lemma Ya6X {F}(x y:state 64 F)ev rec:
Ycp x ev rec ->
(forall q,YdW x ev q ->memory y q=memory x q) ->
YadR x y ev.
Proof.
intros(tab & k & n & o & c & z & w & Pub & _ & (_ & _ & _ & _ & Top) & _)Keep.
assert(D:Yj y ev 136=Yj x ev 136)by(apply Keep;left;exists tab;split;[exact Pub|right;now left]).
assert(L:Yj y ev 88=Yj x ev 88)by(apply Keep;left;exists tab;split;[exact Pub|now left]).
refine(conj D(conj L(conj _ _))).
- intros t Slot i Hi;rewrite D,Pub in Slot;injection Slot as <-.
apply Keep;left;exists tab;split;[exact Pub|right;right;left].
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros l Slot i I;rewrite L in Slot.
apply Keep;right;exists l;split;[exact Slot|exists i;split;[destruct I as[->| ->];cbn;auto|reflexivity]].
Qed.

Lemma YdMA {F}(x y:state 64 F)ev:
YadR x y ev ->
forall b len,Yef y ev b len ->Yef x ev b len.
Proof.
intros(Pub & _ & Copy & _)b len(d & k & n & o & c & S0 & K & N & O & C & Rest).
rewrite(Copy d S0)in K,N,O,C by lia.
exists d,k,n,o,c;rewrite <-Pub;auto 8.
Qed.

Lemma YaQj {F}(x y:state 64 F)ev:
YadR x y ev ->
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros H;pose proof H as(_ & Slot & _ & Copy).
assert(Log:forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w cap)).
{ intros v d c S0 D C;rewrite <-Slot,<-(Copy v S0 0),<-(Copy v S0 16)by auto;auto. }
split;[|exact Log].
intros b len[I|(v & c & S0 & D & Size & More)].
- left;exact(YdMA x y ev H b len I).
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.

Lemma Ykbf(s u z t:T)ev rec(hp h endhp:word 64)bs tx msg fence first:
YG ev ->Ycp u ev rec ->Ycp t ev rec ->
YadR s u ev ->
YadR z t ev ->
Yo z endhp ->w2n hp<=w2n h ->
(forall top,Yo t top ->w2n endhp<=w2n top) ->
YbcJ u z ev h ->Ya8I u z bs tx msg fence first ev ->
Yb1 z t bs tx msg fence first ->
pop_origin s t ev hp /\Ya8I s t bs tx msg fence first ev.
Proof.
intros Fr Before After Prefix Suffix Stop Floor Grow(Del & v & Open & Close & Vec)Add Pass.
destruct(YaQj s u ev Prefix)as(Past & Pre).
destruct(YaQj z t ev Suffix)as(Back & Post).
split.
- split.
+ intros b len D.
destruct(Del b len(YdMA z t ev Suffix b len D))as[Old|New].
* left;exact(YdMA s u ev Prefix b len Old).
* right;lia.
+ destruct Before as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (p & d & n & c & P & (D & _ & C) & _) & _).
destruct After as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & e & m & k & Q & (E & _ & K) & _) & _).
rewrite Open in P;injection P as <-.
pose proof(proj1(Post q e k Q E K))as H;rewrite Close in H;injection H as <-.
exists v;split;[exact(proj1(Pre v d c Open D C))|split;[exact Q|]].
intros top Ptr b cap Data Size Small.
destruct(Post v b cap Q Data Size)as(_ & B & L).
destruct(Vec endhp Stop b cap B L Small)as[(D0 & C0)|(A & Z & Min & Extra)].
* left;exact(proj2(Pre v b cap Open D0 C0)).
* right;specialize(Grow top Ptr);split;[lia|split;[lia|split;[exact Min|]]].
destruct Extra as[Big|One];[now left|right;exact(proj2(proj2(Pre v d 1 Open D One)))].
- intros b len A Min.
destruct(YkJE u z t bs tx msg fence first ev Add Pass Back b len A Min)as[Old|New].
+ left;exact(Past b len Old).
+ now right.
Qed.

Lemma YgEi(s t:T)ev rec hp bs tx msg fence first:
YG ev ->Ycp t ev rec ->
YadR s t ev ->
pop_origin s t ev hp /\Ya8I s t bs tx msg fence first ev.
Proof.
intros Fr Packet Same.
destruct(YaQj s t ev Same)as(Back & Header).
split;[|intros b len A Size;left;exact(Back b len A)].
split;[intros b len A;left;exact(YdMA s t ev Same b len A)|].
destruct Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d & n & c & P & (D & _ & C) & _) & _).
exists q;split;[exact(proj1(Header q d c P D C))|split;[exact P|]].
intros top Ptr b cap Data Size Small;left;exact(proj2(Header q b cap P Data Size)).
Qed.

Theorem Ykbq(s u z t:T)child parent previous bs pl rows n bo arr tx log builder msg fence first frames(hp:word 64):
Ycn u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycp u parent previous ->
mapped u ->YG parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
YHP u parent bs pl rows n bo arr tx log builder msg fence first ->Yt2 u parent fence ->
evaluate(Yc0,u)=(None,z) ->
Ycp t parent previous ->
YadR s u parent ->
YadR z t parent ->
(forall h,Yo u h ->w2n hp<=w2n h) ->
(forall endhp top,Yo z endhp ->Yo t top ->w2n endhp<=w2n top) ->
Yb1 z t bs tx msg fence first ->
pop_origin s t parent hp /\Ya8I s t bs tx msg fence first parent.
Proof.
intros C In Pk M Fr Above Ch Ev I Logs Floor Run Final Prefix Suffix Low Grow Pass.
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _).
destruct(YabK u z h M Ptr Al Limit Run)as(top & P & A & Span).
exact(Ykbf s u z t parent previous hp h top bs tx msg fence first Fr Pk Final Prefix Suffix
P(Low h Ptr) (fun last=>Grow top last P)
(Yc6j u z parent previous h child M Fr Above Ev Ch Ptr Limit Al Pk Run)
(YeJf u z child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run)Pass).
Qed.
End QbuI.

Module QcLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qkh Qa9Q Qb9 QGm QcHW QY QU Qm5 QoU Qap Qf7 Qcc Qm4 QQd QQ Qmz QaTY QbuI QGU QeX QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YeR1(s u:T)child top parent prev rest bs tx msg fence first:
YaK s child top((parent,prev)::rest) ->
YrE s msg ->Yrv s bs tx msg fence first ->
YG parent ->Ycp u parent prev ->
YadR s u parent ->
YeG s u bs tx msg fence first ->
Ycn u bs tx msg fence first[(parent,prev)] /\
Yjs u bs tx msg fence first parent.
Proof.
intros C Floor(owns & R & Seg)Fr Full Same Pass.
destruct(Pass owns R)as(more & Ru & Sub).
destruct(YaQj s u parent Same)as(Back & _).
assert(Both:forall b len,YcJ u parent b len ->more b len /\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[apply Sub;exact(Seg child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)|
exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
split.
- exists more;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as <- <-;exact(Both b len(or_introl Part)).
- intros l data cap Slot Data Size Small Low.
assert(A:YcJ u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item & High);split;[exact High|exists more;auto].
Qed.

Theorem Ykbr(s u z t:T)child top parent prev rest bs pl rows n bo arr tx log builder msg fence first:
YaK s child top((parent,prev)::rest) ->
YrE s msg ->Yrv s bs tx msg fence first ->
YG parent ->w2n child+280<=w2n parent ->
Ycp u parent prev ->Ycp t parent prev ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent prev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yc0,u)=(None,z) ->
YadR s u parent ->
YadR z t parent ->
(forall hp h,Yo s hp ->Yo u h ->w2n hp<=w2n h) ->
(forall endhp stop,Yo z endhp ->Yo t stop ->w2n endhp<=w2n stop) ->
YeG s u bs tx msg fence first ->Yb1 z t bs tx msg fence first ->
YeG s t bs tx msg fence first /\
(forall i,List.In i[32;152;160] ->Yj z msg i=Yj u msg i) /\
(forall hp,Yo s hp ->pop_origin s t parent hp) /\
Ya8I s t bs tx msg fence first parent.
Proof.
intros C Floor Own Fr Gap Full Next M Ch I Run Prefix Suffix Low Grow Pass End.
destruct(YeR1 s u child top parent prev rest bs tx msg fence first C Floor Own Fr Full Prefix Pass)
as(Chain & LogSpace).
destruct(YzW u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Limit & _ & _ & FM & MF & FH & _).
change(w2n h<=scratchStart)in Limit.
destruct(Yad8 u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)
as(Logs & Base).
destruct(Yfb2 u z child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]
Chain(or_introl eq_refl)Full M Fr Gap Ch I Logs Base Run)as(Move & Words).
split.
- intros owns R;destruct(Pass owns R)as(more & U & Sub).
exists more;exact(conj(End more(Move more U))Sub).
- split;[exact Words|].
assert(H:forall hp,Yo s hp ->pop_origin s t parent hp /\Ya8I s t bs tx msg fence first parent).
{ intros hp P;exact(Ykbq s u z t child parent prev bs pl rows n bo arr tx log builder msg fence first[(parent,prev)]hp
Chain(or_introl eq_refl)Full M Fr Gap Ch(proj1(proj1 I))I Logs Base Run Next Prefix Suffix
(fun p=>Low hp p P)Grow End). }
destruct Own as(_ & (hp & _ & _ & _ & P & _) & _).
exact(conj(fun x Q=>proj1(H x Q))(proj2(H hp P))).
Qed.
End QcLw.

Module Qbiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qkh QbGT Qbiq QoU Qf7 Qcc Qxg QqV QaTY QaR QN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Lemma YkJQ {F}(s t:state 64 F)ev rec bs tx msg fence first hp stop:
Ycp s ev rec ->Ycp t ev rec ->Yo t stop ->Yal3 s ev ->
pop_origin s t ev hp ->
YeG s t bs tx msg fence first ->
(forall b len,YcJ t ev b len ->24<=len ->
YcJ s ev b len \/
(w2n msg+176<=w2n b /\exists owns,YZ t bs tx msg fence first owns /\owns b len)) ->
YgEf s t ev bs tx msg fence first.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (q & d0 & count & cap0 & Slot0 & (Data0 & _) & _) & _) (tab & k & n & o & c & z & w & Pub & Ready & _)Ptr Big
(_ & l & Pre & Post & Vec)Pass Growth owns R Seg.
destruct(Pass owns R)as(more & T & Sub).
exists(fun b len=>more b len \/(YcJ t ev b len /\~YcJ s ev b len)).
split;[|split;[intros b len H;left;exact(Sub b len H)|intros b len A Miss;right;exact(conj A Miss)]].
refine(YfFn t bs tx msg fence first more _ T _).
intros b len[I|(A & New)];[exists more;auto|].
assert(Room:24<=len).
{ destruct A as[D|(v & cap & Slot & Data & Size & Small & Low & ->)].
- exact(proj1(YdPS t ev tab k n o c z w Pub Ready stop Ptr b len D)).
- rewrite Post in Slot;injection Slot as <-.
destruct(Vec stop Ptr b cap Data Size Small)as[(D & C)|(_ & _ & _ & [Min|One])].
+ exfalso;apply New;right;exists l,cap;auto 8.
+ lia.
+ rewrite Pre in Slot0;injection Slot0 as <-;exfalso;exact(Big l d0 Pre Data0 One). }
destruct(Growth b len A Room)as[Old|(_ & Back)];[contradiction|exact Back].
Qed.
End Qbiz.
